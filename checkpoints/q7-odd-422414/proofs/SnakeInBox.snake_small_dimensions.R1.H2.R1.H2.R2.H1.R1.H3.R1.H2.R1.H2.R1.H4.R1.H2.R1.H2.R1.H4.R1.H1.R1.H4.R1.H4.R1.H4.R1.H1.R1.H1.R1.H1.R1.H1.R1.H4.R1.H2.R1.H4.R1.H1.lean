import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s2576592 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 83572547584016) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129204361715851) (lf 7583965261) (lf 132506990543024)) (node (node (lf 139279) (lf 1876003) (lf 139279) (lf 139279)) (lf 7717953587) (lf 1777753) (lf 114852675792886373586534460)) (node (node (lf 118207768879251) (lf 15369683030) (lf 118207768879251) (lf 118207768879251)) (lf 103366643761306) (lf 139103322218715) (lf 3244331)) (node (lf 352291) (lf 127007083520135) (lf 66527500754985) (lf 3342685))) (node (node (node (lf 2617368583) (lf 138548129792016) (lf 2617368583) (lf 2617368583)) (lf 11611234445) (lf 132505178546321) (lf 134706483585203)) (node (node (lf 10035244958226898321416) (lf 13087653934) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 4094107701) (lf 103972048137830297584173128) (lf 8657969249)) (node (node (lf 32437539397643) (lf 15033213024) (lf 32437539397643) (lf 32437539397643)) (lf 12685107357) (lf 53332555800657) (lf 3424567)) (node (lf 1368103) (lf 14564335817) (lf 1630362445917470762) (lf 3178857))) (node (node (node (lf 13745036271623) (lf 133051108442136) (lf 13745036271623) (lf 13745036271623)) (lf 97318524510351) (lf 133605361361107) (lf 139104664330421)) (node (node (lf 5570453523) (lf 123157785346106) (lf 5570453523) (lf 5570453523)) (lf 3422871575) (lf 50033349713947) (lf 3424519)) (node (node (lf 981870491076804746) (lf 983141) (lf 981870491076804746) (lf 981870491076804746)) (lf 1515697) (lf 8634112179769926238370) (lf 3178821)) (node (lf 3825541159) (lf 981896882577490058) (lf 68726792478797) (lf 3482023))) (node (node (node (lf 10403045515) (lf 131951865233436) (lf 10403045515) (lf 10403045515)) (lf 11879702697) (lf 14564368595) (lf 13872528070710125199448)) (node (node (lf 954862087519248530) (lf 1876163) (lf 954862087519248530) (lf 954862087519248530)) (lf 101716906541208) (lf 53332555817037) (lf 3359007)) (node (node (lf 19193348110) (lf 16241328242) (lf 19193348110) (lf 19193348110)) (lf 1876169) (lf 56631493189671) (lf 3277139)) (node (lf 32438747504683) (lf 14832771277) (lf 9298226494919463764140) (lf 3473785)))) (node (node (node (node (lf 1597575) (lf 102264245534736) (lf 1597575) (lf 1597575)) (lf 8633913990596238000266) (lf 7584096337) (lf 64329148555315)) (node (node (lf 3154239495) (lf 15704342563) (lf 3154239495) (lf 3154239495)) (lf 7717937171) (lf 66526963769431) (lf 139104127525053)) (node (node (lf 117657878806662) (lf 133055269191766) (lf 117657878806662) (lf 117657878806662)) (lf 33539064504349) (lf 139103053766861) (lf 3359023)) (node (lf 1400995) (lf 5436416071) (lf 108807751456828358694338600) (lf 3440993))) (node (node (node (lf 4765048839) (lf 95667712540696) (lf 4765048839) (lf 4765048839)) (lf 15906349229) (lf 1728595) (lf 133605898215603)) (node (node (lf 10035389090457605734408) (lf 11677769774) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12685058227) (lf 123709622509769) (lf 3195139)) (node (node (lf 3959644171) (lf 131956428636256) (lf 3959644171) (lf 3959644171)) (lf 139100906021037) (lf 1585337444088873040) (lf 3359035)) (node (lf 3154436103) (lf 1663051) (lf 130307900334251) (lf 3391851))) (node (node (node (lf 756688309946753158) (lf 10940022812) (lf 756688309946753158) (lf 756688309946753158)) (lf 96768768655502) (lf 8043744303020015894674) (lf 1135041811574325428)) (node (node (lf 10403111059) (lf 128655343566906) (lf 10403111059) (lf 10403111059)) (lf 170427658059798) (lf 1558295504352788506) (lf 3490065)) (node (node (lf 51129237069845) (lf 128658296356966) (lf 51129237069845) (lf 51129237069845)) (lf 680003) (lf 827491) (lf 3293509)) (node (lf 7046766601) (lf 1679437) (lf 68727060930605) (lf 3391859))) (node (node (node (lf 13624369291) (lf 11677319203) (lf 13624369291) (lf 13624369291)) (lf 16174686383) (lf 16443449557) (lf 13872528070709319761976)) (node (node (lf 1677910035) (lf 15705071722) (lf 1677910035) (lf 1677910035)) (lf 33539064422427) (lf 51133398294557) (lf 3490079)) (node (lf 1286297) (lf 1026937276964864194) (lf 1612345298024710182) (lf 3408215)) (node (lf 58827831894059) (lf 15906480269) (lf 62129722695729) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 119856431841296) (lf 1335443) (lf 1335443)) (lf 4094009387) (lf 62127843418129) (lf 1666395641519816754)) (node (node (lf 96216999387271) (lf 16241279011) (lf 96216999387271) (lf 96216999387271)) (lf 133603213598867) (lf 66526426882073) (lf 139104060407996)) (node (node (lf 7969822186296669536392) (lf 14630559834) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723570860061) (lf 123709890928797) (lf 3506479)) (node (lf 1384611) (lf 7047094345) (lf 132506789159081) (lf 3162467))) (node (node (node (lf 13355786375) (lf 117657945423896) (lf 13355786375) (lf 13355786375)) (lf 26941189349415) (lf 63228026216531) (lf 66528306159701)) (node (node (lf 1543675923) (lf 131953073193006) (lf 1543675923) (lf 1543675923)) (lf 12416622741) (lf 1008925627905638600) (lf 3293443)) (node (node (lf 85232590957988797898440714) (lf 15435874405) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 12684992669) (lf 15101272273) (lf 3506491)) (node (lf 88859811084653856798556166) (lf 58829979623499) (lf 129758144512170) (lf 3539307))) (node (node (node (lf 2885787659) (lf 13087506460) (lf 2885787659) (lf 2885787659)) (lf 62125695688749) (lf 5973385299) (lf 16242229462)) (node (node (lf 14161436819) (lf 138550948364346) (lf 14161436819) (lf 14161436819)) (lf 3825541145) (lf 120410684874907) (lf 3277077)) (node (node (lf 10478164998020038606868) (lf 138553901154406) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1728707) (lf 1876195) (lf 3342667)) (node (lf 12416589993) (lf 5167996941) (lf 139104396091627) (lf 3539315))) (node (node (node (lf 42333143965709) (lf 1597475) (lf 42333143965709) (lf 42333143965709)) (lf 132503030833297) (lf 48934106587159) (lf 68727329366109)) (node (node (lf 5838675991) (lf 16241942642) (lf 5838675991) (lf 5838675991)) (lf 1414163272302936090) (lf 53332555767837) (lf 3227941)) (node (lf 1843357) (lf 4899528711) (lf 15504007335) (lf 3539287)) (node (lf 90068884478223274941366282) (lf 5033746447) (lf 13577380161132188794928) (lf 3359103)))) (node (node (node (node (lf 1006706695) (lf 128652524994576) (lf 1006706695) (lf 1006706695)) (lf 7315267629) (lf 132506252353741) (lf 16443662547)) (node (node (lf 95667109314694) (lf 16912449571) (lf 95667109314694) (lf 95667109314694)) (lf 1482805) (lf 66526963769417) (lf 8658067569)) (node (node (lf 3959660571) (lf 131956025983066) (lf 3959660571) (lf 3959660571)) (lf 11658900734477227950124) (lf 139103053652125) (lf 3277107)) (node (lf 1482925) (lf 14027399367) (lf 1925227) (lf 3424615))) (node (node (node (lf 11208417415) (lf 15369175064) (lf 11208417415) (lf 11208417415)) (lf 1360113478899417102) (lf 102157552558725185994768402) (lf 112434676543674628493180980)) (node (node (lf 3422740499) (lf 12482797626) (lf 3422740499) (lf 3422740499)) (lf 9002857885867424759956) (lf 1794139) (lf 3482023)) (node (node (lf 120409073885339) (lf 16107044965) (lf 120409073885339) (lf 120409073885339)) (lf 139100905906333) (lf 106993846205060452603936802) (lf 3277117)) (node (lf 783718705347707014) (lf 58829979607051) (lf 1941613) (lf 3285391))) (node (node (node (lf 2885902347) (lf 10469810204) (lf 2885902347) (lf 2885902347)) (lf 62125695672337) (lf 6241853525) (lf 66528305946681)) (node (node (lf 46731190542357) (lf 15033172035) (lf 46731190542357) (lf 46731190542357)) (lf 66524279021593) (lf 990912328639266970) (lf 3522841)) (node (node (lf 1812127759) (lf 138554169589866) (lf 1812127759) (lf 1812127759)) (lf 1679555) (lf 1892455) (lf 3457359)) (node (lf 15637881001) (lf 7315628109) (lf 139104127639725) (lf 3252619))) (node (node (node (lf 1140973579) (lf 14630469667) (lf 1140973579) (lf 1140973579)) (lf 16174686353) (lf 1540279456911376406) (lf 14020102025498824900668)) (node (node (lf 188423) (lf 16913031292) (lf 188423) (lf 188423)) (lf 103916399583387) (lf 68725718556701) (lf 3211559)) (node (lf 1843345) (lf 6912794631) (lf 66528037642343) (lf 3473755)) (node (lf 102815948431499) (lf 183623811121166) (lf 132507057660081) (lf 3473791))))) (node (node (node (node (node (lf 1138823) (lf 85771570872336) (lf 1138823) (lf 1138823)) (lf 129205167022219) (lf 6510223433) (lf 132506722107568)) (node (node (lf 3154255887) (lf 1335397) (lf 3154255887) (lf 3154255887)) (lf 63225878454323) (lf 53332287348821) (lf 139104664527069)) (node (node (lf 118207768879239) (lf 126458199326806) (lf 118207768879239) (lf 118207768879239)) (lf 846779546229620890) (lf 123709890977949) (lf 3260715)) (node (lf 417827) (lf 963880284776317062) (lf 66528037642313) (lf 3318163))) (node (node (node (lf 4764852231) (lf 85772107743256) (lf 4764852231) (lf 4764852231)) (lf 15906218155) (lf 132506252353681) (lf 16309313747)) (node (node (lf 10035389073414974177288) (lf 117659421818926) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 7852204085) (lf 103971162662587912732344344) (lf 14167680481138641338464)) (node (node (lf 50031738724379) (lf 15369764960) (lf 50031738724379) (lf 50031738724379)) (lf 16980091067) (lf 12987084341976316444752) (lf 3506487)) (node (lf 3154452519) (lf 15638077641) (lf 1630362445917274154) (lf 3211625))) (node (node (node (lf 22541666230281) (lf 10201530392) (lf 22541666230281) (lf 22541666230281)) (lf 792729753094504590) (lf 133605361377491) (lf 1135041812513980596)) (node (node (lf 82814444134824463330082835) (lf 12483076154) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 170428060811302) (lf 1558296054712647754) (lf 3178761)) (node (node (lf 981886983818403986) (lf 1876088) (lf 981886983818403986) (lf 981886983818403986)) (lf 12617973936) (lf 8929260084949279064226) (lf 3195205)) (node (lf 3825606697) (lf 1053954476615417994) (lf 68726792478765) (lf 3506545))) (node (node (node (lf 11476787339) (lf 133051376877596) (lf 11476787339) (lf 11476787339)) (lf 97318524493969) (lf 14832804051) (lf 13872528070710125199416)) (node (node (lf 954862087519273109) (lf 15435874371) (lf 954862087519273109) (lf 954862087519273109)) (lf 1531963) (lf 68725987057755) (lf 3408159)) (node (node (lf 19193315342) (lf 138554706460786) (lf 19193315342) (lf 19193315342)) (lf 1745101) (lf 1612345848116297798) (lf 3293523)) (node (lf 58827026571307) (lf 15906513101) (lf 9298240007367613317292) (lf 3506553)))) (node (node (node (node (lf 1204363) (lf 9664225296) (lf 1204363) (lf 1204363)) (lf 8633913991695749628042) (lf 6510223377) (lf 64329148424243)) (node (node (lf 122887) (lf 15704809578) (lf 122887) (lf 122887)) (lf 92487031319405306755432466) (lf 53332287348761) (lf 139104597410012)) (node (node (lf 1253401) (lf 14362280022) (lf 1253401) (lf 1253401)) (lf 68723570860085) (lf 121510733389981) (lf 3408175)) (node (lf 1466531) (lf 5973286983) (lf 108807751488355205353373736) (lf 3490145))) (node (node (node (lf 79187223900077411688054791) (lf 102264782405656) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15906218125) (lf 50033618231379) (lf 1099011914909499570)) (node (node (lf 14026940559) (lf 15369355310) (lf 14026940559) (lf 14026940559)) (lf 12148170901) (lf 123709622509721) (lf 3227907)) (node (node (lf 6107127819) (lf 133055940280416) (lf 6107127819) (lf 6107127819)) (lf 139100906021021) (lf 12987084341976316444752) (lf 3391803)) (node (lf 6912598055) (lf 6107537483) (lf 130307900137643) (lf 3441003))) (node (node (node (lf 900812294115631238) (lf 95667980976156) (lf 900812294115631238) (lf 900812294115631238)) (lf 96218677297294) (lf 8929188018558074372242) (lf 1990887)) (node (node (lf 12013723795) (lf 131953878499386) (lf 12013723795) (lf 12013723795)) (lf 1515577) (lf 121510733439179) (lf 3522833)) (node (node (lf 51131384569877) (lf 131956831289446) (lf 51131384569877) (lf 51131384569877)) (lf 811075) (lf 860261) (lf 3342661)) (node (lf 11879653543) (lf 5436448843) (lf 110016382146554406048989228) (lf 3424627))) (node (node (node (lf 13624500363) (lf 11678277678) (lf 13624500363) (lf 13624500363)) (lf 132503030849681) (lf 16443482325) (lf 2072701)) (node (node (lf 204823) (lf 16107044931) (lf 204823) (lf 204823)) (lf 32439015923739) (lf 68725718605901) (lf 3522847)) (node (lf 15100780697) (lf 1630279) (lf 15638257891) (lf 3424599)) (node (lf 58827026554891) (lf 5436432455) (lf 13577380161132188991568) (lf 3375485)))) (node (node (node (node (lf 1597587) (lf 123154966773776) (lf 1597587) (lf 1597587)) (lf 3020251149) (lf 62128917192777) (lf 1666395641519685682)) (node (node (lf 79174434898054) (lf 16241680498) (lf 79174434898054) (lf 79174434898054)) (lf 837768498751226002) (lf 66526963769429) (lf 1139544861982818492)) (node (node (lf 1269787) (lf 15369715802) (lf 1269787) (lf 1269787)) (lf 68723570810909) (lf 139103322218701) (lf 3522863)) (node (lf 1417385) (lf 5436416009) (lf 1080992019110461608) (lf 3260771))) (node (node (node (lf 10134610055) (lf 119856968712216) (lf 10134610055) (lf 10134610055)) (lf 26941189316623) (lf 50033618214931) (lf 66528306159669)) (node (node (lf 1812111379) (lf 133052584837166) (lf 1812111379) (lf 1812111379)) (lf 16443187381) (lf 1008925627905638552) (lf 3326211)) (node (node (lf 102814874558611) (lf 15436914790) (lf 102814874558611) (lf 102814874558611)) (lf 16980091053) (lf 123709823844560) (lf 3522875)) (node (lf 96218610196615) (lf 7181393995) (lf 129758144315562) (lf 3244397))) (node (node (node (lf 1812062219) (lf 117658213859356) (lf 1812062219) (lf 1812062219)) (lf 26941189333009) (lf 6241820755) (lf 70926621122665)) (node (node (lf 7748434236364146507923) (lf 14362001475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8120639529) (lf 120960977617098) (lf 3375385)) (node (node (lf 10478164998020038606860) (lf 131957099724906) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1859779) (lf 1908965) (lf 3359055)) (node (lf 11879653513) (lf 6241787981) (lf 132507057873101) (lf 3178869))) (node (node (node (lf 918820095555379338) (lf 1597603) (lf 918820095555379338) (lf 918820095555379338)) (lf 11879653521) (lf 48934106488855) (lf 68727329235005)) (node (node (lf 188435) (lf 983107) (lf 188435) (lf 188435)) (lf 1414162721943142426) (lf 68725987057741) (lf 3260709)) (node (lf 1253521) (lf 56630687899719) (lf 15503777959) (lf 3277145)) (node (lf 90068884532266470469812234) (lf 183623811153990) (lf 13577380161131920359472) (lf 3383707)))) (node (node (node (node (lf 2617319431) (lf 131951059927056) (lf 2617319431) (lf 2617319431)) (lf 7315365933) (lf 132505178579089) (lf 16443662515)) (node (node (lf 1187857) (lf 16912769148) (lf 1187857) (lf 1187857)) (lf 3825639475) (lf 53332287234073) (lf 8658067553)) (node (node (lf 6107144219) (lf 133055537627226) (lf 6107144219) (lf 6107144219)) (lf 11658900734476825231388) (lf 8265136760400524181660) (lf 3309875)) (node (lf 1876141) (lf 14564270279) (lf 59930565173323) (lf 3457383))) (node (node (node (lf 13356032135) (lf 126454038577176) (lf 13356032135) (lf 13356032135)) (lf 1360113478899384334) (lf 102158438002440724053245970) (lf 112434676557187076642734132)) (node (node (lf 5570224147) (lf 13087752250) (lf 5570224147) (lf 5570224147)) (lf 3825623079) (lf 51133398278219) (lf 3514795)) (node (node (lf 120409073868947) (lf 16108003440) (lf 120409073868947) (lf 120409073868947)) (lf 9298010295745849426076) (lf 106994141352965631956762658) (lf 3326269)) (node (lf 1035920284480454790) (lf 99740291233316286277107722) (lf 68727060930667) (lf 3375473))) (node (node (node (lf 5033385995) (lf 15369207836) (lf 5033385995) (lf 5033385995)) (lf 11216124826914660876304) (lf 7852499029) (lf 70926621024313)) (node (node (lf 10182981059645553156114) (lf 15033983072) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 11511308765289616048152) (lf 120410617757850) (lf 3244315)) (node (node (lf 157231907782670) (lf 133057014022256) (lf 157231907782670) (lf 157231907782670)) (lf 1745091) (lf 57731273482311) (lf 3490127)) (node (lf 15637749897) (lf 14027432139) (lf 139104396091597) (lf 3375481))) (node (node (node (lf 1140973575) (lf 14631067738) (lf 1140973575) (lf 1140973575)) (lf 8855234388183685070992) (lf 1540278906820018198) (lf 14020102025498824769596)) (node (node (lf 5838659591) (lf 119861129461846) (lf 5838659591) (lf 5838659591)) (lf 102816351084699) (lf 105181121517887267174711324) (lf 3260711)) (node (lf 123155772539024) (lf 56630687883271) (lf 62129454243913) (lf 3490139)) (node (lf 129205167038635) (lf 183623408467982) (lf 132506789224625) (lf 3506559))))) (node (node (node (node (node (lf 1204359) (lf 10939924496) (lf 1204359) (lf 1204359)) (lf 6862972516324592599178) (lf 7583965257) (lf 1085497268139327664)) (node (node (lf 3154239499) (lf 15435874339) (lf 3154239499) (lf 3154239499)) (lf 3959840787) (lf 66526426882133) (lf 139104664527037)) (node (node (lf 117657945956498) (lf 128657222615126) (lf 117657945956498) (lf 117657945956498)) (lf 102816283967642) (lf 139103053766869) (lf 3309867)) (node (lf 811043) (lf 1035937878814244998) (lf 66528037642281) (lf 3375457))) (node (node (node (lf 2617434119) (lf 10200834072) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 1008921229187940496) (lf 16309313715)) (node (node (lf 10035389090457605750796) (lf 119858445107246) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 7852236853) (lf 123709622509781) (lf 3162371)) (node (node (lf 3959644179) (lf 126458870415456) (lf 3959644179) (lf 3959644179)) (lf 103916399665309) (lf 1585337444088905816) (lf 3522871)) (node (lf 56628003282983) (lf 15638143177) (lf 1630361895557480490) (lf 3309929))) (node (node (node (lf 40133852274697) (lf 138548666662936) (lf 40133852274697) (lf 40133852274697)) (lf 96768768688294) (lf 120410953375891) (lf 1103514964915290292)) (node (node (lf 12013707411) (lf 15369453626) (lf 12013707411) (lf 12013707411)) (lf 170428060811286) (lf 1558296054712647706) (lf 3391755)) (node (node (lf 981886983818403978) (lf 16912449637) (lf 981886983818403978) (lf 981886983818403978)) (lf 581699) (lf 8929278099347788546210) (lf 3227973)) (node (lf 7046832169) (lf 8634058123378647646346) (lf 59930564993069) (lf 3539313))) (node (node (node (lf 13624270987) (lf 10469965852) (lf 13624270987) (lf 13624270987)) (lf 132503030849705) (lf 16443416787) (lf 13872528070710125068344)) (node (node (lf 1237015) (lf 15436636262) (lf 1237015) (lf 1237015)) (lf 33539064487979) (lf 53332555816989) (lf 3440927)) (node (node (lf 157231907782670) (lf 16912449656) (lf 157231907782670) (lf 157231907782670)) (lf 1876173) (lf 1612345848116297766) (lf 3342675)) (node (lf 58827831877675) (lf 14027432077) (lf 1974385) (lf 3539321)))) (node (node (node (node (lf 1335435) (lf 13087408144) (lf 1335435) (lf 1335435)) (lf 1417261) (lf 7583965201) (lf 63228563054643)) (node (node (lf 385039) (lf 16107044899) (lf 385039) (lf 385039)) (lf 102816485367955) (lf 66526426882121) (lf 139104597409980)) (node (node (lf 10330573028832560988180) (lf 138552827412566) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 33539064438813) (lf 139103053766813) (lf 3440943)) (node (lf 1859747) (lf 7047028807) (lf 132506789404873) (lf 3514795))) (node (node (node (lf 9597689991) (lf 10201096216) (lf 9597689991) (lf 9597689991)) (lf 8707709976289488486540) (lf 63227757764691) (lf 2007157)) (node (node (lf 7674638247921714299016) (lf 126455514972206) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16443154611) (lf 119311441666201) (lf 3260675)) (node (node (lf 6107389979) (lf 15033368672) (lf 6107389979) (lf 6107389979)) (lf 12685058205) (lf 15101305049) (lf 3440955)) (node (lf 56628003266567) (lf 7181279307) (lf 129207851638955) (lf 3457387))) (node (node (node (lf 1138699) (lf 102265050841116) (lf 1138699) (lf 1138699)) (lf 1450033) (lf 8929206032956583854226) (lf 1990871)) (node (node (lf 12013756563) (lf 133053390143546) (lf 12013756563) (lf 12013756563)) (lf 3825639449) (lf 121510733439131) (lf 3424531)) (node (node (lf 10478020865789331144716) (lf 133056342933606) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1630403) (lf 893029) (lf 3211591)) (node (lf 12416524455) (lf 6241755211) (lf 110016824868412175078228012) (lf 3473779))) (node (node (node (lf 15944059559947) (lf 12482723875) (lf 15944059559947) (lf 15944059559947)) (lf 11879686289) (lf 9003002018649834406036) (lf 70926889558109)) (node (node (lf 5838675991) (lf 16107724912) (lf 5838675991) (lf 5838675991)) (lf 1414163272303001642) (lf 68725718605853) (lf 3178789)) (node (lf 1286289) (lf 5839069255) (lf 128108608643239) (lf 3473751)) (node (lf 58827831861259) (lf 5436432399) (lf 13577380161132188991536) (lf 3391869)))) (node (node (node (node (lf 873787397950750854) (lf 15369109520) (lf 873787397950750854) (lf 873787397950750854)) (lf 7315234859) (lf 62127843385361) (lf 1666395090623021106)) (node (node (lf 95667176464522) (lf 983075) (lf 95667176464522) (lf 95667176464522)) (lf 1089973376486105250) (lf 53332287332377) (lf 3129472)) (node (node (lf 1946378259) (lf 126458467762266) (lf 1946378259) (lf 1946378259)) (lf 68723570745373) (lf 139103322218653) (lf 3178801)) (node (lf 1482921) (lf 7047159881) (lf 1049465172316979368) (lf 3309923))) (node (node (node (lf 11208351879) (lf 123155503644696) (lf 11208351879) (lf 11208351879)) (lf 25841409253391) (lf 63227757748243) (lf 68727597867093)) (node (node (lf 3422724115) (lf 11677925422) (lf 3422724115) (lf 3422724115)) (lf 16443220149) (lf 977398781112287384) (lf 3350935)) (node (node (lf 120407060603027) (lf 15704342629) (lf 120407060603027) (lf 120407060603027)) (lf 16980091037) (lf 1859683) (lf 3178813)) (node (lf 127005338443943) (lf 6107521035) (lf 1062978719843958954) (lf 3309933))) (node (node (node (lf 2885804043) (lf 119857237147676) (lf 2885804043) (lf 2885804043)) (lf 62125695688745) (lf 7852433491) (lf 70926621122617)) (node (node (lf 15944596496403) (lf 14362894422) (lf 15944596496403) (lf 15944596496403)) (lf 8120639513) (lf 120960977617050) (lf 3424537)) (node (node (lf 12684861595) (lf 133056611369066) (lf 12684861595) (lf 12684861595)) (lf 11953940565911115726914) (lf 1941733) (lf 3408207)) (node (lf 15637815465) (lf 7315529805) (lf 132507057873069) (lf 3309941))) (node (node (node (lf 918828892453707914) (lf 14362001443) (lf 918828892453707914) (lf 918828892453707914)) (lf 16174686377) (lf 1540279456911474758) (lf 68726792364093)) (node (node (lf 5838659603) (lf 1597560) (lf 5838659603) (lf 5838659603)) (lf 103916399648939) (lf 53332555702301) (lf 3309861)) (node (lf 15100747921) (lf 6912925767) (lf 1044962122311188646) (lf 3359067)) (node (lf 102816082665643) (lf 1504246260973486094) (lf 132507057856721) (lf 3408255)))) (node (node (node (node (lf 4764803079) (lf 133050571571216) (lf 4764803079) (lf 4764803079)) (lf 11879686315) (lf 132506252353737) (lf 134706483716307)) (node (node (lf 44533509398541) (lf 102266258800686) (lf 44533509398541) (lf 44533509398541)) (lf 4094074931) (lf 66526963769369) (lf 8658034801)) (node (node (lf 32437539397651) (lf 14630715482) (lf 32437539397651) (lf 32437539397651)) (lf 12685107381) (lf 9298167940976408625308) (lf 3359031)) (node (lf 1876149) (lf 15638012103) (lf 59930565173291) (lf 3506535))) (node (node (node (lf 7305658333200028598407) (lf 128653061865496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1360112928808026126) (lf 102158438020455122562727954) (lf 139104664576213)) (node (node (lf 3422773267) (lf 117660227125306) (lf 3422773267) (lf 3422773267)) (lf 3825623063) (lf 51133398278171) (lf 3547567)) (node (node (lf 120409073868939) (lf 16241279077) (lf 120409073868939) (lf 120409073868939)) (lf 1548473) (lf 106994141370980030466244642) (lf 3350935)) (node (lf 1384489) (lf 129207314784459) (lf 62129722712141) (lf 3441009))) (node (node (node (lf 5033517067) (lf 126454307012636) (lf 5033517067) (lf 5033517067)) (lf 11879702701) (lf 6241820693) (lf 70926620893241)) (node (node (lf 86321931657363) (lf 1876035) (lf 86321931657363) (lf 86321931657363)) (lf 12416622745) (lf 1810525) (lf 3391773)) (node (node (lf 157231907782670) (lf 16107110512) (lf 157231907782670) (lf 157231907782670)) (lf 1679561) (lf 57731273482279) (lf 3539279)) (node (lf 8560118009301034123400) (lf 14832738507) (lf 139104396091565) (lf 3424633))) (node (node (node (lf 1140973575) (lf 15033172003) (lf 1140973575) (lf 1140973575)) (lf 1466419) (lf 14564384979) (lf 14020102025498287898684)) (node (node (lf 712727) (lf 123159664394326) (lf 712727) (lf 712727)) (lf 103366643826858) (lf 123709890978005) (lf 3309863)) (node (lf 1335331) (lf 98531217821732469624815622) (lf 62129454243881) (lf 3539291)) (node (lf 102816082649227) (lf 1712209) (lf 132506990739664) (lf 3539327))))) (node (node (node (node (node (lf 1335431) (lf 95667175669776) (lf 1335431) (lf 1335431)) (lf 8633859947400709554314) (lf 5436416017) (lf 1990771)) (node (node (lf 122891) (lf 15436374118) (lf 122891) (lf 122891)) (lf 7718002739) (lf 53332287348809) (lf 139104664395965)) (node (node (lf 117657945956486) (lf 131955757547606) (lf 117657945956486) (lf 117657945956486)) (lf 1548349) (lf 121510733455517) (lf 3326251)) (node (lf 1368227) (lf 1646665) (lf 108807456308923179341512744) (lf 3408225))) (node (node (node (lf 4764917767) (lf 10939990040) (lf 4764917767) (lf 4764917767)) (lf 15906250925) (lf 1080978823225868432) (lf 16309182643)) (node (node (lf 10035389090457605750792) (lf 123156980039726) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12416622771) (lf 119311441764505) (lf 3187075)) (node (node (lf 6107127827) (lf 128657893703776) (lf 6107127827) (lf 6107127827)) (lf 139100906021045) (lf 1585337444088905808) (lf 3309881)) (node (lf 6912548903) (lf 8560262142083443769480) (lf 130307900334283) (lf 3342697))) (node (node (node (lf 9740205152083657170950) (lf 10469269532) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 96768768688270) (lf 133605361344659) (lf 9298262528114529304756)) (node (node (lf 14161191059) (lf 126456320278586) (lf 14161191059) (lf 14161191059)) (lf 170428060712982) (lf 1558296054712582170) (lf 3457297)) (node (node (lf 1286173) (lf 16913309820) (lf 1286173) (lf 1286173)) (lf 614467) (lf 1876069) (lf 3260741)) (node (lf 7046897705) (lf 1053962173196812426) (lf 68727060930637) (lf 3359091))) (node (node (node (lf 11476885643) (lf 138548935098396) (lf 11476885643) (lf 11476885643)) (lf 11879702673) (lf 14832836821) (lf 13872496542763149099064)) (node (node (lf 1677910035) (lf 15704342595) (lf 1677910035) (lf 1677910035)) (lf 33539064487963) (lf 68725718605909) (lf 3473695)) (node (lf 10537345169) (lf 1876181) (lf 1612345848116068390) (lf 3359063)) (node (lf 32438747488267) (lf 15906611405) (lf 62129722695761) (lf 3187075)))) (node (node (node (node (lf 1597579) (lf 117657408552976) (lf 1597579) (lf 1597579)) (lf 3288703019) (lf 62128917192781) (lf 1666395641519816786)) (node (node (lf 96216999387275) (lf 16107462768) (lf 96216999387275) (lf 96216999387275)) (lf 133603213615283) (lf 48934106505241) (lf 139104597278908)) (node (node (lf 10330573028832560988168) (lf 123159932829786) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 68723570860077) (lf 139103322218709) (lf 3457327)) (node (lf 10773348927599370633250) (lf 5973352521) (lf 132506789404841) (lf 3539297))) (node (node (node (lf 11208302727) (lf 13087473688) (lf 11208302727) (lf 11208302727)) (lf 1433647) (lf 63228026200147) (lf 68727597867123)) (node (node (lf 1204243) (lf 128654538260526) (lf 1204243) (lf 1204243)) (lf 12685090997) (lf 123709622493337) (lf 3285391)) (node (node (lf 50031738707979) (lf 138553498501216) (lf 50031738707979) (lf 50031738707979)) (lf 16980091061) (lf 15101305041) (lf 3473723)) (node (lf 6912532487) (lf 5167996939) (lf 129758144512202) (lf 3506539))) (node (node (node (lf 1006739467) (lf 10469531676) (lf 1006739467) (lf 1006739467)) (lf 26941189365777) (lf 1744981) (lf 1892567)) (node (node (lf 14161240211) (lf 12483231802) (lf 14161240211) (lf 14161240211)) (lf 8120639541) (lf 121510733373595) (lf 3178773)) (node (node (lf 10478164980977407000588) (lf 15436021862) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1663171) (lf 958565) (lf 3244363)) (node (lf 15637749927) (lf 7315497035) (lf 110016824881924623227781164) (lf 3506547))) (node (node (node (lf 24740957921293) (lf 12483584058) (lf 24740957921293) (lf 24740957921293)) (lf 16174686381) (lf 1761367) (lf 70926889558077)) (node (node (lf 1677910023) (lf 16241279043) (lf 1677910023) (lf 1677910023)) (lf 1414163272303001626) (lf 68725987057749) (lf 3195173)) (node (lf 15100780689) (lf 6912811079) (lf 15638257831) (lf 3490135)) (node (lf 90067113590792198824411146) (lf 5436399631) (lf 13577312604388730732592) (lf 3416479)))) (node (node (node (node (lf 1105927) (lf 126453501706256) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 62128917192721) (lf 16443662563)) (node (node (lf 95667176464518) (lf 1335416) (lf 95667176464518) (lf 95667176464518)) (lf 1089970077883973778) (lf 66526426865689) (lf 8658067577)) (node (node (lf 1946378251) (lf 128657491050586) (lf 1946378251) (lf 1946378251)) (lf 11658617006051033448476) (lf 139103053717661) (lf 3162419)) (node (lf 1876137) (lf 7047028745) (lf 1080992018976014504) (lf 3342691))) (node (node (node (lf 13355835527) (lf 10201374744) (lf 13355835527) (lf 13355835527)) (lf 1360113478899417126) (lf 63228026183699) (lf 68727597867061)) (node (node (lf 1812127763) (lf 138550143057966) (lf 1812127763) (lf 1812127763)) (lf 16443154581) (lf 1008925627905540248) (lf 3449251)) (node (node (lf 102814874558603) (lf 15705350250) (lf 102814874558603) (lf 102814874558603)) (lf 139100905971869) (lf 63229100089443) (lf 3244349)) (node (lf 127005338427527) (lf 7181262859) (lf 129207784521898) (lf 3342701))) (node (node (node (lf 5033287691) (lf 123155772080156) (lf 5033287691) (lf 5033287691)) (lf 62125695688721) (lf 5704933397) (lf 66528306077785)) (node (node (lf 29139004497941) (lf 14631329882) (lf 29139004497941) (lf 29139004497941)) (lf 66524279119897) (lf 120960977551514) (lf 3490073)) (node (node (lf 14832345243) (lf 15704457322) (lf 14832345243) (lf 14832345243)) (lf 1646787) (lf 2007269) (lf 3440975)) (node (lf 12416524425) (lf 5436448781) (lf 139104127639757) (lf 3342709))) (node (node (node (lf 1171471) (lf 14362632278) (lf 1171471) (lf 1171471)) (lf 132503030800529) (lf 1540279456911474710) (lf 14020102025498824900700)) (node (node (lf 5838659603) (lf 16912449603) (lf 5838659603) (lf 5838659603)) (lf 103916399648923) (lf 68725987057693) (lf 3326245)) (node (lf 1843353) (lf 5839052807) (lf 1908841) (lf 3391835)) (node (lf 129204361732267) (lf 183623811153934) (lf 132507057856689) (lf 3441023)))) (node (node (node (node (lf 1543626759) (lf 9664659472) (lf 1543626759) (lf 1543626759)) (lf 12684992683) (lf 123709085524113) (lf 134706483716275)) (node (node (lf 44533509398537) (lf 11677491246) (lf 44533509398537) (lf 44533509398537)) (lf 7852171315) (lf 66526426767385) (lf 8658034785)) (node (node (lf 50029725442067) (lf 138553095848026) (lf 50029725442067) (lf 50029725442067)) (lf 12685107373) (lf 1843297) (lf 3408183)) (node (lf 1026919682631073954) (lf 13490512009) (lf 1630362445917470794) (lf 3539303))) (node (node (node (lf 1122313) (lf 131951596797976) (lf 1122313) (lf 1122313)) (lf 97318524510375) (lf 120410953392339) (lf 139104664576181)) (node (node (lf 5570256915) (lf 119859250413626) (lf 5570256915) (lf 5570256915)) (lf 3825524759) (lf 51133398212635) (lf 3383707)) (node (node (lf 837755303000948874) (lf 16242221170) (lf 837755303000948874) (lf 837755303000948874)) (lf 1548465) (lf 133606435250403) (lf 3547567)) (node (lf 3288670247) (lf 129207314768011) (lf 62129722712109) (lf 3457393))) (node (node (node (lf 80396297311661228071944203) (lf 128653330300956) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 132503030849709) (lf 7852433429) (lf 66527500640313)) (node (node (lf 954848893111279762) (lf 1597541) (lf 954848893111279762) (lf 954848893111279762)) (lf 12416524441) (lf 53332555817045) (lf 3490077)) (node (node (lf 19193348118) (lf 138554572243056) (lf 19193348118) (lf 19193348118)) (lf 1745097) (lf 57731273252903) (lf 3162451)) (node (lf 1400875) (lf 15906480331) (lf 8855504637150434525356) (lf 3449251))) (node (node (node (lf 3154255887) (lf 15033720928) (lf 3154255887) (lf 3154255887)) (lf 3959857203) (lf 972895731106496662) (lf 14020088509751603462204)) (node (node (lf 5838659591) (lf 14362124374) (lf 5838659591) (lf 5838659591)) (lf 103366643826842) (lf 123709890977997) (lf 3162411)) (node (lf 319523) (lf 118210990497927) (lf 66527500755017) (lf 3244381)) (node (lf 129205167055019) (lf 6510223437) (lf 132506990739632) (lf 3277185))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x259e4098257114d 0xda24b4c40907e5 0x1fcc370496b8742 0x25b63ef870c8dc3) (w 0x25be49285791259 0x2574494849d107d 0x25ce096815e92e3 0x1ef24bac7df0fb9)) (q (w 0x4b446047bd8fbe 0x199435e87e492ef 0x12b41b447e58dd6 0x1c263f98708895b) (w 0x1f744bcc7df0f11 0x25ee33285290fbb 0x231a4bec5790cc1 0x1e124bfc915025a))) (q (q (w 0x260e0b189818dc2 0x1afe35f87f10d29 0x1e124c2c7f30fb5 0x1fcc3f849878fe6) (w 0x262e34a87851313 0x1fcc394498d8a52 0x252c20b88168e53 0x264635c879a931f)) (q (w 0x26243ed49938ad2 0x198a4cac6951313 0x261438e49978fb6 0x26663f987ba930b) (w 0x1af4375499b8fe2 0x1d143ec87b2933b 0x1b222e6c3550b9a 0x7fc12546c98f1a)))) (q (q (q (w 0x267e0d582368f67 0x16ba4d0c1df0601 0x1eea30ec4d30c3a 0x1fec34a47098e12) (w 0x269637486bb1347 0x269e34a86bd0ff9 0x26a638787c10dcd 0x26ae1a783530b5d)) (q (w 0x5824d6c4170a51 0x7a411c49af825a 0x197e32f85f29363 0x26ce0c582910029) (w 0x19e238bc7e70e2d 0x26d634b86370616 0x16ca4dbc3990709 0x97c2ea824700ca))) (q (q (w 0x26a40b049b983ee 0x26f607581629377 0x26fe10f82230d19 0x16ba4e0c5d10bf9) (w 0xb740cf49c38ba2 0x235443b8014938b 0x27263c6878a938f 0x1d6a4e5c7c10eb1)) (q (w 0x273e38889cd8f1a 0xb1c4e8c6b70e41 0x27564c0852693a7 0x1e143bac7f30ee9) (w 0x276635d873093af 0x1b8c4edc7ef0e55 0x27664ec877a93bb 0x21ee46b887b0029))))) (q (q (q (q (w 0x277e44d88f90029 0x21fe43f88db0029 0x21be45d886f0029 0x1bdc1aa86b50e95) (w 0x278e3fb869493c3 0xda24d3c9a70e49 0x27124f2c5130a1e 0x129c25649c585be)) (q (w 0x12b635c870e894f 0x50e0a2800b0285 0x5160078013027d 0x279e1a7835109a5) (w 0xb1a4f4c7f30e39 0x1aec39149eb930a 0x27be37482c713db 0x27c62aa85570d15))) (q (q (w 0x1b944f9c7df0ed5 0x1d9a4fbc47913eb 0x27ee3ed89f98fe6 0x1b924fec66508f2) (w 0x1af43e249ff93a2 0x27b416447c58be6 0x3240844a018dd2 0x280e3e087f88213)) (q (w 0x8ec387c6950e1e 0x281e35e8712940b 0x282623c89f30ead 0x1fb2505c50906d1) (w 0x1aec3744a0d8fde 0xc74130819e8d77 0x22f448088771146 0x226c4e24a0f844a)))) (q (q (q (w 0x284618f8323128e 0x1bcc14586af0e31 0x240443b819e8d5f 0x284e3a0835490ef) (w 0x28560c4818b05f9 0x285e2aa85570d19 0x67a4e2ca15138a 0x271444dc9471136)) (q (w 0x1bda50ac2dd05be 0xbf235ac18f0d6a 0x1bde18f8343043a 0x21fa50cc32305fd) (w 0x91250dc8a703fa 0x7fc2d94a1d83fe 0x28861348342943f 0xbbc511c9db0e3d))) (q (q (w 0x14fc2d84a258592 0x28a63f98752944f 0x1fbc3bb4a2b8f0a 0x56a517c769145b) (w 0x1e642b3415b93fe 0x28ce4e586e69463 0x1adc5184a3587f2 0x1a6c34b892c8d6f)) (q (w 0x1a74350892c9463 0x1c864b68720946f 0x58a4b6ca3502c5 0x28ee4518a3993ee) (w 0x5251ec5790acd 0x249a51fc86b1142 0x46c4874a418a6e 0x1a7c4a74a4390ae)))))) (q (q (q (q (q (w 0x7f41234a45924a 0x29264d48162948f 0x26dc3014a4b8476 0x17fc1d18594936f) (w 0x46442e4a4d8c02 0x1e343fd4a4f918e 0x58a528c6e90ff7 0x1a7c4ae4a53934a)) (q (w 0x180a51bca371252 0x1efa52ac3a1074a 0x122445a46b98d72 0x13b44874a579146) (w 0xbc252cc857125e 0xb8252dc31103d2 0x230252ec1930332 0x297e13e828705fe))) (q (q (w 0x29861b5842908fd 0x1cb43e5c7df0f95 0x1f1e3f987c694c7 0x1782532c5b90bfd) (w 0x76430185ff07c6 0xd4423f4a67832e 0x6ac48a4a69869a 0x77c13e82fc94d7)) (q (w 0x14ae3ee852a94db 0x1782537c7db0cd1 0x19344a64a718aaa 0x192c4844a738c9e) (w 0xbfa539ca731206 0xb0a53ac2a7055e 0x8f253bc23d0e42 0x1f9c3524a798e42)))) (q (q (q (w 0x63c00086ed14f7 0x29fe0f181eb14fb 0x1992540c6310cc9 0x1fbc3e44a83893a) (w 0x2434317890a950b 0xc1c33c4a8794e6 0x2a2e327890a9513 0x19344854a8d929e)) (q (w 0x1a940004a8f92c2 0x8741a146a58d4e 0x1a9e1058207063e 0xb2416a8287151d) (w 0x9a43014a91858e 0x2a5631786129527 0x19a24e9c2d513a5 0x82254bc2c7130a))) (q (q (w 0x1fbc3854a99843a 0x92254ec72b1537 0x92a54cc24b1532 0x2a6654c81870312) (w 0x65413a833b0685 0x7a445a4a9f8326 0x1af43994aa1919e 0x1cce16a8a828d7b)) (q (w 0x15a2295c49d0a56 0x15442a14a838356 0x13dc33b4aa3831a 0x19c03485b6954b) (w 0x2aa62dc8678954f 0x1934496862f1255 0x18041d184249557 0x1942db4aad8bfe))))) (q (q (q (q (w 0x1c2411d4aaf80c6 0x2ac63ee86688e13 0x1842559c5d10b61 0x26643a94ab58c5a) (w 0x6840ef824a8ea7 0x2ade0ff82469333 0x2ae631683070d1d 0x2aee2bc84170be5)) (q (w 0x1a2a55eca230585 0xa1c30a4abf8ba2 0x282e2828a0a9583 0x19144df4ac389a6) (w 0x11a43224ac58332 0x3ac0ad82c4958f 0x40423f415b85aa 0x1f22564c013094e))) (q (q (w 0x2b1410347c99536 0x2b2e316868e958b 0x4ec26a4acd89ba 0x2b463e087ac959f) (w 0x1a2a569c5a50e5e 0x91a56ac691056a 0x91a56bc21f044a 0xcbc3474ad98396)) (q (w 0xa1c1774adb8c5a 0x2b7e0f485a295bb 0x1c7c570c7ef0f51 0x2b96316868c95c7) (w 0x177a573c4650895 0x98c1244ae98bf2 0x2a3429b8a8e95d7 0x2bbe2dc869095db)))) (q (q (q (w 0x17f2578c6bd05d9 0x6842ba4af38b1a 0x1ea654d87a895eb 0x17f254dc3230601) (w 0x11ac3484af78b72 0xd3c1a884da95f3 0x1d7e3f3875e95f7 0xc8c3474afd8e82)) (q (w 0x2c0612685f095ff 0x1eea581c5bb0cf9 0x16ec2f84b0593f2 0x2c263ef8798960f) (w 0x198a585c4ff06d1 0x7542ca49eb93d6 0xda2586c5fd0c02 0x8da587c4a50952))) (q (q (w 0x13f458547218e42 0x2c4624886649617 0x168a589c2010495 0x1f143894b1595a2) (w 0x20bc41380148e27 0x453d87408f8b 0xa1453e482786aa 0xad43244a7b84fe)) (q (w 0x64400a4b178d0e 0x2c6620e83688323 0x63a58dc31f0601 0x11a434549e193c2) (w 0x23ec0918852963b 0x1c8639082c8963f 0x1f0a2a0c5510a81 0x140434747c38f1a))))))) (q (q (q (q (q (q (w 0x1abe357818e9643 0x2c8e26d83dd09a9 0x1b8a592c0ed02bd 0x26243324b278fde) (w 0x2ca631789898d2a 0x1fd2595c98b0a49 0x1a542618b2d945a 0x19343278542965f)) (q (w 0xeac1da88268a87 0x2cce4ee82f09663 0xf0a59ac119164a 0x2cde26a84d300d2) (w 0xb1459cc9ff02c5 0xab431086449677 0x17861f385e0967b 0x17fa59fc5ad0609))) (q (q (w 0x16ec2cf4b4184ea 0x2c9e59387769687 0x2d1609684c712e6 0x1ddc0b283ed098d) (w 0x1fd439f87ef0dd6 0x10ac41346eb8ffa 0x15dc3014b478866 0x2c6620c8b189693)) (q (w 0x2d2e1d9811b098d 0x130c3d687c10ef1 0xbf23d6c3b30b4a 0x14a25a6c2ad056a) (w 0x4640af4b4f9302 0x2b6656c824a96a3 0x275e26289d70a49 0x294634a8a5102c1)))) (q (q (q (w 0x1e343e74b53811a 0x1e2a3e7c77b0c1e 0x104c2f5478b8f86 0x1024293457b8af6) (w 0x2d564d382c48f87 0x27b616289ed0edd 0x1f045abc7f90d29 0x26940af4b598eb2)) (q (w 0x2d764ff82c496b7 0x174445b4b5f82be 0x2d8e0408a5296c3 0x1a5c5b0cb611161) (w 0x25e42924b658d3a 0x27d40b149798ed6 0x57a5b4c47716cf 0x10242f54b6b969e))) (q (q (w 0x3f44fb815e96db 0x2dbe201852893ef 0x2dc629484091161 0x1fcc45b87850ba2) (w 0x1a5459587f109c6 0x1a543fd876e96e7 0x1fd434a47fb88f2 0x2dde27b8b2a96eb)) (q (w 0x139445b832b1095 0x138c5954b7989c6 0x1fb43f787f496f7 0x19dc5bfc69516fb) (w 0x1d2e3a583549703 0x1fb43f787870a49 0x2d823f6c4e30cee 0x149429484e30812))))) (q (q (q (q (w 0x2e0e26e852496c3 0x19e25c2c0fd0ff5 0x280c3cd4b878fd6 0x15e42b1879b8d2a) (w 0x261c38e4a039162 0x1fc44c385228e3b 0x261e3c6876e8fe3 0x2df634a8b7d0cf9)) (q (w 0x2e125b9ca5716e5 0x19344518b8986ea 0x3f44b64b8b915a 0x5d41fe88070102) (w 0x1af43fe496d8a66 0x2cc25c6c69505e6 0xfcc23d808b0866 0x1ba43ad876f02ca))) (q (q (w 0x1a544d186eb0f1a 0x21a444f80fd0236 0x144442583751152 0x1244414896d09ba) (w 0x229c5c58481091a 0x228c1ba88b516e6 0x22b422788a50c9a 0x2e0c4c0815e8dd3)) (q (w 0x19344518a5701fa 0x134c08984fd114e 0x1fb2375c6e909b6 0x18f445b862d0b72) (w 0x1fb60bb88288eb7 0x1c925b9c3231139 0xb545aa47258e7e 0x46c4254b8381e2)))) (q (q (q (w 0x25b426e8511098e 0x1fd43f7877706ea 0x229c41483a90d2a 0x2e2c2408a570922) (w 0x228c37588ad114a 0x2df2288c8b50c9a 0x18ac4d9889d0622 0x1374283846b1096)) (q (w 0x25b441447779142 0x295c24888a70feb 0x1ddc5c28b8b8902 0x18aa3bbc8b51146) (w 0x141431e84d5019a 0x541ba8777116e 0x19344518511077e 0x228443586eb0b4e))) (q (q (w 0x1d6a288c8ad0b72 0x27f23adc8a514ae 0x20a424880f105aa 0x1d6c453837512da) (w 0x22d432688a3115a 0x1d6e23584690c5a 0xdd43bbca571709 0x22b45c7c8a313fb)) (q (w 0x12440788a089723 0x25b41fe882907e6 0xdd45c888a70a66 0x11ac3ad84d30752) (w 0x193445188ad08d2 0x1e2c291475b916a 0x2dd23c5c4090bd6 0x1d4c2f5496d8fde)))))) (q (q (q (q (q (w 0x1fd23a9c40912d2 0x27dc3fac4810922 0x229c27e84d50226 0x16e445885790ea6) (w 0x19344518375116a 0x1dde3bb88a28ea7 0xb1416582750685 0x11e43b7878d0e46)) (q (w 0xa3c17b819f01fa 0x282613e88ab10d6 0x2e0c23684af1051 0x1fd450482930556) (w 0x1ddc45384fd09aa 0x9f41ba87530baa 0x1bac1d485a70c56 0x228c45a875b0dd2))) (q (q (w 0x22b428880050c9a 0xb22288c64b10d6 0x2d9445a45a78e4a 0x26544be45118a22) (w 0x138c52b878a8dd3 0x1fd45c246eb8d32 0xdd437588a70ea7 0x228c45a88a50af2)) (q (w 0x16e4456864d09a6 0x22c434c83e707be 0xda42eb88b70ba6 0x192c45588a10a22) (w 0x17ac58284748a23 0x295c350840906ea 0x1fcc3c28b608dd7 0x1d6e1ba84750ece)))) (q (q (q (w 0x14ca3bbc0fd02bd 0x1a523c5c3e707c6 0x1f9c3a0486b9336 0x18d429e83550f22) (w 0x17ac4be8563080a 0x1e343dd87db0f3a 0x11d43b3876f0fe6 0x1f523a0c3750af2)) (q (w 0xd5431c87490f06 0x1dbe2bc85628ecf 0x10043b587bd0bd5 0x15e41ba874108ea) (w 0x1ef64f984768e83 0x1caa3a2c74506a9 0x1fce178872b92da 0x22dc1ba8b8b0e81))) (q (q (w 0x21a444f85d707ce 0x22b42dc85991152 0x22c445a8b651146 0x228c2dc86ea8e83) (w 0x22b445a88b10af2 0x25b616a87ec8dd7 0x25b433484910fd9 0x17ac3df87c10fc2)) (q (w 0x1bac453853307fa 0x1d041b4846108c6 0x228445588b10af2 0x144421485b90c0e) (w 0x1934451864b115a 0x1d6a375c8b516ca 0x2d9445188ad14ae 0xdd43a94741916a))))) (q (q (q (q (w 0x118c4528741114e 0x1bac2e983690882 0x22b445188b516ca 0x1444214864b0c9a) (w 0x16ca288c8a11156 0xbca375c1df0752 0x3dc23d4741825a 0x134a07bcb471662)) (q (w 0x131a3a9c3bd09fe 0x1d241aa475b825a 0x173610c85cc8e93 0x149a3dfc7f10d29) (w 0x2043f0c3f71456 0x25b657e83548fe3 0x136a3bdc78d0ef5 0x280c456497d827a))) (q (q (w 0x16bc03583c0932b 0x1cac177499b8b62 0x18f4287868a9407 0x1a7c45b88a71413) (w 0x1a2c45b4a2b8d2e 0x2c164c5852695fb 0x26525b0c3070685 0x12e44cd89958a6a)) (q (w 0x22b41ba83631142 0x13f43fa8b889717 0x144445a8b8b114a 0x22b432688a306ea) (w 0xed41d580f69717 0x15a41f9857f035e 0x1dac3cc87590ac6 0x1fdc3fc87df0f82)))) (q (q (q (w 0x12e44cd85350d2a 0x22844548869113e 0xdd42278363116a 0xfca07bc64d1146) (w 0x13f426983a916b2 0x2c341fe80f7114a 0x22b445583751716 0x3de288864d1146)) (q (w 0xed634a8b2d0989 0x2e3a3acc32105fd 0x3dc45388ad0c9a 0xf744ca85ae81ef) (w 0x1dae45683750fea 0x1a2a3cccb891159 0x1dac3cc47f793ca 0x1fe658c8b0c8ed7))) (q (q (w 0x193445185110ed6 0x228407b8369116a 0xdd41f940f79156 0x3dc4fe88a68ed7) (w 0x3de32688a3115a 0x28ac45887f9114d 0x22d407b869d0d3e 0x192c28888a11156)) (q (w 0x1fe6040816081ef 0x22d24cac2f11139 0x20440349fd8d3a 0x2a8e1a98aa29457) (w 0x6e22a0c18d0a81 0xd4422441b9830e 0x19162ab86448893 0x1512323c5570c8d)))))))) (q (q (q (q (q (q (q (w 0xd341c14545831a 0xa5e0c582968707 0x812226c3510899 0x62410442058312) (w 0x81e0c482068413 0x112a1e0c34f0781 0x61c0dd444b86a2 0xe161a683848377)) (q (w 0xa52321c5570c85 0x62c14942958316 0x19262ab86488527 0xf12105c1890415) (w 0x15542ef43c5869e 0xf0e1a783c28bbf 0x164a1e3c34f078d 0x154c2cb45938aa6))) (q (q (w 0x178e2aa85e28b2f 0x2b9a2cac5530b29 0x155c5634ae786a2 0x2cb62ab8b3c958f) (w 0x150a58bc46b162d 0x6040f84543831a 0x161e2a5858683e3 0xdf231cc54f0c71)) (q (w 0xd1c1dd437d868a 0x7ce0c081f28777 0x162a2c4c54b0b11 0x153c31d458b8a96) (w 0xa2e0c1828a8c77 0x172a2e7c54d0b9d 0xd2421e45cb8a9a 0x10e61a48438887b)))) (q (q (q (w 0x7ba21dc3490875 0x5fc0d841ef8302 0x14ee0c2853a8363 0x14f229cc1850a71) (w 0x1a7c399453d830a 0x2ba62aa8ae88e67 0x285259ec6a11359 0x6243534a119422)) (q (w 0x14ae34f852a8d4f 0x2cc250ac18114fd 0xd245a34a7f868e 0x26de1a689b69663) (w 0x2562c1891589 0x1acc00046b18d62 0x1aa635480008d67 0x2355c6ab0001))) (q (q (w 0x1b0401540018d5a 0x17e362805e8057 0x63a061c6cd0185 0x1bbc0c746ad8dda) (w 0x1b16378818e8d83 0x63a366c6f3031d 0x1d0c1aa418f8dea 0xd563a383548ddb)) (q (w 0x1a8a34ac7fd0d29 0x1fbc36e46a38ffe 0x17e3f7805e8dbb 0xaa36ac7df0da9) (w 0x1f7c061402b8fbe 0x1b1e3e086c68187 0x1b7a36bc78d0dad 0x1cfc36546df8f1a))))) (q (q (q (q (w 0x1b6639f86d88d97 0x1bfa377c7e70f21 0x1fa435446f18fce 0x1b063f486c08d53) (w 0x1aaa376c7e90dd9 0x1f6436246ab8fb2 0x1bce3ec87448d8b 0x1bea37ac7b90f25)) (q (w 0x1ee438146fb8f72 0x63dc80008dff 0xd52366c7b90d99 0x1e0c3b143558f72) (w 0x1ac63c186b08e07 0x1c1a39fc7830e91 0x1cf439d47078e7a 0x1ace39e86b28e77))) (q (q (w 0x520c3c1870029 0x5f400a418d831a 0x6260c4801482fb 0x520c5c18b0029) (w 0x221c00a473d9106 0x1d1644980148e87 0x523a3c88f0029 0x225c00a47499092)) (q (w 0x1e0e44580148ec7 0x67a00ac8050029 0x340cf4007800e 0x46008819e801b) (w 0x14ea0cfc873033d 0xd2c29c453b8696 0x14f61a5853c8a73 0x14e229dc5490a75)))) (q (q (q (w 0x152429e45398a92 0x1e361a985408a7b 0x2cb22a2c5510a89 0x155c58b479188ca) (w 0x150e1a985428f27 0x5f20c6c3530319 0x237c39e417d90e2 0x67e470819e8e7b)) (q (w 0x1d0a3dcc3e315d1 0x23c43a2474391ca 0x1d1e47687468e8b 0x1d8a3a4c8510e91) (w 0x23a43c1476391ea 0x5640680148f07 0x2dea3e0c3231389 0x188c4cd47d98d36))) (q (q (w 0x22ac45083690882 0x1cfa3efc0f70a22 0xfea3f3c48d090a 0x272c264847b02b2) (w 0x278c5ab8a2d13e6 0x1fd43cc47e996ea 0x22dc34b83dd06ea 0x1fdc45188b50b5e)) (q (w 0x1f7c30c864d0c46 0x144445588a1115a 0x1daa3ccc64b01ee 0x1fdc45b476b8766) (w 0x15e42f585b90b76 0x1e6445788ab1142 0x1fbe51687548fbf 0x1daa3fac9db05dd)))))) (q (q (q (q (q (w 0x165430147f787fa 0x1ff653882270326 0x228c5ab89cb0fed 0x22dc34b88ad114a) (w 0x1c0c547ff8a66 0x1f7c4584805801a 0x2cba3efc3fd0832 0xf9c30048498766)) (q (w 0x220e033820690e7 0x221e17f80670281 0xc1417f821f040d 0x17c2445c00b019e) (w 0x20451d488f90d6 0x1c6e358871a9127 0x225e33289fb08ed 0x238620c89fd1161))) (q (q (w 0x22ba4e2c08102c5 0x229445187990fee 0x2e0c3f649fb8c9a 0x118c235862b04fa) (w 0xda445a88a30a82 0x1e6432688a11156 0x11a431e87fe8fdb 0x22d43268799115e)) (q (w 0x20a413e8b828fff 0x14cc23084af0c56 0x2d5c4e587ff13f6 0x228c45685410fda) (w 0x22844558369116a 0x18aa3f6c7990c9a 0xbbc264827d0852 0x1d5435e8a2d0766)))) (q (q (q (w 0x193445187f70eba 0x9f43fa86e28eab 0x1184414862b164a 0x48c3aa853302ee) (w 0xc8c19a889d1096 0x279431e868f060e 0x22943f68697116e 0x1e642a088ad115e)) (q (w 0xda445a864d1146 0x2cda3aac8a11156 0xda427e84410f32 0x1d563aa88a11156) (w 0x6bc20280531661 0x17ac1fd84c70986 0x1eec4e5877b0ace 0x1afc5ab89a31612))) (q (q (w 0x15e41d9837513c6 0x2c3445b88b10b76 0x13741f389e507c2 0x21a445488ab1142) (w 0xf2445a88a3115a 0x22bc452864d0eaa 0x46c3bb47ed8f32 0x14cc25a816b1096)) (q (w 0x2d5c4ce89cb0fee 0x228c45687ed0d2a 0x2294326875506c6 0x2c323ccc799115e) (w 0x22dc45887ed8bb6 0x22ac47086970d3a 0x1f7a3fac755116a 0xf6c269861910d6))))) (q (q (q (q (w 0x224a3efc4ff116a 0xdd40ba880701fa 0x1f7c2998481096a 0xd8c3fa879909fe) (w 0x22b432688a30eaa 0x1d56519816089ff 0x20408d879987f6 0x5e40b888071096)) (q (w 0xddc1b688268fbf 0x1fde43585ea8feb 0xff42118a2b07ed 0x21ae35c85f08fff) (w 0x1d92449cb5907ed 0x1c51f48e18d66 0xfda4fdc00d0022 0x20420687558eaa))) (q (q (w 0x212c08d8b249457 0x28ee0bb81711052 0x1ef637284910f79 0x2d82574c3230d21) (w 0x16ec4474b178596 0x2cb621484d4911f 0x192c27f4b2f8226 0x2d1e21b8a7e89ff)) (q (w 0x209a5b0c4c5098e 0x3ac5ad4b7b891a 0x131451784769713 0x2e2e218849101da) (w 0x131244bc0f1112d 0x166c33b4b8f964e 0x2e4650684c30c1e 0x572580c5b91601)))) (q (q (q (w 0x11943474b9393ea 0x2e5e1438b5e972b 0xd0a5ccc2230bc5 0x3b43de4b9b8596) (w 0x5dc41484311476 0x28ee07884768f7b 0x61a5cec5b90bd5 0xb5444b4b9f806a)) (q (w 0x12440768b68912f 0x2e8e08d8a509743 0x86c2e5873f0f69 0x2e9e32788ac974b) (w 0x1b0636087a30b0d 0x1fe437389cb0ffd 0x2e823ffc423100e 0x2ea60bb88290102))) (q (q (w 0x2ea25d5c9a50ff1 0x40c51f4bad8852 0x171c4f04ac99592 0x44c26b4baf8b92) (w 0xbe41024bb18752 0x2ed62ea85fe9767 0x2ede08d84ed0989 0x2bf6316862f15f9)) (q (w 0x19125dcc2b50d21 0x9f417f4bbb856a 0x1f3c2614bbd8226 0x1a2c5dd86908f9f) (w 0x2efe1ee85ae9777 0x10ea4fdc8ab13f5 0x2de43484bc192da 0x18fc4fd4b7989ba))))))) (q (q (q (q (q (q (w 0x16405b86b29787 0x2f161d985a30992 0x11d426183eb0a45 0x268c4f98a2d1392) (w 0xdf21f5c9e316ea 0x71c2c34bc78046 0x2f2e4c48bc98cc2 0x22bc1d985370b3d)) (q (w 0xda25e6c5b90ba2 0x295a28bc5170a32 0x22ca28cc8b30c9a 0x1ad43db4bcf8c9a) (w 0x2c762338b1c8f6f 0x9c613b827113f5 0x2eea13bcbcd174d 0x1d345e34bd1963a))) (q (q (w 0x148437683f707e6 0x70c3314bc78932 0x19da5e9c5850be6 0x5a44144bd58b76) (w 0x13945ebc49d1096 0x268c4e485270a52 0x172a5ecc8b50812 0x172e33b867b0436)) (q (w 0x2d6c0b0801f16c1 0x201c0b3884b0236 0x21a445485270816 0x1264249849d1052) (w 0x268c4e4877b0d76 0x15dc57b4b61916a 0x2d865b08b2a95ef 0x2f3445783b3178d)))) (q (q (q (w 0x138444f88a90ba2 0x122427188b709be 0x201c04089ae978f 0x22dc5bc8167113a) (w 0x20a4272884b09c6 0x2b845e388b5093a 0x268c5ba86bb139a 0x2f644588b61116a)) (q (w 0x9de13b88b682cf 0x102c40382790c01 0x9dc5e3c52907fa 0x22ba13bc9a31392) (w 0x227c2dc85d1178a 0xdb43a58bc710d2 0x10c423b847506ee 0x272457082771146))) (q (q (w 0x268c5ba89870ef6 0x137c270889f1152 0x22c45b084e3116e 0x14640b3c16717b2) (w 0xe741cc85fc84ef 0x18041d185fe873b 0x2d8613c86028a33 0xfea5e2c167179d)) (q (w 0x29fc35284c700a6 0x14f423c8569004a 0xffc39f8a130f2a 0x28b44e689c90a46) (w 0x2dd44d189f31612 0xfac215843313c6 0x192c4568a7f86ea 0x22a42cc8511070e))))) (q (q (q (q (w 0x59c4598869113e 0x144613b8bc51146 0xddc23c801f07f5 0x100c1ff8b31178f) (w 0x131c2d1852300b2 0x28b457089cd1392 0x278c5ba89a313e6 0x16e428888af0766)) (q (w 0x228c1f588691152 0x22b2288c277178a 0xe1c4cd8a7f0a7e 0x22842cc80f706ba) (w 0x12e4434889f1152 0x3de1f584291166 0xfec2d283750a75 0x2f1c352805300b2))) (q (q (w 0xffc39f8a130f2a 0x272426385230806 0x27cc5168ae1139a 0xecc4f18b751346) (w 0x10ac28880f7115e 0x2f1445183eb0866 0x59c434889f1152 0x12ec4b440f784ee)) (q (w 0x192c45643eb88ea 0xfac1ba842b9166 0x278c4d189f3139a 0x14460b3842a87d7) (w 0x16e42e885a3115d 0x2de418389948a7f 0x2cc402a853f0d22 0x2f1c1f983fb0806)))) (q (q (q (w 0x273423a84bb097a 0x268c35e89f315c2 0xdd434a89e316ea 0x228c1f588b10a22) (w 0x137443488a9178a 0x3dc27188b709c2 0x2cda07bc27702ce 0x59e45085d10bb6)) (q (w 0x15fc2b382bf0cd1 0x2c2444f88a906aa 0x3b4414427792ea 0x22dc27b884b02d2) (w 0x10a426e88a502ce 0x278c4f9847508f2 0xf341f9416786ea 0x9c421243eb87a6))) (q (q (w 0xd7c1b185fd0bfe 0xad433085771776 0x22d4348868b0c5a 0x15c03e86b284e3) (w 0x10841fc83f3100e 0x21a444f85fd07fa 0x22ac1fe8b0c80fb 0x7c35945118ab2)) (q (w 0x14fe1fc83f300ae 0x2ec29f807d0a21 0xdd452b847908ea 0x1d2c44f88691146) (w 0x18bc33085770afe 0x10f43038271116e 0x59c1f582770ec2 0x11d423c84530176)))))) (q (q (q (q (q (w 0x268c4f98975139a 0x227c454837513c6 0x137407b851f116a 0x27ea03eca571146) (w 0x15dc2c7866115b6 0x201c26e82790c06 0x278c4ba88ad0bba 0x2f24594416787fa)) (q (w 0x1bb43d1842b0c5e 0x102c0b388b709de 0x227c454840307fe 0x1f42f28a57116a) (w 0x295c29489e312ea 0xf0a0b3c9a31392 0x25d45e5427787be 0x11d637687a313c6))) (q (q (w 0x22dc279862f16de 0x22a4215860704e2 0x137428f88b5113e 0x25d403e85e514ae) (w 0x59c4d189c913c6 0x22dc32582708857 0x25d40b3842b09de 0x295c26e851f13c6)) (q (w 0x263203ec07d115a 0x1f445881678812 0x1dfc27d407d94ae 0x30421c442b8de6) (w 0x16ba288c6110c1e 0x201a3bfc5d3077a 0x13dc425840b02da 0xfcc02b83ba8f47)))) (q (q (q (w 0x14442ad853707f2 0x284c3a7875f0f46 0x18bc330857f0de6 0x25d43e5889f1152) (w 0x13cc4d189cd13c6 0x100c204847509de 0x13bc279889f1152 0x193445985290c5e)) (q (w 0x1f423780f7116a 0x58223ac9a31392 0x135c089852907da 0x22b429b859f0752) (w 0x16e42e888af0c9e 0x1f426e851f04e2 0x278c4ba8695133a 0x268c4e48b7515c2))) (q (q (w 0x3dc4528475116e 0x268c4e48b710c0e 0x2f5a138c07d179e 0x2e9c03e447589ee) (w 0x17cc1ec85cc8ab7 0x13522bfc5790bd6 0x119410f83bf1766 0x2eec34885af0b62)) (q (w 0x15fc45885d1157e 0x22d444f88a90b32 0x156455188b709ba 0x63c0f28b728b9b) (w 0x15942dc81a70b42 0x18cc32b8afd0d1e 0x284c3af85110c5a 0x21a444f88a90e7e))))) (q (q (q (q (w 0xf342cf46f38a6e 0x1bcc45a474f87b2 0x278c3e58b0908de 0x1d3c4578b7515c2) (w 0x156c2e688af0a6e 0x2dd45ab8ae10d72 0x13743038475116e 0x126407b88a500fa)) (q (w 0x22d413885210926 0x1f603e864d1166 0x1ad43d342719656 0x1cfc3da85ca88eb) (w 0x156c1ff85268ab7 0x126444f88a90b32 0x156e31785e50926 0x14dc2e0896d0a21))) (q (q (w 0x272433b855b115e 0x2dd44d187cb141a 0x18bc32788ad13c6 0x126444f88a91166) (w 0x1f432684930912 0x22d413880f714ae 0xbe410f82048ab7 0x11fa2e0c4d50d22)) (q (w 0x1704505839d1592 0x2eea2e5c8ab1142 0xefc2e5843f0996 0x2a8c2d785b1077a) (w 0x167a265c5d10c9e 0x172e35683ad0b8a 0x16942e2805503dd 0xffc1d683f70b3e)))) (q (q (q (w 0xa1c3b086ff06aa 0x227c45486110a22 0x172e2e58a128b8b 0x28fc144804d0d49) (w 0x394080810316aa 0x2eea081c869113e 0x167c18285b9099a 0x227402683b7158a)) (q (w 0x9f414482870d4a 0x11fc214843f0c2a 0xde40d385cb0206 0x18cc2b1856506d6) (w 0x14dc2e286570cb2 0x2b844e6864f115a 0x2dd44d18b090f96 0x22cc26588af13c6))) (q (q (w 0x21a444f88a91156 0x124c24484990902 0x9c424e882914ae 0x22dc07b88a5116a) (w 0x9c452b864d0ab6 0x3de3178bd4809b 0x22c4204807d1609 0xab4322404d809a)) (q (w 0x40e1d483f680fb 0x1702138c4cf05fd 0x2afc2d88bbb08ca 0x188417f44cb8ba2) (w 0x185c2d8455b8d1e 0x171615482968b83 0x57a2e5c3050602 0xe944e045cd93aa))))))))) (q (q (q (q (q (q (q (q (w 0x33c22543a18742 0x344445462189ae 0x1bce377853a8cb3 0x18aa37fc1fb0bc5) (w 0x1bfc2d7474f8b52 0x7ec18046ff8b6e 0x10a430947a3863e 0x3ac52947b589aa)) (q (w 0x201c44ec0811117 0x229c0bb81791052 0x176c5dd404d809a 0x25a61e184d6915b) (w 0x2cdc225800b019e 0x266c2c68aa292db 0x1a324cac5d11382 0x28cc1fb4a3f9786))) (q (q (w 0x142c283836894af 0x16dc1f38b988a0f 0x1c040f8450b8b5e 0xf844b54a7f8d8a) (w 0x174c2fe496b88ce 0x188631084d2958b 0xa5a564c3350d21 0x2b6e17e8301019a)) (q (w 0x2bf64f187cb0c1d 0x11ea5b8c2b50c8d 0x2c644e04b7381fa 0x2d1e2178b4696f3) (w 0x2b125ccc3fd0c05 0x3ac0af4ac59632 0x2ece1f08368974f 0xd0a5e1c5dd0d19)))) (q (q (q (w 0x88c1024bc5863e 0x2f262ec868c978f 0x135a5e5c48b1475 0x175c5dd45078a0e) (w 0x18bc33d45d786d2 0x1f763ee85249777 0x2f36199832f13f5 0x15925e7c35f0a35)) (q (w 0x198a5eac581034e 0x182c1624bd78576 0x2f6e07e816297b3 0xda25eec2cb0585) (w 0x2c762e883a1163a 0x1ff25efc0fd12e5 0xaa414947fd87be 0x1ff63fe8b0c8527))) (q (q (w 0xc125f0c58f1681 0x2c9c0b24be38522 0x2f9e3ed866097cb 0x1a92456c3631159) (w 0xd8c2ef407980f2 0x2fae218847697d3 0x2da25eec72517b9 0xbc25b4c0ed0862)) (q (w 0x3b40b14bed93b2 0x175e4f285d697df 0x2fc63488b411799 0x229c5f9c69f1169) (w 0x2fde34b88b497eb 0x2fee0268bf9916e 0x2cea4fec9fd0099 0x27f44584bfd81d6))))) (q (q (q (q (w 0x1bc00e80a093fb 0xb643a686b506fa 0x101c33386ed0e96 0xfdc14c862d09d2) (w 0x1f7c4fd8693098e 0x28b44ba86c71396 0x754137833f0ab2 0x1b9437383b3049a)) (q (w 0x22bc3008b0d0dc6 0x175c1e485db0ff2 0x129458780810236 0x228c414884b100e) (w 0x1ef40bb817102f2 0xe9427f89e51166 0x22a445588a10aee 0x120445a8869113e))) (q (q (w 0xdf631f868e803b 0x228c29687bd1166 0x9d45878bcd13f6 0x17f430185db0bba) (w 0x22d445588a1003a 0x101e31f868c803b 0x164410e833f147d 0x2de42d989950c02)) (q (w 0x2d2c1d488af16ca 0x1fe43718a2d098e 0x144c42588070236 0x5e426e850f13ca) (w 0x22d400e853302e2 0x2fd445288ab1142 0x764fe8bfb009a 0x2a8a274c9cd0f5d)))) (q (q (q (w 0x266c5f88bcd0b1e 0xecc4578b650d22 0x5c4425811b0ffe 0x107428784ff116a) (w 0x27f400e8b190832 0x229445588a117f6 0x17f200ec04d17ea 0x2cda349c36907ce)) (q (w 0x176c2e8836908c2 0x1bb65f9804c88c3 0x2f423a6c0d10895 0x22ac45084ff08c2) (w 0x2eb445144618a02 0xd7425483a1166e 0x22c40bc880708c2 0x140445088b50d3a))) (q (q (w 0x1bb44538bf7116e 0x2fe21d0c01d009a 0x2fcc45385330a02 0xe861d0801d009a) (w 0x1b9c26989cb0205 0xff45d48bef0852 0x140404081771052 0x201c00e8697116e)) (q (w 0xe8434e88b10846 0x13445a869f114e 0x134c1df84ca88c3 0x228c21f8543166e) (w 0x106420e84ff08c2 0x22dc45885011632 0x1a7c34b869d114e 0x22ac45083a1116a)))))) (q (q (q (q (q (w 0x1a3200ec01d009a 0x10242f9404d844e 0x118609184c48743 0x7ca265c61f0b69) (w 0xc1227fc6ad0de2 0x77c12345b583fe 0x1bb61d984c68c3f 0x1bc62c18585175d)) (q (w 0x1aca3dec49d1655 0x1ac23efc1250252 0xc123ffc1270256 0x1a42403c3010552) (w 0x18bc307484b8a1e 0x228609c830090d3 0x1a42452c56f0489 0x24412448a98656))) (q (q (w 0x22be13582469157 0x91a45ac1ff0601 0xaa434748b784be 0x135c06784d29337) (w 0x27f6104824493f7 0x92251cc0ed1471 0x7fc1e14a3f84d6 0x2d961828b2309b6)) (q (w 0x19425d4c3b30b49 0xbf25d6c5410c56 0xf7c1e04bcd851e 0x12da5f7c5b70b62) (w 0xbfa259c4b306be 0x15cc0dd44b78522 0x89411386908ae7 0x2fce0e781ba97e3)))) (q (q (q (w 0xbf25fac1b50489 0x8e25fbc301019a 0x46c0b04bf984ae 0x1864232864497f7) (w 0x300650584d497ff 0xa5a601c2870c21 0x97c5264c05855a 0x281c11c4c078326)) (q (w 0x1c4e389823a9813 0x62a605c3db0849 0x118c5d94c0d8196 0x172a5d9c4db09ae) (w 0x61c1254c0f83fa 0x2af41774c118312 0x304e1f385e2957b 0x16ba54eca9d05d9))) (q (q (w 0x168a5e3c5b7178e 0x305e11c8c158f52 0x214a60cc417101d 0x69453e4c1b8a1a) (w 0xa1c30941a5835a 0x30765428612835b 0xb0a60fca07046d 0x152453e4c21850e)) (q (w 0x9bc5e24c238696 0x1a1e3438b70984b 0x8f25b8c2290bc5 0x18bc3314a9d953a) (w 0x105c4ad4c2792ea 0x30ae231844a9853 0x3002616c1ab1249 0x2bec1af8505172a))))) (q (q (q (q (w 0x2d261fe8b48972b 0x30be13f830b05d9 0x1b6036806f14f9 0x1be08f80d502a1) (w 0x16da08fc5370c21 0xfe2618c5b107be 0x10342f94c3386ea 0x1c3e387823c986b)) (q (w 0x281261bc08d14a5 0x10344094a058356 0x30ee07e84769873 0x30f6465811910c1) (w 0x16c261fc4f70a49 0x3f459d4c418baa 0x311634c85ea9887 0x2db2623c40907ed))) (q (q (w 0x2dc41804b6d8d42 0x1d5a5b8cc310b62 0x2bc434a46b78d6e 0x2bc635887048eaf) (w 0x99c40e41ef83de 0x3400387449893 0x13745744c4b927e 0x9740034c4d8b72)) (q (w 0x9744024c4f84c2 0x6241224c5184c2 0x61c0cf800d000e 0x21ba0c3c00d000e) (w 0x314e462800d000e 0x2e7a0c3c19f030d 0x2e7e123824500c2 0x2e7a629c01118a5)))) (q (q (q (w 0x440c34c5597ee 0x315662a8300830f 0x118c2264c5783ea 0x11ac3224c59899a) (w 0x29c262dc6910d1a 0xf8e2ff860307c6 0x136a3eec7dd0cc9 0xabc17e4c5d81a2)) (q (w 0x7440e6824498bf 0x318e1948ada98c3 0xf0a224c4630891 0x344632c4db1646) (w 0x2be657c864498cf 0x16c2634c5dd180d 0xc02635c1f70bb2 0x317a56bc1f515ae))) (q (q (w 0x2be43214c5f854e 0x138c27288668c87 0x66c2ea8a4c95f3 0x31be1b1842498db) (w 0x31c6432849d1045 0x31ce48e849d1065 0xfda63acb190c05 0x17442ff4c779452)) (q (w 0x31ee0e681ba98f3 0xfca63ec64f118d 0x11146324c7f8766 0x320e20585289903) (w 0x321653a829705fd 0x2be442a84f7123d 0x25e64bc8bea990f 0x7fc644c3e70bbd))))))) (q (q (q (q (q (q (w 0x2fba645c68f0d1a 0x7fc2db4bef83fe 0x323e3258bac991b 0x150252ccc8714b1) (w 0x2fdc31581ff0c96 0x150600984b7019e 0x32263468c890d1d 0x7fc1f14c918566)) (q (w 0x13342244c93848a 0x1336315864d0893 0x90a64ac1b31155 0x325e13181b30122) (w 0x326601980390491 0xf844f28a0b0a35 0x310228bc46b0a2e 0xd7c6374c4183ee))) (q (q (w 0x924031820898df 0x7440e6819318c2 0x32762bc85ec9937 0x2afa64fc3230685) (w 0x1a425dcc5d11772 0x224a28bc68d0a2e 0x1dc12348938766 0x328e034813e9943)) (q (w 0x2c12652c88314e9 0x2c642994ca787fa 0x32ae2e8868c9953 0x1352656c42106d1) (w 0x16ec3fb4caf8272 0xe942cb47f78d32 0x7a42d043a583b2 0x225e24888969963)))) (q (q (q (w 0x32ce022804313c1 0x28c4497869f12c9 0x14dc4c98b569463 0x233c248882a9327) (w 0x32de1d18596996b 0x32e63e284910ec5 0x32ee24484911069 0x32ec421848b1259)) (q (w 0x23f424e8830997b 0x33061ba8566997f 0x14cc1af8363084d 0x330e1af8384884f) (w 0x32f665e8cbf1215 0x331612e83330685 0x14ca031c0630489 0x9fc5aa4cc787fa))) (q (q (w 0x18c1244cc9859e 0x7540e7824880c7 0x1e340da81869997 0x77c2d94ccd8aa2) (w 0x33460468164999f 0x58a667cccf0471 0x19041b44cd3811a 0x15161a9854499ab)) (q (w 0x1ee22a1c5510a85 0x11ac34347b9844e 0x31660678c588d0f 0x15ca2f0c5550bc1) (w 0x32ec65f45738076 0x2c1e34c8b069977 0x2eea402c0111009 0x1a645814bbb8d2e))))) (q (q (q (q (w 0x31a60cd8c689607 0x1f0a611c1851845 0x279c59b47c38d42 0x2f061a48bc0997f) (w 0x7ba5d9cafb1765 0xd9c5ca41ef8302 0x31b60c98c6c972b 0x2ca2374c69d0dd1)) (q (w 0x1a745e94b298d2e 0x2ebe2a68bae97a7 0x1bc24cac3571329 0x5fc0d246f18a96) (w 0x25b64f3896c834b 0x25604a8003012d 0x25e0828005020d 0x16bc2d8806b0781))) (q (q (w 0x41e0cf8804820b 0x15022bdc6a10af5 0x1a7407b45418522 0x20160cd8c0681ef) (w 0x2652603c00b181d 0x1a742bf499586ba 0x15c43128aa28aff 0x335e52e8bc4981f)) (q (w 0xf1203ec61b00f9 0x314a1e2c069099e 0x1409f4c53918a 0x137426a4cd98006) (w 0x337629b856499b7 0x208266fca5d0685 0x102c4014ce18816 0x3396111820899c7)))) (q (q (q (w 0x3392673c5ab00d6 0x29c2672c24500c6 0x6841244ce986ba 0x1e5c29e4ceb80ee) (w 0x33be1ed83c099db 0x33c62a985550bfd 0x922679c0ab0125 0x33a42ca4cf58126)) (q (w 0x33de0338b9e99d3 0x33e64a8857912c9 0x16c42d7806b0409 0x11d623a8588840b) (w 0x162635686f30b41 0x1bce2d88c310bc5 0x33ee4a6857912c1 0x34608c0111821))) (q (q (w 0x974130819f189e 0x34008876299fb 0x243267fc943000e 0x2532680c9090c5e) (w 0xecc52b4d0386ea 0xf6c3fe4d0582ba 0x341e0ab817a8ffb 0xc0203ac3e900e9)) (q (w 0xc740c343e980c2 0x2e2c4874d09863e 0x32417f4b8b925a 0xb6616c89e08193) (w 0x2ba2685c50115d1 0x190c5e14d0d8ba2 0x14043484bc38bba 0x24fc31789469a1f)))))) (q (q (q (q (q (w 0x18bc62549479286 0x34008876313be 0x16c24a3c947000e 0x440c64d1183fe) (w 0x344e2a88007001a 0x2f1268ac1df05f9 0x18bc4ad4d1784ba 0x9841a14d1992be)) (q (w 0xc0403481409a37 0x3b45f54d1d97ee 0x34862bc86629a3f 0x317609d8c5d05fd) (w 0x1bfa691c1ff18a9 0x1bfe1a9834f06b2 0x54406a80d700d9 0x4543594d2582a6))) (q (q (w 0x4e426b4d27822e 0x34ae1df897c9a53 0x1a3a648c1991921 0x12ca696c79118b2) (w 0x12445f544b38a5a 0x316c5f486449a5f 0x105c4bd4be99912 0x34ce2678d1c9a63)) (q (w 0x34d637982270b61 0x136a674cce907c5 0x10a466d4d378752 0x1a5c5bf8bba99b7) (w 0x34e61308bf496ff 0x15a269dc13b173d 0x7fc69c4d3d86ea 0x12440788a969a7f)))) (q (q (q (w 0xa1c1624a9785aa 0x350e19382fe9a83 0x20e400680110f89 0x1e0a3e2c839000e) (w 0x24dc008800d000e 0x4400381889a8b 0x9d40d982449a8f 0x352e08c88549a93)) (q (w 0x26c24d7c161135e 0x8da60ac1e9182a 0x1b923e4c6110f92 0x14dc48a4d4d8f96) (w 0x352e0968d4a9a9f 0x6ac6588ae30585 0xbf2571c2870a6e 0xc8c3464d518646))) (q (q (w 0x355667881869aa7 0x355e0d081df0489 0x356607e80eb1061 0x288e1628a2305e5) (w 0x1ef26adc69f1609 0x24ac42087bd8d3e 0x44003887e9abb 0x1a7c4c64d5f801a)) (q (w 0xd410482469ac3 0x46c4264d638006 0x359e6b181ba9acb 0x35a641580ed1179) (w 0x35ae0d580eb1075 0x357a6b6c00d0029 0x1c3a14d5f9246 0x35be499800d0022))))) (q (q (q (q (w 0x292a625c0111895 0x273c1fb4d718356 0xea42d14d738472 0x307c34a4d758b72) (w 0x35de0d5894e983f 0x260e3e1808d1305 0x2d5a3f2c7e5174d 0x2341fd4d798d32)) (q (w 0x35f607e82c69af7 0xb226bfc119174d 0x7c26c0c0b7050a 0x360e17682ef00b2) (w 0x153c0e082a3031d 0x361e0468a4a9b0b 0x30820d6c4310359 0x1f6c39286630aba))) (q (q (w 0x1a3a6c4c6bf0d2a 0xecc4a44d8b8a1a 0x36361fc83f706ea 0x131a6c7c5bb1961) (w 0x1b543c44bed97da 0x2e5e6ac8b968f13 0x5826c8c1b30491 0xecc47d4d9380fe)) (q (w 0x13bc39f4d95920a 0x103e207874a9b2f 0x1d2a6ccc22918a9 0x16da6cdc4f309de) (w 0x12645b74d9d877e 0x365e2798d9696df 0x6c26cfc7950a75 0xb3c35a4025804a)))) (q (q (q (w 0x34043314da185a6 0x24246808c029b47 0x36962238ace9807 0x369e2f886750a4d) (w 0x19e26d4c12d0871 0x23c5234dab8c6e 0x36b656885a0948f 0x1d2a6d7c16910a5)) (q (w 0x13dc4294db19b42 0x36ce18383211606 0x214a6dac1290d49 0x36b46bc4db78232) (w 0x108c3004db98b76 0x99412f88769b77 0x29962bb8a649b7b 0xef62e983bd0b65))) (q (q (w 0x36fe47d812d1405 0x203a6e0c40b1609 0x9a413389071576 0x1dc30f4abb849a) (w 0x21da30fc16105e2 0x33ac4de4dc385be 0x5a44188d591522 0x2aec30f811910a6)) (q (w 0x1a5435e8725133a 0x214a548cb570d72 0x371608c8abb82e2 0x2d6c6e3c1771ab1) (w 0x2a4447e8dc51b93 0x192c4818607151e 0x2a4434b8a8e9523 0x1cac30f4a918c0e)))))))) (q (q (q (q (q (q (q (w 0x19cc595461f934a 0x5a44188cbd0e66 0x1a5c4f1897511fa 0x214c3038a8f02e2) (w 0x22f454888bd0622 0x1d2c38381f08e57 0x116427983950b92 0x2c1c2f985f105da)) (q (w 0x1ae435e898d160a 0x35e434a84170252 0x23fc46988fd1406 0x371450147078d32) (w 0x241c40786990e0e 0x8bc126826904ce 0x1c1e45e8909050e 0xb2403b81a10485))) (q (q (w 0x77c4188d59137a 0x1af442982ed02d2 0x1a5408c899d0e4a 0xa1c47e869b1406) (w 0x371c0af4a919212 0x371417787310d76 0x242414387071522 0x27246d34707917a)) (q (w 0x35e44d184170d72 0x2d6a548c69911fa 0x203c34c8a911b8a 0x9341348267120e) (w 0x23f434d8b549523 0x2a441a181710596 0xc4442981691ab2 0x24241438707060e)))) (q (q (q (w 0x592383c72b117a 0x2c12395c2f113ba 0x23f420b8a9189ee 0x23f465e8d309b4f) (w 0x369e34c8da69a63 0x1a926e5c4ed11f5 0xe3c4134dcd81f2 0x13c22f80b1003e)) (q (w 0x1494293867b07ae 0x54c0a8816102be 0x1b7c35d89c90fd6 0x13dc17787310e52) (w 0x13e34d83110232 0x2c615482a71441 0xcde19b833910ed 0x203a19cc58f18f1))) (q (q (w 0x2c9c5a543d78102 0x1a1458c86008dbf 0x14645054dcf8c7a 0x2fce01a8bf29ba3) (w 0x2d526e9c1190c3d 0xdf443b4dd585ce 0x13942304337866e 0xf4406c8bc09baf)) (q (w 0x54c0a8806f08c2 0x18ea037c6dd145a 0x135447d415388aa 0x184c089812d0852) (w 0x1ca639487c705de 0x280c54281130f69 0x21da3dacdbf16ea 0x27643ad4bc18bba))))) (q (q (q (q (w 0x1a9402a805705e6 0x57c0b080f301f2 0x4bc5c649d9825a 0x30846ab82ec9b7f) (w 0x37661438a029aaf 0xb5459e871d1a81 0x20c46ac8cbd1212 0x9844858169066e)) (q (w 0x203c134890704ba 0x284a19bc8fd04ce 0x276426380a907a2 0x26743658775007e) (w 0x3943c787850222 0x46427285cd0a4e 0x18841d48a2a8153 0xa1c05483d191f6))) (q (q (w 0x242424084990926 0xadc159897b1a62 0x1a3c316863f0c82 0x1a7443a88ff11a6) (w 0x241c47e84171216 0xc3435640a98232 0x1e144ce872913b2 0x234c27285270f1e)) (q (w 0xf44143887511fe 0x18fc32082d31212 0x46434780a90c5a 0x1a74126833710a6) (w 0x21dc19782991216 0x23f420b825d04c2 0x9a44838267101e 0x35644b988fa8153)))) (q (q (q (w 0x1fe215bc1690a1a 0xadc42983378232 0x1374293878f133a 0x203c47e84170152) (w 0x9a4483869d04ce 0x5dc5cb40a99216 0xcbc347863f1212 0xb540bb8830856f)) (q (w 0x214c08c82b687a3 0x21dc05483d102e2 0xade485825d04c2 0x14542808b1f1b91) (w 0x241c34e80a9056e 0x243445e890b04d2 0xacc34740a98e0e 0x76463c8c9a856f))) (q (q (w 0x241c5658d308b9b 0x203c15b88770b9a 0xd0c0b682cb14ba 0x1c1c486833502d2) (w 0x1b2e47e890b0d3e 0xcbc38ec2b70685 0x1dd66e988bc8e53 0xc1c08c869f0c3d)) (q (w 0x1b2c429890b11fa 0x2f0230fc8bd0152 0x1e450949d98b9a 0x3cc07c84f502c2) (w 0x356c24c84930d76 0x105c6b089a316b6 0x234c1708173101e 0x23f434f887511fe)))))) (q (q (q (q (q (w 0x1f9203cc1191216 0x1e416f8831197a 0x1a4431689d9120e 0x1ca4485869f0d1e) (w 0x23f436588530232 0xb2c45e8707121a 0x187e054861f0686 0x18c6e78abf0411)) (q (w 0xff45ce46cb848a 0x120431685330d16 0x1a742bc86690cc6 0xb1c0d086cb120e) (w 0x25d44e886b91206 0x242437286e70c96 0x23544808b97174e 0x214c6ac88bd0232))) (q (q (w 0x5dc41882d5066a 0x2a4383890d0666 0x3482365c90b0c3e 0x241c31687e58d3a) (w 0x17344ba868f1206 0x242417086e50c96 0x24345cb8729174e 0x242c1e883430e0e)) (q (w 0x214c08c81771062 0x187c05486cb02e2 0x1dd4429461f917a 0x1c1c4868307066a) (w 0x23f4485869f0152 0x35fc60d88fa8d97 0x14943c7899d12e6 0x13744188d59197a)))) (q (q (q (w 0x1ca648588fd0d3e 0x13742ee8ca70c01 0x1dd403c89068eeb 0xb7416f885310ee) (w 0x1b2c1a1872902d2 0x2a4383890d117a 0x242c47e869f0c3e 0x2d145cb806e80f3)) (q (w 0x23fc5d38d590dc6 0x10ea037c83109ba 0x63c0a7870301b2 0xa140d781a700da) (w 0x118416282c71206 0x1b7451689d10c96 0xc3437186e51212 0x2e9c6ac8b970612))) (q (q (w 0x5e40378831101e 0x23ec58f83d102ee 0x27942808853070e 0x187c26e80790a2a) (w 0x21d448088ff11a6 0x1c1c48688bd11aa 0x26743fc406f9216 0x21da03cc5270f1e)) (q (w 0xe342c540a98666 0x280a1c3c5650ad2 0x1a5439282851b02 0x1e5429e8bd48877) (w 0x162e35286b10d5a 0xda230fc64b1205 0x1b2e3008a5507ce 0x29f2383c279101d))))) (q (q (q (q (w 0x6ac539472985a6 0x2766303823d0eeb 0xbac0b280f90b15 0xb3c39442eb84fe) (w 0xbac16482c301f2 0x268c35d81ab0876 0x278c58486950e4a 0xbae53981e103ce)) (q (w 0x23fc469808d13b2 0x281c48588a310ea 0x243447e869b0d2a 0xb0a2c5c5990c0e) (w 0x20c2394c2d30346 0x2344ecc9bd02d2 0x228c2c5831110a6 0x1a6c4d186bb00de))) (q (q (w 0x162e45e890d11fa 0x28ae03f816d101d 0x2b2e48181ab047a 0x1ab429d82191961) (w 0x68c3ef86a50f2e 0x2344d8823d0352 0x4a44298acb0ab2 0x234c17881250232)) (q (w 0x30bc303887511fe 0x2b2e486890503d2 0x2c7e09282851719 0x1a6c4d186bb13b1) (w 0x214c515831110a6 0x228c2c58acb0622 0x1a5435e8a0700de 0x23f434d8b7515c2)))) (q (q (q (w 0xb222c5c8bd121a 0x308a4ecc23d02b2 0xc3c4ec81a90346 0x2c7c5c682ed0252) (w 0x1af43928a07185e 0x13743da4a2b8d2a 0x3e461147b596fe 0x362416482d301e6)) (q (w 0xa1c34a87250356 0x1ad40d18c209597 0x2b2c29c87971b42 0x23fc2cc87b50616) (w 0x79c34a872510ea 0x1ed61438a2b03c2 0x28ac3da81e91209 0x24246808c03050e))) (q (q (w 0x242c4f187cb0b16 0x1a6c45e806f1146 0x36d22c5c90d11fa 0x68c35687b5824a) (w 0x30bc4ec830f0352 0x1c945038b8d05da 0x1fca515c6950d7a 0x1a5c45e858b1b8a)) (q (w 0x2aea565c90d1216 0x24345658abb8622 0xbaa565c58b117a 0x181c43a88ff11a6) (w 0xbae046869703d2 0xb2258fc0f31b99 0x1ab458f8165046a 0xbac18582e50e52))))))) (q (q (q (q (q (q (w 0x268c34a86bb0e4a 0x371443a88ff11a6 0x2b2c0f081e70d2e 0x162c48688a31216) (w 0x1592175c8bd00de 0x68c53d4acb8a7a 0x2e5e0f081e70352 0x1b8c4ed8abb05dd)) (q (w 0xa1c4868dc502c2 0xbac451808d1212 0xbae03788bd0b16 0x2f522c5c1e90ead) (w 0xa1453d86b319da 0x1ab437785389577 0x2f0663c8906973b 0x54e30881530c29))) (q (q (w 0x1ad437787d70a72 0x79c6df4c038d5a 0x18c405d84390d62 0x2dd454286110c2a) (w 0x14345774c1b8e06 0x4bc02d88fb0b46 0xd0c19a8db6825f 0x56416382cb15df)) (q (w 0xbc411b823d049a 0x2f02698c1ab194f 0x159c12685770af2 0x2f0600f80270476) (w 0x241c11d824d18f1 0x15a42bb85790046 0x36843cb853d0aca 0x78455d8bc1058e)))) (q (q (q (w 0x234c4828d3103ce 0x2aee0d5887511fe 0x29f2653c1e9194d 0x79c0f082cf1782) (w 0xbb439482c30592 0x6ac43a88ff11a6 0x2f041438aba9783 0x1c945848ca7120a)) (q (w 0x278c21d89db140e 0x10ee0d58b750d2a 0x2bba054c32f0151 0xb2c0ac823b049a) (w 0x10ec30f4abb8592 0x2aec6104aef8d3e 0x18cc3084abb850e 0x2f063ca818f0a72))) (q (q (w 0x6a45e081250d61 0x1ca40f381e11576 0xa1c56e858b05da 0x281c3928aef1212) (w 0x2dd434a89db150a 0x21d447f88d30876 0xbac03788a3117a 0x2aee47e890b0d3e)) (q (w 0x15e4483827518f1 0x17442034aef8aee 0x2bbc48380a910ee 0x9bc63c4aef8af2) (w 0x15dc2bc8aef120e 0x21400f8a7a95df 0x21d447f88d3058e 0x34c604688a2994f))))) (q (q (q (q (w 0x360604480850d61 0x362610b81e1046d 0x19a43ea84930c71 0x2140e286b10cc6) (w 0x2e6c163801f194e 0xb9411e8237049a 0x21d4469827f050a 0x1a7c30383070cd6)) (q (w 0x36244ba88fd1216 0x2bbc56542e58356 0x8f2565c6070b32 0x7a4577cb8d02b2) (w 0x36843cb8acb120a 0x362417282c30592 0x278c50387251612 0x23fc485869f0d2a))) (q (q (w 0x22f40d588fd10ea 0x1bc4518abb05d6 0x1a545038aee85cb 0x2b2c0f38b1e9597) (w 0xb2439482cf0d5a 0x281c3928d891842 0x234c485869f0d2a 0x2b2e143887511fe)) (q (w 0x24221d0c6a10741 0x22f40d582e51596 0x2aec47e806f1146 0xb945658a7285cb) (w 0x1bc45188fd1576 0x18f43474acb917a 0x484097885295df 0x329e1868dae825f)))) (q (q (q (w 0x1a9439c811d0635 0x20c465386ad0d9a 0x1ac26c4c2d5059e 0x8e410b8bc10252) (w 0x23fc4698159016e 0x281c5ba8a8510ea 0x1a7c1438b8d0d2a 0x47431884389b6b)) (q (w 0xc6c30886150246 0x1c0c3cb87390a72 0x329c5e08da10d9a 0x375466482d51062) (w 0x21d447f85991b6a 0x2e345ba8a850cd6 0x36a208ec69f050e 0xa944c486130926))) (q (q (w 0x1a9410b87650d5a 0x56405b89b10d66 0x21d447f88d31a82 0x1c945038b75150a) (w 0x3624143869f0d2a 0x2e3408e8905025e 0x19ac43a88ff11a6 0x1a7c5ba8ae1060e)) (q (w 0x1ad208ec909050e 0x14e430987970c66 0x2a145e08c1b0176 0x2f04358816516ea) (w 0x79c0f082e9046a 0x2424143811d03d2 0x2b2c0d481a30c3e 0x268c5ba86bb150a)))))) (q (q (q (q (q (w 0x23fc469890b0d3e 0x1bc45188bd10ea 0xb9455d88fd05d6 0x4be2e88600823b) (w 0x1c2c4ed8dc505e1 0x4bc5048b1885cb 0x10ec53946338ba2 0x2a420388768877)) (q (w 0x1744319826f04ea 0x10ea054c8d51202 0x23411e443b850e 0x1b2a172c1e905ca) (w 0x6ac30f463388ce 0x2a448282e50c3f 0x242421d869d120e 0x33c26642e5850e))) (q (q (w 0x1aec5d3443b8c56 0x20c46ac82c70e46 0xb94173877502ee 0x592172c2871216) (w 0xf441724165934a 0xbac03788a3117a 0xb0a172c90b023a 0x288a266c9a70c3e)) (q (w 0x24140f48dc51ab2 0x1a7448380a902ee 0x228c45e83d1099a 0x242c08e82eb00de) (w 0x6ac5e040a985ca 0x78439482c30d62 0x3e407981e903ce 0x2d545c68a850e4a)))) (q (q (q (w 0xb12266cb750d2a 0x1cb44e8861f9b8e 0x1b2e4848dc515ba 0x2acc34685351569) (w 0x77c0f489050ba2 0x1c0e4ed8a8505e6 0xc1c381871f0c3d 0x133434e89070d96)) (q (w 0x21d447f88d31b8a 0xf4445189091216 0x22f448582e50152 0x1be08e82eb00de) (w 0x32b2054cd5916a9 0x7a4176411d8836 0xdbc20183f285cb 0xbae3a8874b0776))) (q (q (w 0x17321ddc2af0d19 0xacc1dd43d184ca 0x106e03189fc8777 0x203a266c24d1731) (w 0x1edc2e745cd8106 0x163421086028b9f 0x187e26e87c28843 0x1b2e5ba8ae10b49)) (q (w 0xda2381c7a7070d 0xecc56f47398b22 0x1ede2188a948ea3 0x247238dc71b0515) (w 0xf8a4fec96509c6 0x1f0c4ae4a2383ea 0x1aac36d8130956b 0x58c4d4823c8263))))) (q (q (q (q (w 0x2b61fe80ac8d57 0x1b6e1a2834908f5 0x1c6a4d4c2490039 0x1dda38dc183017a) (w 0x44255dc0fd16ba 0xdd45414acb8902 0x2b7e03b8bda9507 0x2e6620584091035)) (q (w 0x351a60dc6991251 0x442653c19f001a 0x1fc40f4cad81c2 0x25742e889569993) (w 0x206c2e888189a8f 0x261c25e84769b13 0x12f64d18b2b16b6 0xa5c005820717ed))) (q (q (w 0x312e49f8c4a9b53 0x1b9a6dac0831039 0x16ac13b486b90d6 0x138c408427780d6) (w 0x1840a04db79042 0x218408d89189b7f 0x1b7e36f8bfa9b8b 0x372627a84f10e95)) (q (w 0x6b26e6c12d16b5 0x7ca531cadd14c6 0x49c4134af195e2 0x374e0ef823c9b9f) (w 0x19dc33d83d51749 0x28b41e584c6974b 0x37562708b75160a 0x376e00180050281)))) (q (q (q (w 0x35b600380111ad9 0x41a6eec4f710c5 0x2a844ab4ddf855a 0x4dc099887e9543) (w 0x4de53c82c88267 0x29e62638b470989 0xbfa5a3c1ab1981 0x443a44cc1851e)) (q (w 0x1d1a3a4c00d000e 0x378600680070022 0x223449c88eb13c1 0x17fc11483e293c3) (w 0x256427189169bc7 0x379e06782fe9bcb 0xb22519ca3317b5 0x1d026f4c2fd04fa))) (q (q (w 0xee4264474183d2 0x8746534deb8256 0x33726f7c1d51bdb 0xccc5e14df18356) (w 0x37ce08c81609787 0x37d6199832f1a25 0x37de0cc832f1911 0x2594432811914b5)) (q (w 0x2ddc6714a5b919e 0x257a671c98d19c2 0x9ea6fcc6a10d36 0x2a726fdc1950332) (w 0xcdc42b4a9d83d2 0x369c4074dfd82d2 0x202408c88029bff 0x642700cc3d04ae)))))))))) (q (q (q (w 0x3542701c34f077e 0x381e4658e0584fa 0x12f2704c26f0685 0x21ea25ec48b01da) (w 0x382e008800d000e 0x3782706c5d117c1 0xdd44a54de19276 0x382e4898e0a9c1f)) (q (w 0x2002708c1570d21 0x149c205881f093a 0x329c6a84e138a4a 0x35b640a8d6c9c2b) (w 0x385e422849d12c9 0x338270cc4f710c9 0x3386294852509c6 0x218270dc07f02c5))) (q (q (w 0x24ea70ec95f09ee 0x138c70b4e1f8812 0x1f0c49d4e219c26 0x386670c89649c47) (w 0x386a670ce2119c1 0x364c4074e1b81da 0x149c20489709c43 0x1bb24b8c51f0a4a)) (q (w 0x28e2712c161164e 0x1fc5b44a3986ea 0x2f0e0cc8bc29c4f 0x2a8c714c5d10409) (w 0x18a42854e2b9786 0x1d32314c4d709b6 0x143465782ff172a 0xb958272)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,1425454),(18,10847144907794660253719),(21,127242025229758921382625287),(38,1139544858761240749),(39,309515236545801054768156917789),(47,126033247002113479417102347),(49,96768768655499),(54,16616688715103144019930474951534026758),(55,14362820694),(58,1067447680156934282),(60,4722803382616403951633),(62,16443408563),(74,11678122127),(75,14362542231),(84,963853891731390514),(86,6493907013966452818001),(88,132503299317935),(97,127242468005662085500534803),(100,846779546229465235),(123,114852565094406983399596124),(129,183632065593358),(130,1062978719844090060),(131,1026919683100868776),(132,117658147283078),(142,8892357580805304238225),(143,13651113095330943262770),(151,1139543212648169648),(152,1825580289944514897476308764278790),(153,8264983604474263158880),(155,1844886099645736075278),(161,119859250954395),(162,107214867234971),(169,921139219441970303187357696050),(173,544963044447559694),(178,70370489188366),(179,70376328274008),(190,80273610948643),(195,8412526042313250930856),(196,873792345753075846),(197,873796743799586950),(198,124804368777350),(199,14905419600110310195234),(200,873791246241448070),(207,107214464712872),(210,2089335797133173826439968242941962),(214,13651113095329869389883),(216,10847144907794660253702),(220,95668787273862),(221,126455112851590),(247,163425616307353245215308726278),(248,10994736874783114616842),(249,10994736881380184383498),(258,8707921672960638042284),(259,1053937981860438154),(260,1053944578930204810),(261,1053944579064422538),(312,8154447280511064170674),(315,15906463915),(325,11289920815357093109778),(329,103916332540050),(330,133053390684339),(331,133052988022930),(347,1139531664621772981),(364,164713282643592123120496281013406914592793),(370,11585037196439035723823),(373,555396320233986056471815510634630354583562),(411,157234122432529),(412,9335137998015349260457),(426,14794739153262386675778),(446,1139544311153000629),(449,117661167575174),(450,126457260597382),(451,891425031574052344718489354278),(462,132506990485703),(464,1657386792259428400),(466,131957033476281),(474,576511335945879578),(477,139104060121269),(478,1085496717511073962),(480,119860459298954),(481,128656552321162),(482,1053963822531436699),(483,128657491845258),(488,9335137971074227364009),(491,117657408552975),(497,9298244509318241452204),(500,846779545692528779),(501,183624683593798),(515,1139544312226742453),(519,1010193227901060127682560852034),(525,8633913992795529773222),(528,1085494517279621265),(531,8855450586257519452304),(533,2515266406971510306941989988876316),(540,12470404365078758055954),(541,9003105606939358675099),(542,12470512453668838203410),(548,995413179554291858),(549,1089988771796639890),(550,1089990970819895442),(560,12765561280206010277917),(570,2434149150677748454006948261855266),(595,8412692696941886718105),(598,3481903),(601,121510599245976),(603,1094478076094660755),(606,576514084724989977),(613,74055672631994578025996458),(614,132506721067057),(628,2974031),(639,2150183023526277184971203076702218),(643,68916852301775236653883546),(645,9298240006267967611082),(648,916177787583101432530488442964),(651,76473265980763713637466300),(652,132506990485680),(661,4464634536726975086617),(668,194620672491619),(669,194621209362531),(670,194621209395299),(671,1012735900393173226457181380626),(672,9003105586046356021395),(673,1859799),(674,16242262243),(685,76473524199153047258488986),(697,13356040359),(701,13577312604388663763017),(703,4103505916690493054526937070523963172245274690),(707,13282160193960348811304),(708,492747810991224017340240771176099479879714),(709,4722848401019082522671),(713,131957033582760),(714,128108541313192),(715,131957033337000),(723,238047623168022),(730,1058448728716075162),(736,1103515515208163498),(738,133053592002706),(741,1089973925570625682),(742,963849490866233359),(743,2515296122368525333366585419956258),(747,626470808561485763231843156162),(751,1080994218401956012),(752,1135037413930541228),(753,1135039063399170220),(782,74055672631994579234283722),(783,193528878473313),(784,8929215044004330766538),(788,623995230898868868974619549850),(793,72846193342493847952310448),(796,13724936101522781667380),(797,13724936103172250435636),(801,1103514965451964596),(802,134706416484532),(803,1135041812513849524),(804,138554908508340),(812,1053958323832209555),(815,911162559004888571988586995760),(835,134706416558269),(841,596757225045801650684908077250),(842,3539072),(849,14757976291497346990176),(850,14351864145614343323654),(851,1053943479552794762),(852,14499438098204019736582),(853,211692274780913678),(854,14315123789751604543522),(855,2312442300355490579888528234397714),(856,14942159955973048975366),(857,15089733908562725388294),(858,15089887040847405711394),(859,1508763056686546982),(860,3481969),(861,3514655),(862,3547451),(863,3383424),(864,2271889873848535090615370251567138),(866,14647165183078376472610),(867,3481873),(868,3514641),(869,576519582752784426),(870,14794739135668052885538),(874,3449113),(875,3514649),(876,3547417),(877,188022327369750),(878,3416349),(879,481935743770664974),(880,3383583),(884,544999334170386520),(885,129758143275051),(886,1558304301117038618),(887,3187043),(888,2535600816102142132265419658395682),(889,9298240006267967209642),(890,3285347),(891,102816686686381),(893,3285287),(895,1135039063264878779),(897,1010267275345448851108805279782),(899,1085485169819435024),(900,1661854653933207566),(903,576486593645559822),(905,316946806048744545341571121166),(907,3186995),(909,282270278373146871828672757766),(910,1139531664621740208),(912,1844890605994411081750),(914,3547447),(916,1396182408294162473),(917,2213875024314650247182),(921,1693419988130209817),(924,72846377841457033391915177),(925,3350845),(926,80273610948709),(927,14942313105852063088706),(928,11585037213481465954351),(929,1035908187906162790),(930,1089951383434608754),(931,1080944184179867760),(932,8412526040113757782044),(933,15052993570294320398402),(934,1089988771796639923),(935,73753441181594520896553131),(936,13355929156955450859567),(937,1058469622188753101),(938,43985431379982),(939,576493741612089386),(940,102816283861146),(941,1558296054712582203),(943,3187027),(945,80273610948728),(947,2515308503280075497729613917339700),(949,12322906983029065572432),(951,13208413754460270772294),(954,62677934530599),(955,19193847834),(957,3514715),(959,1085496717980950733),(961,1053922586415644778),(964,2892057),(965,130307229155533),(966,15705358563),(968,16443400371),(969,16443482301),(972,40686628061198),(973,2941056),(977,129205167038618),(980,2973999),(982,3948044635120968810538),(985,1058448728514674830),(986,14351864159359312551942),(987,111830250545370408986271794),(988,130307833077937),(990,66526963793945),(991,576514084792107088),(992,1139513522478481561),(993,193521630584924),(994,810742502202212376),(995,3383667),(996,287236849347309189185243791398),(997,3449203),(999,35063091961364546388115530),(1004,68725987041368),(1006,38690090862204860565749816),(1007,15089733922307694616582),(1008,4722803382616404344846),(1010,13872496542763753201720),(1011,122408203798455938494070850),(1012,4722776358269995270214),(1014,76473450457222095885148360),(1015,2842959),(1016,4722803382616404344849),(1017,576493741612023834),(1018,2028456387322249135360833805762570),(1019,563012083009781840),(1020,19193348113),(1021,576509136654090262),(1022,623994626214575619725384573128),(1023,14942272563556993163270),(1026,1085497268004839597),(1027,102816485294234),(1043,2028448957264014187361744988487686),(1060,576519582350270546),(1061,1139540463198052540),(1076,13651153631026661310546),(1077,10589007621191241433136),(1079,837749804301860922),(1081,1085489020191482032),(1083,963869287847886934),(1085,981864992377716826),(1087,1008886590141939808),(1089,1053937981860438171),(1091,65893393987040003142942866),(1093,8590139406),(1095,4722929494952654798896),(1097,576519582283071502),(1099,4722911482202070597657),(1101,1135006073687965820),(1102,8590139409),(1104,986391685037899933),(1106,1049465718582927530),(1108,1139540462862295197),(1109,792729752825897095),(1110,1139543762806735053),(1111,1085463728873414798),(1114,1058449279075868826),(1115,1085463729074946190),(1136,12507189738243388162054),(1187,9298248983227028275317),(1203,8264925050529462878257),(1204,8634067138824306376842),(1205,1026942225639678146),(1206,73148646153823890047664332),(1207,1035951067181686880),(1208,12987588775373567696988),(1209,157236270161942),(1210,3449209),(1211,1008908577555570715),(1212,316947410253454002462005059606),(1213,38690090862204860297248824),(1214,986403780672577675),(1215,1035947773545725979),(1216,2892063),(1217,508960090381213718),(1218,3088695),(1219,3514711),(1220,576527280542253112),(1221,2891904),(1222,70375254458448),(1223,8855473062466563088465),(1224,3481959),(1225,4722884455657577693222),(1226,76473487400253688167137481),(1227,15200693644017212915768),(1228,96216797241383),(1229,1139544860908757171),(1230,3547423),(1231,1360143715536330794),(1232,103366643630123),(1233,3506304),(1234,2351232),(1235,2547840),(1236,96768164479022),(1237,15839617219),(1238,12987084350772745011217),(1239,1288149350664855566),(1240,11142315338119512449038),(1241,8965991420966902775942),(1242,14020088512500382261301),(1243,8892375605098747134086),(1244,1085496714558021771),(1245,20334198798),(1246,19193339918),(1247,139104596893867),(1248,1139543212648366288),(1249,1139543212648317130),(1250,19193315345),(1251,963850593868234838),(1252,3514721),(1253,3481935),(1254,3514703),(1255,2744623),(1256,3449143),(1257,1896081966126800918),(1258,1292603468309823568),(1259,38689205310399632647012378),(1260,93702893078760104319565851),(1261,3416379),(1262,2580767),(1263,1134987379708313724),(1264,594245071879327059109264850984),(1265,3440768),(1266,9335079445721964413122),(1267,14765744323),(1268,3383607),(1269,38690090862208706440118294),(1270,188570002669590),(1271,157783676993558),(1272,16980418780),(1273,3449175),(1274,2810143),(1275,48384350666778),(1276,3383639),(1277,120960977551507),(1278,1135026960918650973),(1279,2547999),(1280,157783274340374),(1281,576493741612089370),(1282,576517380373864462),(1283,3547439),(1284,1139544312227045589),(1285,9335079443522806939842),(1286,3416445),(1287,7896057741189812011054),(1288,842274846687830140),(1289,14315123807345938333762),(1290,2170465435547780508135207559380998),(1291,16980418748),(1292,139100771729562),(1293,67706745750898610778406958),(1294,1058448728581857446),(1295,1062978718233223343),(1296,132503769120943),(1297,623994626214584604382704558251),(1298,2213875028713502097430),(1299,1094504467595583658),(1300,3383631),(1301,2596457944502815885657300934148130),(1302,3416411),(1303,2842967),(1304,16913268865),(1305,22482182158),(1306,157785287868430),(1307,16107962497),(1308,463919145969459214),(1309,1540279456911474713),(1310,13208413754460270542886),(1311,1085463728604979342),(1312,8634085096041432768608),(1313,1008926173768187931),(1314,126458870636646),(1315,842269899086766219),(1316,20334166030),(1317,216198623187353614),(1318,8892393619499202773160),(1319,1035930179346415643),(1320,8590147598),(1321,8590114830),(1322,132505715417264),(1323,157785287901198),(1324,1135030266030686301),(1325,94909974836516840480268335),(1326,12416557208),(1327,8264988106421938421811),(1328,972895727079022663),(1329,35063091929836598136889370),(1330,132502963200105),(1331,76171219020309195453202601),(1332,118761685803158),(1333,1035947767102824487),(1334,103366642786347),(1335,15200693644016407478328),(1336,1135037413930401964),(1337,7651246166),(1338,102816753819802),(1339,2066260542078180442126),(1340,7017998479299053705291418459914246),(1341,2028404386283890317982686632820742),(1342,2028404384168011861222355525255174),(1343,2150183021712667094620374800023562),(1344,113643749955256794804297784),(1345,1612345298024849455),(1346,3416435),(1347,1135024761694109782),(1348,14020376746725965987948),(1349,15503130710),(1350,8053899350),(1351,8053997654),(1352,576529478290374685),(1353,132506722107567),(1354,13651153631026661179442),(1355,4722911475605000470553),(1356,8633913992245169733770),(1357,139100771664026),(1358,32340979549720044529565710),(1359,9298244482926741102748),(1360,1053944579064004651),(1361,16242229475),(1362,114852675792886373586575389),(1363,129207784136843),(1364,14020592919508079771708),(1365,1008924522420543584),(1366,8892393616199057277072),(1367,129207784038539),(1368,13023977843318680387640),(1369,1139543212648317098),(1370,1585399018283606108),(1371,1058448728581857422),(1372,139102985822269),(1373,47832514314266),(1374,2213875032012842385434),(1375,1139544862318485724),(1376,1666395090623021115),(1377,76472970792326687528386754),(1378,596758131887771846590951170242),(1379,134706416525492),(1380,139104060407965),(1381,6789090952341407989849),(1382,139100838338653),(1383,990912328639144083),(1384,3481963),(1385,1418692713071067178),(1386,139104060407989),(1387,842269349196808334),(1388,96218677321870),(1389,1089974476467503274),(1390,1414193508939948058),(1391,19194306647),(1392,3416427),(1393,34760602292582298973306927),(1394,139104060145781),(1395,1103514963975757970),(1396,139104060407995),(1397,788222854663643278),(1398,65977879126102),(1399,1139544311153205436),(1400,2150098843603310626698781677142022),(1401,1085497268072218825),(1402,1044962122311188519),(1403,132505110683753),(1404,1134992874514653275),(1405,14698438810),(1406,576524531696156754),(1407,139104597278907),(1408,13577871088677286715472),(1409,14020088508102268911676),(1410,70375254491216),(1411,13577366650333239574576),(1412,3449191),(1413,8412728729038447247554),(1414,8892393619499203035336),(1415,8412728726839155589314),(1416,113643749955257344492765209),(1417,1058442130840731787),(1418,1914089222441615402),(1419,11811659833),(1420,8892357587952331268290),(1421,102815948423322),(1422,76473450479740094625972418),(1423,1751936541212729354),(1424,1139544861244612796),(1425,120410617782426),(1426,157236001456153),(1427,2842911),(1428,563016481593032760),(1429,70375254491224),(1430,120960977158227),(1431,120960976576539),(1432,2028466291749516060052333485178886),(1433,1292566082363932698),(1434,3210003717241516040217),(1435,8634067138824709439682),(1436,20871036942),(1437,30789681201166),(1438,1585329197751664657),(1439,8670992143371883397274),(1440,132506990739625),(1441,13356005721448725102666),(1442,414381198463688726),(1443,1612345848116207663),(1444,132502963167313),(1445,1558304301117038621),(1446,134702725243050),(1447,1292603468309790800),(1448,157234122432534),(1449,8590319642),(1450,70372502683670),(1451,3473536),(1452,2744448),(1453,8590147606),(1454,157783677091862),(1455,30789681233942),(1456,132506722107537),(1457,8590114833),(1458,66196437098682903925309578),(1459,23018520590),(1460,4243161012903637884942),(1461,4722803380417380696086),(1462,1657386792527921249),(1463,1585337445699559497),(1464,76171182131347188388020378),(1465,188022327492678),(1466,3408000),(1467,576529478290440221),(1468,626470506330048875623198916802),(1469,164713282745031409446765345747051963564038),(1470,576529479028670524),(1471,563016481593065532),(1472,576529479565672540),(1473,576527278595784729),(1474,70374650470470),(1475,15200693646216236204092),(1476,8590147609),(1477,554663028300202893545627140121),(1478,576493191252230170),(1479,1292583676697788442),(1480,567652471836961082712777695863899983405138),(1481,188567989174286),(1482,76473487301162949479456925),(1483,247607957310045206481339736098),(1484,131951059804241),(1485,12617908281),(1486,262474119626695491017844785186),(1487,7158129430352400441490),(1488,544983389170769934),(1489,70374851321870),(1490,4237315833064222388369022851401518292576829506),(1491,19193348121),(1492,1630361895557619754),(1493,8590147601),(1494,73753109108664451861070002),(1495,2535581007851665260734022372622370),(1496,120960976511003),(1497,8412701700842472407194),(1498,1085496718383251629),(1499,1558314196654506013),(1500,1139543212648267957),(1501,14020088512500852293692),(1502,103366642786331),(1503,1062978719844114637),(1504,549957784193497929607120731413282958934050),(1505,139104463233197),(1506,102816686669997),(1507,8670987639222433071242),(1508,1139544861915447469),(1509,1540284404713799705),(1510,1094478076094881962),(1511,8265136760399987286172),(1512,1139543762471190745),(1513,113652604392412726822567977),(1514,1612355193965133865),(1515,113643749955257345633574951),(1516,11437508310083813441558),(1517,19193847822),(1518,238056682962982),(1519,157236270391355),(1520,132506990731433),(1521,1094477525197996179),(1522,190767012429838),(1523,15200693644017212915800),(1524,76473487395749536770457772),(1525,12618090910408166268950),(1526,27808651491857247890653210),(1527,8670987648018593210506),(1528,139102986313901),(1529,128108541042831),(1530,1040428282691272873),(1531,103366643761299),(1532,11142342353119804006414),(1533,157236269916174),(1534,30789681225742),(1535,16443400372),(1536,76472970792326687394119834),(1537,4125806661722910743014263376384913609589063714),(1538,134706416214162),(1539,1089973925906169995),(1540,1950085030084952078),(1541,1008921229120831632),(1542,873796744135131270),(1543,15235178663),(1544,4624869764775942602002249773301894),(1545,1135039063399309484),(1546,32644945066125572801159182),(1547,32644945066119525420056590),(1548,7895855044022946676817),(1549,1080987064529297504),(1550,1878064824006098994),(1551,576487143736950822),(1552,1396179110363332646),(1553,29922832695026112912244742),(1554,132503702012077),(1555,127244165443939071876202552),(1556,8929305058264664907793),(1557,1089992620221554834),(1558,1035951066040360999),(1559,1414199006430928938),(1560,129207784546474),(1561,1504258906229702670),(1562,13577380161131920097297),(1563,8590319638),(1564,1008885488952279121),(1565,188022394642514),(1566,1080966175620202523),(1567,12987084357369814777885),(1568,1085496717980590253),(1569,47832514314254),(1570,13577366650333306880080),(1571,1504264404458881038),(1572,1089968428347703312),(1573,1089970077414260850),(1574,139100771164253),(1575,1026919682966675591),(1576,68915929865480813361356946),(1577,837768498281513018),(1578,7158183480145401471146),(1579,7158183480145401471149),(1580,133055739748507),(1581,1139543762470928564),(1582,986399381686542483),(1583,102816753819818),(1584,101716571013289),(1585,9335142475223274987690),(1586,1053962723422060682),(1587,8634062613231090950282),(1588,1139543212312354989),(1589,1139539913509036205),(1590,1085496718249033901),(1591,123159598211216),(1592,702645111263797276),(1593,981868288160776281),(1594,72846340947976033335263408),(1595,227054520451086),(1596,1139543212648366256),(1597,126456253702278),(1598,118209983070266),(1599,1504261105521393734),(1600,8634062633022300250250),(1601,1585337444088872977),(1602,8929070911222122234002),(1603,1135026963334570077),(1604,9335151511563211866284),(1605,626471413208682846405227020459),(1606,1058470170803527855),(1607,73753441168072177142481074),(1608,9335133493863080468661),(1609,623994626140594960057253593254),(1610,792729753027223687),(1611,788223404620783751),(1612,96768768532615),(1613,1053944579802652841),(1614,111225898316026438285582384),(1615,139100771778736),(1616,96768768688143),(1617,914332989407846546),(1618,70729060363004822636822699),(1619,1026919682631098536),(1620,72846193360509896266252482),(1621,1139544862318485692),(1622,4381525416582647045594305558364296),(1623,990912328639144093),(1624,13355929156955920621615),(1625,16617053857904990317674203731435069449),(1626,837753099548024890),(1627,131957033410728),(1628,5608467799828595417175),(1629,1008923974476701785),(1630,123159664853081),(1631,1053963273782313164),(1632,1094478076094881946),(1633,126458133012614),(1634,139100570378413),(1635,123709823844433),(1636,79172890648591),(1637,128104850071694),(1638,70730536080009972552138919),(1639,91282607302564259926761486),(1640,157233317101590),(1641,19193520150),(1642,76473598022154291630325941),(1643,102816149774488),(1644,102265051635847),(1645,120406858768467),(1646,13208386729564038815782),(1647,103365905588376),(1648,106394769969726833776402523),(1649,9297861653864911741016),(1650,8744810635517526139046),(1651,130305752514731),(1652,623994626325274099663716581544),(1653,96768767614991),(1654,224308023345251),(1655,119860794843274),(1656,16175112368),(1657,114908562800774),(1658,6494042135149681918086),(1659,7158129430351393734795),(1660,1135033558256984169),(1661,1089997561312190569),(1662,1026919682966675598),(1663,98967590600824),(1664,9298249001915302977622),(1665,1089997561311977543),(1666,3948013103322144882702),(1667,1008927822968979600),(1668,8412566580757278351528),(1669,1139540463198101691),(1670,1139543212648267963),(1671,1139540463198101692),(1672,1062978719843836079),(1673,124806650757288),(1674,103366643826731),(1675,102816686661805),(1676,9298249016208954138736),(1677,103366442475689),(1678,8043694750228364476572),(1679,12618090910408166268953),(1680,113643749955257346237980728),(1681,8670843516337842946223),(1682,3166841946425577600608726120151796729356886022),(1683,15089733908563463725062),(1684,990912328102273181),(1685,1058466323049701515),(1686,9335142488417951441051),(1687,103367622207080622914215958),(1688,117659421818895),(1689,66800641758581733673107611),(1690,9298240006267967250602),(1691,120410617364555),(1692,127005338452137),(1693,66195846802871445708161179),(1694,1612345298024849446),(1695,1058472918575866025),(1696,1396179110363332630),(1697,1139513522210095258),(1698,1053941280395296874),(1699,1139541005906608234),(1700,1085463728873611399),(1701,119857236893723),(1702,3039519),(1703,8486484121854260568154),(1704,139100771729578),(1705,139104597409979),(1706,8892141388229699272872),(1707,6369444191570174390306302847287346),(1708,14362542103),(1709,66526963794000),(1710,8929233021562958790748),(1711,1008905284121591904),(1712,66526963761232),(1713,70729023428980979902242951),(1714,837755298705260571),(1715,579425458483167335003517681831),(1716,963872585039691799),(1717,1035911480333361175),(1718,810742502202146832),(1719,1035926881885814886),(1720,463897153052524558),(1721,2951812344557387202574),(1722,1630433370859986986),(1723,126451890642983),(1724,28455182449),(1725,183623408468015),(1726,170430141235238),(1727,157234122432537),(1728,14942159963120948363279),(1729,777516413555760094553181634604),(1730,14905496164052754554914),(1731,26391433494550),(1732,9335119933581074186256),(1733,1139544860841705629),(1734,100953940049925980071526414),(1735,109412398870107956040917039),(1736,792729753027199111),(1737,157233317101585),(1738,1053962173934125131),(1739,122408351372412926619615298),(1740,71636012991137276994363562),(1741,123315045737123898500644930),(1742,1058470171944239243),(1743,222109000056931),(1744,15089981642828732006434),(1745,7626810005900735780738608136896568),(1746,1094495670428459155),(1747,67707741667894863071518737),(1748,599233708111389552671066538156),(1749,114852675792889122365341749),(1750,1914089222441812010),(1751,117658012532764),(1752,2454419175439955638654474631086114),(1753,7707845544853093525944491200749654),(1754,1089950282311655439),(1755,9298140877039728304144),(1756,563012083009732650),(1757,1085497267669303441),(1758,8892294512816187367510),(1759,981870491076804751),(1760,70375254491153),(1761,7896039728446342111318),(1762,1080983767806246939),(1763,15101247511),(1764,123314123386407213708361757),(1765,8043744255183340355613),(1766,70374851567638),(1767,16617195854582279560451134473835200518),(1768,626470506366924345523415040176),(1769,1360181098864492558),(1770,576514084724908058),(1771,12765583798204147130397),(1772,576523978249035802),(1773,119857237680263),(1774,8928926761944420720733),(1775,1103507265045233832),(1776,1080962878159519856),(1777,9298244509318241558704),(1778,9298212975316300472413),(1779,950362888019001491),(1780,11437828105245613670422),(1781,1558304301049856011),(1782,1026919682966642856),(1783,1049464069583937707),(1784,13208386729564038815791),(1785,157234122432526),(1786,139103456174248),(1787,1139544862251368629),(1788,138554572284001),(1789,1080963428250927248),(1790,10552546500597476974609),(1791,67707741753469854873731101),(1792,72542412068313880431288347),(1793,8670956114573656211590),(1794,139100771663923),(1795,9335133458673607065651),(1796,132503769120941),(1797,981883686357368922),(1798,1139543212648358057),(1799,1080990361923018823),(1800,1139540460714565787),(1801,12987192454208312582236),(1802,76472970648195005167272104),(1803,1134990677303369817),(1804,1134992876058189917),(1805,1288077325338091537),(1806,9298239962829606887517),(1807,131956764057681),(1808,10552501459652729757722),(1809,1585399025598472284),(1810,481935743770640398),(1811,34759975017706603029930001),(1812,76473450479738993033724076),(1813,76473487400253688972263598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576592,get4 s2576592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33846db8c731905 0x4b448f4c839c26 0x1fc5294ce191a2 0x296e52d89569b6f) (w 0x207270ec4091c39 0x102c63b4e2d8816 0x80c2db4c778f0a 0x38261998e088407)) (q (w 0x3222537c6bf14dd 0xccc5e4404d809a 0x38be2bc8a6e9793 0xccc2ec86431791) (w 0x38ce2c783e29c63 0x9ea71ac19304ea 0x46c45f4e37844e 0x47a71dc84d1c73))) (q (q (w 0x47e4ad89531a32 0x21565a8897310a9 0x1f0a71ec5bb1701 0x26ec11c4e199c32) (w 0x1d2642d87489c7f 0x38fa720c31d0685 0x20c5fc4e43811a 0x200c20b886097f3)) (q (w 0xf161ee83c49c8b 0x361203ac22b00e9 0xabc648422b82fe 0x36160cc8e309923) (w 0x322562c3651589 0x1a6c55240c98196 0x2a9634e8c9c8197 0x11d2526ccf11499)))) (q (q (q (w 0x60c5cb44758a96 0x173e2a685ce972f 0x25ea283cafb0a0d 0x60c53d497b8d3e) (w 0xcae1958b9494f7 0x2b125cacd330601 0x1a7c5b74ac586b2 0x223e34c888e96df)) (q (w 0x37f2319ccf10c65 0x102c1fb4c9d82ee 0x257408f894a9a67 0x118c1b18968823f) (w 0x329a225cc650896 0x41c70a49698446 0x385629b87429bfb 0x282c34788ad19a9))) (q (q (w 0x16ec4934cd5833a 0x28b45428b909c63 0x391e0b488569723 0x28605084cd0145) (w 0x2002051c1390eb1 0x1912266c81f0922 0x14045908ac7084e 0x39260768b50884f)) (q (w 0x342a663c4dd198d 0x32d445e4e4b8b72 0x218c03f8bfa996b 0x33fa726c81d1236) (w 0x312a727c31f063a 0x2282728c31f063a 0x103461948a18642 0x395636d88d29ca7))))) (q (q (q (q (w 0x7272bc2290de5 0x46c5c94e5984c2 0x22f424488c09727 0x7fc37f8c54917b) (w 0x3b408c8b5a8dff 0x386670c895c9cb7 0x293272eca210039 0x392442e4ce999d2)) (q (w 0x392648188c71076 0x214a20ac4150e7d 0x95c40b4dff9bfe 0x20440e4e5f9296) (w 0x341608d8d049cc3 0x18d631a84f90ced 0x63c208c4110829 0x398e6388856882b))) (q (q (w 0x30f4732c7f91035 0xf940394e6782f2 0xc4408c82ee80e7 0x39a603b8cca87cb) (w 0x1a42735c11316b5 0x12244944e6d93ca 0x34ba737c95d120e 0x22f44674b939726)) (q (w 0x39c60d08a98917b 0x4ba733c1711ccd 0x7d46534cf399e6 0x22244738bae9ce7) (w 0x8061008d9c975f 0x11e26cec50d09a9 0xda2681cbeb1a06 0xf741e047ed8fda)))) (q (q (q (w 0x2acc10f8e289ceb 0x1ff61b287fc9cef 0x33c46e8c6891ba1 0x266e156899a9cf3) (w 0xe6e1cd839f0221 0x6921cfc5371751 0x74473941a58506 0x18a0e8c2490496)) (q (w 0x2b1c5904e738342 0x14045e881990452 0x154c2aa85fc958f 0x39f62228ace9cf7) (w 0x11f6587847d0ea5 0x329a3a9c1771071 0x26146a04e7f84de 0x347668e85b6930b))) (q (q (w 0x2eba740c069078d 0x110465f4baf8b76 0x74c0244e8386c6 0x32ca024c603074e) (w 0x35e086810f01ae 0x16ba596cb2d1529 0x412659c5510aaa 0x1a5c4af4e858ba2)) (q (w 0x33943004e878d3a 0x1a5c34c895c9d13 0x294c04088109d17 0x4b42624e8d9b9a) (w 0x3a464b98b271d1f 0x149a749c0811379 0x31de205808318ee 0x1e2387c1ab0e1d)))))) (q (q (q (q (q (w 0xf8443940798816 0xf841f38b0c90e7 0xb4c0d382c687c3 0x260e075898287cf) (w 0x24a2743ce8712c9 0x28b43764e319c62 0x3a5e20489189d2b 0x57a5a1c3b31685)) (q (w 0x9ac2104e9993de 0x3a762e885189d37 0xbca5e7c35d179d 0x1a744a94e9f93ba) (w 0x1a7448c4ea192ae 0x1a7c67f4ea3923a 0x9d41378ea59abe 0x2a8434f89269d4f))) (q (q (w 0x3aa6171801d03d2 0x3aae48e869f121d 0x2f92756c26f0c09 0x252a5f2ce8f025a) (w 0x207a747c94f0d3a 0x3ab2206c69d081a 0x3a2c7434ead8bba 0x3abe08d8ba69d0f)) (q (w 0x3092758c84310ca 0x2343874eb38596 0x3ade0d588169d6b 0x3ae614781f5020d) (w 0x38ca3f8c40b0fe1 0x3ae417f4e338326 0x6dc4554eb98602 0x3aee1328d909157)))) (q (q (q (w 0x24ba2cbcccb0b2d 0x5a41704ebd9c62 0x3b060fe81889d7f 0x252a761c1ab1295) (w 0x306c4974eb59d6a 0x1c2461a4c1b9bf2 0x30d64f78cd28e13 0x262c4b84df981d6)) (q (w 0x20f40d58df892e3 0x77c54d498b9292 0x32240268cd69d8b 0x221c6a84ec78646) (w 0x315c3e048878646 0x3b261918a2104d2 0x41a73fc2751cfd 0x354462a828f04c2))) (q (q (w 0x3b2e1918a1703fe 0x218a3f8c3b30fe1 0x91c00e4ecd82e2 0x3b464ce8bda9d9f) (w 0x4da4f6c9ed08ed 0x27d423d41378356 0x3b561ba847a9da7 0x3b5e01b802d074d)) (q (w 0x22fc46486df1099 0x3b6652b81628dbf 0x3b6e12380350375 0x2cd64638b3510b9) (w 0x3b7620c85f50209 0x91a59acb351075 0x24125f9c24517e6 0x23ea6c6c3b31b1a))))) (q (q (q (q (w 0x295c6c689151866 0x359252bc6e71396 0x262a6b2c15f12e6 0x240a4c5ced90766) (w 0x292411c4d719ae2 0x77c6c6c08d1493 0x66418f8ada9db3 0x19bc3368d249dbf)) (q (w 0x3b860fa822c8cdb 0xfe24c1c4f71305 0x105c0534ee3811a 0x3b9e03f8a489dcb) (w 0x3ba66698409169d 0x209a775c1c1046d 0x57a22ec45d0166 0x2ce073810d0166))) (q (q (w 0x39e34f84890f7d 0x1efe16f82dd1895 0xb1a776c11302b9 0x1bac11c4eef972e) (w 0x2e5c11d4ef187ee 0x33de0058cf69de7 0x2b6277ac1df0fe5 0x7a45c64ad983fe)) (q (w 0x3be634f89609def 0xfda77dc2170d69 0x12d43c547ef8fde 0x16c42ea8b70896b) (w 0x3bfe769815c9dfb 0x39b62e88e9d1cd9 0x1fb2780cb27174d 0xd8c20c8ac50b1e)))) (q (q (q (w 0x1ce45bc4ac586ba 0x3c0e21884c896f3 0x255a157c2af0d1d 0x20440d4f058a6e) (w 0xbc2b983a69e0f 0x26740b045738376 0x340038c109e13 0x20451a89c49823)) (q (w 0x3c2e62f8ada946b 0x7276dcedb0489 0x389c41a4f0d8496 0x6ac14387c89e1f) (w 0x273e4e7823c8f93 0x22b2788c50112d9 0xa1c4f64f138a26 0x3c5614382c893db))) (q (q (w 0x28d278bc7b30039 0x174465f4f1981da 0x16c0d24f1b8bb6 0x26ac47440bd817a) (w 0x3c761b58af4834b 0x14cc3418af313c9 0x279429789949e3f 0x46c7804f218a02)) (q (w 0x44c3aa4f019696 0x3c8e2698c010752 0x52792c9ab1e41 0x3c6200ac00f0026) (w 0xff41fb4f1986ea 0x1b9c26e89cb0a66 0x38961d981611c4a 0x11ea793cddb1909))))))) (q (q (q (q (q (q (w 0x77c5594f298862 0x21546b288be9e57 0x17444d5851690ab 0x16bc1ed81049acb) (w 0x3cb612f8c5687b7 0x24a797c4dd0a4d 0x1a473a4f31806a 0x164e0ea85929e67)) (q (w 0x11ea51dc4911475 0x3f45ad4f35930e 0x307660e8b749e6f 0x139c2648deb1b9d) (w 0xddc1b68a2d09d6 0xecc3f48b751092 0x153c2a48afc89d7 0x6040c285a49b9f))) (q (q (w 0x373c1a284ea9bd7 0x2b846f584310fd2 0x11ea275c3b316ea 0x1fa6264815d07e2) (w 0x21da6e7c5b91681 0x9145fa856d176a 0x2d5a2b6c1ff1b7a 0xc841804b15962a)) (q (w 0x37ae2718524976b 0x315279cc58f0c05 0x3cee0fa831f04ba 0x21da01bc0370705) (w 0x2e1a79ec31d063e 0x16ec34c8b878d7e 0x3d060bc880e9e7f 0x8e4103824d19ad)))) (q (q (q (w 0xbfc25681df00ce 0x58c13e86e71aa2 0x20c46ac82d517fa 0x228c03783231216) (w 0x1e6e3cd856499af 0x35c40b08117163d 0x24327a1c8d310ea 0x35c41268c9f1306)) (q (w 0x5cc42988311ab2 0x1bc0bc88fd02da 0x260e69888a30ab2 0x1c4c0e48397008d) (w 0x1c4436484171dca 0x23f2023c2570476 0x1a8402341c982ee 0x1aec7a186c30392))) (q (q (w 0x35640d5823b0e22 0x34c46b880eb01f2 0x228c4c1880f04ae 0x35c46ac8daf0ab2) (w 0x260c40782570ab2 0x2812023cd311146 0x147c0e446c384ae 0x35640b488531b4e)) (q (w 0x1734407869914a6 0x2b2c59e41c99146 0x272414b88fd018a 0x356438882ff02ee) (w 0x2fe40e9811301ca 0x77c6f68e3f1492 0x327c1918dfb15b6 0x173412b81c9121a))))) (q (q (q (q (w 0x228c2f28901101e 0x11c481806f0c96 0x74e76c8a9a8393 0x32ec24d821508e9) (w 0x29242f885f30346 0x2342048d871dd2 0x44c0af86e70d72 0x9b443b829903a6)) (q (w 0x21d464f824d04e6 0x23f435081731062 0x349c20741d382f2 0x2c141c784950112) (w 0x13dc5bb8a5316b6 0x1a8442981d3121a 0x23f40b688311ab2 0x1bc0e4817902e6))) (q (q (w 0x228c469887511fe 0x34414b4047808e 0x74e20b85268393 0x103e785822318b5) (w 0x1a742bc82570e11 0x5cc485880f0b9a 0x11d46ac8c3488eb 0x228c32589030356)) (q (w 0x294a23ac0470596 0x3564485869d1a62 0xb742078a10892b 0x19ac0238475092a) (w 0xb0a23ac06f0646 0x5cc6ac4495934e 0x95c163880f0937 0x228c34a8c1f0e4a)))) (q (q (q (w 0x243434c80470596 0xb746e1470988ea 0x30d60418a049307 0x5a40bb81731bfd) (w 0x3d02698c475121a 0xb2c5948cbb17f2 0x281c4848d31008e 0x228c481864b0d2a)) (q (w 0x242c23a890d0d32 0x240c3258f0b03be 0x1bc02388a30356 0x1252384c70917f3) (w 0x11c16582fd04fa 0x1bc23a890d0d32 0xcf438481df17f2 0x18342644047808e))) (q (q (w 0x356223ac3b31752 0x5cc407449582d2 0x31342f8460d9b4e 0x203c384c41703a6) (w 0x1f0464f824d04ce 0x18344868d5103ea 0x214c6ac817711fa 0xb0c163827d092a)) (q (w 0x278c4e8804700de 0x268c4e48b570d72 0x2cf432f890a892b 0x934133880f082e) (w 0x2c1a306c2cb193e 0xd0c12682671832 0x2414306890d1b66 0xb54485460d8596)))))) (q (q (q (q (q (w 0x183447e81771062 0x1ae44e487eb092a 0x11c5ab89a30d7e 0x1a74485449580de) (w 0x23ea24ac4950c1b 0x214c4ce807717f6 0xc843cf82471a76 0x16d417e8565141e)) (q (w 0x2a3c31285350af2 0x192c76589030de6 0x8bc2f282e30c0e 0x11c24a8f3b03fe) (w 0x2a8a32fc06f11aa 0xc8c79e86f31a7e 0x2c1e46a8f3b03fe 0x1ecc3e880771e11))) (q (q (w 0x14d454385710c22 0x9f445a81130ab2 0x7fc2f286f305fa 0x1bcc55188d51e76) (w 0x7fc48488d51e76 0x11c24a865f160e 0x1eca543c06f0bca 0x74c47e4b3d8ae2)) (q (w 0x50437085010f0a 0x44c03b806102c2 0x2cf42db414189ba 0x203c5fb8141172a) (w 0x55c46a8c5504ce 0x39d20a0c1ff116a 0x2a9c2db8b3d899e 0x2a1c4cd81411546)))) (q (q (q (w 0x2c1c45a82fd15b6 0x12540ff865f0c1a 0x50603780470bca 0x203c089860d1755) (w 0x9145078267116a 0x11c11782e303fe 0x5060a081a100de 0x35640b0817307ad)) (q (w 0x18344d18b5b0d76 0x1a7405443d78226 0xd0c48582cb1306 0x9f44808eb904c2) (w 0xf5c18081f505fe 0x2fa2054c06f008e 0x7d424acc89055a 0x12ec26c88fa8cbf))) (q (q (w 0x3dc54a84dd0852 0x16ec2d183a91216 0x2b443e5865f121a 0x1afc5ab89e30fd6) (w 0x77c05489090c1a 0xf5c17f830104fa 0x241403780470bca 0x96420a40478282)) (q (w 0x203c2bc8aa50fee 0x18dc32581791206 0x19e431a88fd1a02 0x1afc35c87eb1b66) (w 0x1a642dd890b16ae 0x3cf44868853037a 0x11c18383230642 0x21d447f8141120a))))) (q (q (q (q (w 0x1a32023c06f11a6 0x2aca054c327169a 0xeec62d414183fe 0x26345a48a6e84b3) (w 0x2ffa1ebc8fd1976 0x14045908b370566 0x168c1d988fb07ae 0x5044828b5715a2)) (q (w 0x31540ef82cb1d92 0x9642ed85b911aa 0x241c19182690686 0x3c6a1ebc06f008e) (w 0x4ec590850115ce 0xbfc2d183b311f6 0x2ff4371827d15c2 0x5044828081138a))) (q (q (w 0xd0c1658ec91062 0x203c46a8c5503be 0x16e4191826902f2 0x23f41a182591ab2) (w 0x1a7c1348ec90646 0x1bc023890711aa 0x163463a43d787ae 0x1b0220ac9e50a1e)) (q (w 0xe6401b44bb838a 0x6d479c82490aea 0xf5c48540378b1e 0x183679e8c5487af) (w 0x241c46a806f0bee 0x133c5674635808e 0x271c1e085b5019e 0x315401a8aaf0552)))) (q (q (q (w 0x23542fc8ab7143a 0x7fc2d88c310b6e 0x11c1348906819f 0x18d406786028d83) (w 0x16c43608bf510ee 0x241c0378c4103fe 0x36641f140cf808e 0x2fd479e46358bfe)) (q (w 0x1bc46a86c118aa 0x265e35f8996950f 0x15dc79e8a210596 0x7d43608e3307c6) (w 0x1a5c68080cf150e 0x11c483806f1516 0x3b6a067c3d7121a 0x6540cc8ce903fe))) (q (q (w 0x33e067865087af 0x65446a86c10c19 0x11c4838aa30ada 0x1bc067854503fe) (w 0x23f434f8078819f 0x17f22b6c4dd0a5e 0x44c2b6860d8ad6 0xab413c8d43101e)) (q (w 0x242c12c8c5b193e 0x17441918ae91aa6 0x11c483854500de 0xb544c4456d9546) (w 0x11c3068906950f 0x2674710460d9546 0x242c68086110fa2 0xd0c089827d04f2)))))))) (q (q (q (q (q (q (q (w 0x16a4785830105fa 0x228c4848047120e 0x15b42a28535019e 0xb544bd4a8b80de) (w 0x214c0b48831197a 0x333a4bdc8fd09ee 0x15dc1d485ff049a 0x281c4e6866307ee)) (q (w 0x1afc34a89a30fb6 0x20c4407808305aa 0x2c1e1fe81770846 0xbfc59bc1131c41) (w 0x1f1c0b9861104fa 0x1e3c3c28831133a 0x23f44bd85270a56 0x24246808697160e))) (q (q (w 0x183454683fd121a 0x14d406788a31516 0x15642a28047120e 0x14ae037856d1546) (w 0x242c6808697170d 0xc1c79e8be10b72 0x11c483806f0a56 0x14ae2b6890d1546)) (q (w 0x327c5e187c11979 0x13dc0b688528adb 0x263413c856d121a 0x1bc21188fd160a) (w 0x18361fe8047120e 0x4e417f874d09b1 0x13dc47d88530642 0x31bc58284dd09c6)))) (q (q (q (w 0x135a3a6c3fd11fa 0x94c2c347c7966e 0xb5438782390cc6 0x128425181df1a02) (w 0x24143d287730b6e 0xeac1d9873f06aa 0x14bc22787c711f6 0x24343a6851f1632)) (q (w 0x240446988d511fe 0x281c35f87db120e 0xfdc1d48695133a 0x203c04183f90716) (w 0xeae1fe89a3139a 0x14bc6b287c71b29 0x12861d48901083a 0x17e426e8ad510ed))) (q (q (w 0x23f42b68b0504ea 0xeac5e183230942 0xfdc34a899d120e 0x268c4e6880f0106) (w 0x2bd448143ab87fa 0x77c387823d0943 0xecc48285b71dba 0x20c29787c711f6)) (q (w 0x2632251c3a9101e 0xdac25188fd0756 0x203c04183f707f2 0x281c4ce89cd0c1a) (w 0x241c03786951346 0x14ac06788a3008e 0x20c38343ab87fa 0x77c251c24d0472))))) (q (q (q (q (w 0x11c4838ab3025e 0x15b606788a30a56 0xd0c1658da31215 0x3404544460d9e7a) (w 0x18340ec890b0686 0x180c306c90d0aee 0x128c383c6010b72 0x281c35f87eb0fb6)) (q (w 0x241c03781df0d2a 0x1a54503856d008e 0x1d361d580cf1146 0x18362dc85f70c19) (w 0xdac11d8a050941 0x2d842e644a187f6 0x1834301824d0942 0x1d342db85b10752))) (q (q (w 0x1fac50389cd0ada 0x1afc34a89a30fb6 0x14ac023890700de 0x128606788a30756) (w 0x242c54a80bf1c41 0x68c0d48a150512 0x21dc04182990476 0x9e413a84a3101e)) (q (w 0x234c47f824d04de 0x281c4848047120e 0x278c3e58695133a 0x243438380cf1146) (w 0x24141d58047120e 0x128435f87eb0fb6 0x3294170456d80de 0x327c3e08f0b03b2)))) (q (q (q (w 0x18361918bc30c06 0x128c0ef8b371535 0x1bc2b6860d04f2 0x281c1d58047120e) (w 0x228c2508695133a 0x19046a943ab819e 0x2fec6d78d588943 0x1a5c48544a382c6)) (q (w 0x29d42e888828adb 0x3b9a306c3bb18be 0x17346ac8cd71e56 0x327c0bc824d101e) (w 0x33c45181770c1a 0x1a7c47e8bc30a56 0x1bc2b6890d1216 0x14ae1d58047120e))) (q (q (w 0xd0c00580671909 0x2b6c2e88275040e 0xc8c2958c5b10ee 0xeac2b6890d1786) (w 0x11c483806f019e 0x5e42e68cd6819f 0x76463c88a305be 0x9d403783230686)) (q (w 0x26f21d5c047120e 0x1a7c294878f133a 0x20c448588fd197a 0x14bc577452b80ee) (w 0x180c1fe852b18ea 0xb7c48088d50492 0x9d41a181cd03b2 0x2b344c4452b8646)))))) (q (q (q (q (q (w 0x23f465e869f1656 0xb2c16f852b0756 0x33c43b82750686 0x241c485806f0646) (w 0x192c52643ab808e 0x64c2ee826f0a57 0x1c1e0238907019e 0x81c64785410891)) (q (w 0x354c57f80670ba2 0xa3c31f8d511a86 0x235419187070756 0x1bc0678047120e) (w 0x11261d98b148757 0x5840b180f91a4d 0xbfc44182fc8e0f 0x14f437a87188e9b))) (q (q (w 0xb1c2b280b90516 0x136a37ac1ab0586 0x31dc03c83a90226 0x23541de83690882) (w 0xef640788fd1202 0x24342b689a50945 0x1c1c67644a38756 0x1c4458486bb0aca)) (q (w 0xef40ef823d0e1a 0x173427b84a311f6 0x20c40bb817311fa 0x181c469887505aa) (w 0xeac486856d019e 0x6ac48585910aee 0x11c483858f1206 0x18dc37a43bd920a)))) (q (q (q (w 0x25d44e88b090cc6 0x23f465e8c3e8deb 0x278a3b9c17902e6 0x181c17183bd0dea) (w 0xeac486856d019e 0x240c037890b0aee 0xef602389070b1e 0x93c2ce8dab0d59)) (q (w 0x8ec11e8163163e 0x388440785cd022e 0x26744c887730aca 0x2d5c3c287eb140e) (w 0x6ac1de86bf0d2a 0x163c429890b1206 0x23fc79e8321037a 0x24342b688d310ea))) (q (q (w 0x1bc02389070756 0x32b21dec3070aee 0x111c22081770962 0x294c47d80e51ab2) (w 0x7fc17a8bad0946 0x16446658bf300ee 0xc842c781d903b6 0x23545078f3d063a)) (q (w 0x24342b680cf05c6 0x7402389070756 0x3cf20edc06f077a 0x241c03789030b1e) (w 0x372c33d4441808e 0x119442987eb09aa 0x19243c983210d7e 0x746de8bf305f2))))) (q (q (q (q (w 0xeac486856d077a 0xc1c0378047120e 0x15640ed82b50c5a 0x345438741db8882) (w 0x6ac4e882c304fa 0x8f459b89a0856b 0x6ac15a870d0dca 0x228c03f864b1206)) (q (w 0x260c0b98f2d101e 0x24342b680cf11aa 0x76c02389070756 0x228a15ac2cb00de) (w 0xf5a1dec6070eea 0x44c74c83bd0c96 0xad46ac82e114ea 0xeac06783430596))) (q (q (w 0x76c0378047120e 0xad40ec8342856b 0x6ac60f42b583b6 0xbf40ef8a73077b) (w 0x9bc1ebc877051e 0x24342b680cf0c0e 0x1bc02389070756 0xad40ea824d03b6)) (q (w 0x1106134801c83b7 0x11c48382b503b6 0x9bc79e83d683b7 0x15b4067860704ea) (w 0x11c48383ab121a 0x1b04451824d00de 0xf5e2718b04856b 0x269c251c49b0591)))) (q (q (q (w 0x12c61d5890d0ada 0x1a543928dc70591 0x6ac1d5890d0ada 0x2f7434a464984fa) (w 0x24342b683e3178a 0x17412784fe8cf7 0x20c699823b047a 0x28a450686810546)) (q (w 0x13dc29387850f0e 0xd0c183832110a6 0x281c39282c30596 0x203c171887511fe) (w 0x15b40d583fd0b32 0x214c0b48cbc8d03 0x1e3c293852909ee 0x175443b81bd0d02))) (q (q (w 0xff42ff85b90cf6 0x12c432488fd0c06 0xeac486856d04fa 0x76c0378047120e) (w 0x1a52258c1ab056a 0x19261d5890d0ada 0xb1a15ec2bd19a5 0x6ac25182bd0936)) (q (w 0x214c59b8758857b 0x180c1fe8b0509ee 0x19244ce8725057a 0x241c1d5890d0ada) (w 0xad40ed806f008e 0x77c2e6823c857b 0x281c4ce8b37060a 0x126e2b6809b0d2a))))))) (q (q (q (q (q (q (w 0x203c251c42316c1 0xaf447e890d0936 0x11c48383ab0962 0x12c60d581db00de) (w 0x180c211849b101d 0x12c414782bd11fa 0x33c02389070356 0x76c1d5890d00de)) (q (w 0x33c3038a73056a 0x126e5118634857b 0x7fc12380ab0c05 0x23541d581db0936) (w 0x228c0238907056a 0x24a258c06f057a 0x2aba2b6c24719ee 0x15b42da89b30c4a))) (q (q (w 0x91412380350962 0xeac0ed849b03fe 0x11c48388d5019e 0x1bc15e88a3056a) (w 0x1be16e8a20808f 0x2ec2288057104d 0x1dec6ea84610eb6 0x268c35d8161003e)) (q (w 0x2cac1c7811916b6 0x121c3a540cf960a 0x2d643b541db8906 0x192c2a28574856b) (w 0x17ec6658cb6857b 0x1a6c54843ab8aea 0x12c626e8d248907 0xe9a2fdc63f0ca1)))) (q (q (q (w 0xe9e29789e50a5a 0x91231ac3750ff5 0x102c4c64649981e 0x1a063178b808cf7) (w 0x287a360c41d1615 0x5e478346f58ba2 0xae020802a8eb3 0x241c4a584911471)) (q (w 0x257441f864d0c96 0x1a4410d84b08083 0x16841e585b90b9e 0x7fc4a985370b4a) (w 0x44c0d781ab1162 0xbfc16383e703be 0x2b844e883231aa2 0x1b8c37288cb0dba))) (q (q (w 0x58c13e8281050e 0x23ac16a80eb17fa 0x3a2c4ad8939111a 0x1d64430895d1d0e) (w 0x5e440d8041107e 0x6be3ac817102ee 0x56c2d58d411c0d 0xf7c08985df05aa)) (q (w 0x14cc5e884d5158e 0x1b9428089d109a6 0x2e840b189190852 0x193c48380ed1726) (w 0x1044ad81af1296 0x5c4430875907fa 0x3a1c4ae8177107e 0x13543c882fe8083))))) (q (q (q (q (w 0x6be280832315fe 0x1352020c0411251 0x3a62258c4d31946 0x132c5e447598356) (w 0x114c0a744cb8bb2 0xc746f040d981b2 0xf3e1e785ce829f 0x9122e7cc9117d1)) (q (w 0x4b446545d998a2 0x290c263476b9232 0x28c448789a30ef6 0x1ac5da8a9b14b2) (w 0xf1e1d48e81078e 0x13523b9c1131e6d 0x186c30c82ff0f26 0x8a434485e08c33))) (q (q (w 0x28c475e8b148eeb 0x87411189bf149a 0x249c325819303be 0x6ac2d386948f0f) (w 0x3cec07e8a31114e 0x1e1c18084cf0d1e 0xea446d827d0c36 0x192c492864d11fa)) (q (w 0xb2c3ac43c7878e 0x7d437b88a701fa 0xf1c17f82fd0226 0x193447e864b124a) (w 0x12142468db0878f 0x1a3431686e90cc6 0x2b442d18ebd0b7a 0x25bc35f8b570fb6)))) (q (q (q (w 0x88c5268929146e 0x64c0ef821f043a 0x248443e88d9041a 0x249432688fd125a) (w 0x3cda242c9270c96 0x9bc42b8a370232 0xb5441a834302d2 0x3af2246c92d0596)) (q (w 0x25bc552866315ca 0x192c492892d1252 0x229c0f483bc8b4f 0x93411385a7100a) (w 0x1eec32688fd091a 0x192c49286bf0fb6 0x6ac6be43bd924e 0x1c941de8edb114e))) (q (q (w 0xea424281930d2a 0x192c49288c1091a 0x29321dec64d11fa 0x28c451b85dd04de) (w 0x29ea2d3c64b0326 0x1fcc1bd825500a6 0x1c3c2c58a3d183e 0x229c49481e90356)) (q (w 0x8941148edb149a 0x278c1de8b09060e 0x8340c988c1090a 0x24b41d4892111b2) (w 0x192c492864d11fa 0xf1a1dec5a7124e 0xb921dec3bd063e 0xa1c45381e915a6)))))) (q (q (q (q (q (w 0xb9649285371db6 0x6841e3c0fd0591 0x1d66392801d048a 0x1e1e14386950b16) (w 0x23f43c383331461 0xc7c46082e50c9e 0x64c1838225043e 0xef449583a9124e)) (q (w 0x28c45e18a368f23 0x23f43c389268f27 0x23043c987878c9e 0x24ac0cc879115b6) (w 0x3afc1a147c7877a 0x64c0cc831110ae 0x168c2dc8c5a900b 0x68412288a703d2))) (q (q (w 0x2d5c3928ad11842 0x2014497848d0d2a 0x66456d88c10f8e 0x1e44493892b0752) (w 0xef43c9864f11fa 0x198c16586a68f8f 0x168c71885ff0aee 0x1afc5ab87db15a2)) (q (w 0x1a9e0ef892d124e 0x230414388050ead 0x24bc31786a71dc2 0x88c1108643137e) (w 0x1e4c3e381df00d6 0x24ac1d48199125a 0x306a035c791077a 0x37c436585770bfe)))) (q (q (q (w 0x16943d58b09114e 0x19bc30847578a6e 0x230414386cb05da 0x1af449787571dc2) (w 0x16943d587cb0f62 0x297c308466f8a6e 0x26fc348862d078a 0x16943d587cb0cde)) (q (w 0xea40ef82230442 0x1ac49285370f22 0x88649383bd1256 0x7a41e2cedb0039) (w 0x249429b81930d96 0x24ac03582210f26 0x19be1de89270752 0x16e43178c5b125d))) (q (q (w 0x2b84542859f0c22 0x230417e827d16ea 0x88449687930cde 0x66403589250a6e) (w 0x249c1de892b0752 0x97c00e406b8f22 0x1b2c2cf81e91d7a 0x8865ba8ae1124e)) (q (w 0x2ca45aa84711529 0x23f4246828708e3 0x88429b89250c9e 0x23041d48b75150a) (w 0x190c346892f15b6 0x1e4c496892b044e 0xef43c8806b043a 0x2b6a035c199124e))))) (q (q (q (q (w 0x3af2110c6070332 0x1a345708cb104de 0x6643c9864316ea 0x89c10e82211182) (w 0x8864938607044a 0x23f45ab89911505 0x192c32685a7124a 0x24ba110c2211256)) (q (w 0x23f4346848d08e2 0x193c143892d0c86 0x14dc56d89251182 0x2dd454281990c0e) (w 0x2a941378928877b 0x24b4492899f0b3a 0x12b41de892b0c96 0x8941268b570d72))) (q (q (w 0x229c110821d044e 0x169c3c94221924e 0x229a110c25d0442 0x1a3412285b91962) (w 0x18b4317892f137e 0xef65428ae10c22 0x23f429b864f1249 0xa1c0d080fd077a)) (q (w 0xd0c1658c211a82 0x24b45ba86950e4a 0x181c49382210f26 0x162c05e82f0877b) (w 0x68412288a703d2 0x25bc4ed89910aca 0x14dc4948b7516ae 0x1e1c4928a4d05ca)))) (q (q (q (w 0x236410681930f26 0x181c11089271242 0xef410f8229060e 0x23043038ede817b) (w 0x2dec61d42e5817a 0xa2417f8133002e 0x2a5452c84e704fa 0x10c41d883b91722)) (q (w 0x248443e88d9121e 0x4ce542892f0c5e 0x317414b877305fd 0x193c47e86a70266) (w 0x24bc3178b75124e 0x261c496860718b6 0x3af42d041339346 0x4cc4928a4d0a6e))) (q (q (w 0x7d462d8b7515c2 0x77c10f81f90446 0x2f4460879305ca 0x249c0c981990c0e) (w 0x20d2035c22100d6 0x307c54b896702e6 0x28f205ec8a70356 0x63c0d383e708e6)) (q (w 0x276c39287e7185e 0x1fdc1e589911c5e 0x35e42468b750d2a 0x2f40fa88c1090a) (w 0x236410681df043e 0x24b42d3892110fa 0x249c492864d11fa 0x1ac495864b12de))))))))) (q (q (q (q (q (q (q (q (w 0x2d5c4c88b46817b 0x2f476d8133914e 0x23f42d382210326 0x192c4b789250c9a) (w 0x265a05ec06b1256 0x7d431688c1091a 0x4cc76d821f137e 0x64c4b780bd125e)) (q (w 0x23f449685a70442 0x24ac32589250c9a 0x3acc16140bd80d6 0x1a92099c2fd04fa) (w 0x1ab405c80ff00ae 0xb1c161870f0b46 0x230424681e9136a 0x1c945a385810266))) (q (q (w 0x1a543f58ae11322 0x6ac35f8b7516ae 0x88c4978edb114e 0x29342ee85b90452) (w 0x249447e80bd1252 0x192c32685a7125a 0x8340c9806b1256 0x249c490887d11b2)) (q (w 0x1774526406b8442 0xa1c5c640b98326 0x3fe1c08574817b 0x4ce40082d5103d) (w 0xa1c6bf89dd07c9 0x8361328bf483f3 0x1e346a985a91aa1 0x88632586170c4a)))) (q (q (q (w 0xd1c1a5859f11cd 0xe0603f86c285cb 0x11e423d84510879 0xef634b89608763) (w 0x2c09d865918c9 0x11c60758dcc87cf 0x121609781d51381 0x38fa246c1df1ae5)) (q (w 0x33ec2f944e780fe 0x2fd45518bee8b03 0x2b640ff8263011e 0x169e0668dbe8b17) (w 0x292a321c06519dd 0x23400e465980fe 0x3f47698bda8cdf 0x18ce4b586328d4f))) (q (q (w 0x692361c25f020d 0x290449241a58ba2 0x2cac66d84768eaf 0x20423b9c9e313e6) (w 0xdd4794478797d6 0x2e6461c89288f23 0x1eae31789968f27 0x37ca3e3c69f0fb9)) (q (w 0x1d523eec077134a 0x23023f3c9270766 0x20165508ea90d3e 0x21d60e68a75194d) (w 0x2fd42ba85a90579 0x21de5f081b50b1e 0x2a6c4cd81571729 0x214a441c3231aa2))))) (q (q (q (q (w 0x214e40188231c36 0x228e6f0869d19fd 0x33fc453c6971135 0x214e6f988529163) (w 0x133603f84cd0b99 0x35a21dec3bd12c5 0x207a2e6c16310a6 0x139a429c8130d3e)) (q (w 0x77c72144e78232 0xc744538e4e91f7 0x23fe17c8d3a914f 0x318a01bc265006d) (w 0x1ce463a49038332 0x259e24485248e73 0x25a24bdc26b0c05 0x20440f49698aaa))) (q (q (w 0x265e34d8c3e9307 0x33da284c5091159 0x1a840e949a1801e 0x269e34d8dea83a7) (w 0x229a319ccf10c65 0x39ec58648a78646 0x145e50b8516936b 0x2de21f0c35d07c1)) (q (w 0xd945624a0f832e 0x67e0cf8c10943f 0x12ea511c18114fd 0x66430644bb8a96) (w 0x28a634c8e3c8c1b 0x2e4a51cc69b16ed 0x155c78f40ed81da 0x103e194840e947b)))) (q (q (q (w 0x3c8a32fc1ff0cbd 0x1a747174a419416 0xf861b283e094bf 0x1a0250fc359143d) (w 0x1a840b346818d2e 0x1a860ff8efc82cf 0x1a207c199081d 0x18aa53fc2df05ba)) (q (w 0x20435346198c32 0xd4c3154a8386ea 0x15e454b4a89991e 0x2bfc110843a9517) (w 0x1f1a21dc32305fe 0x3f476a47c78912 0x1bde52e86f69523 0x2a966f981191665))) (q (q (w 0x233a020c40d0081 0x30f434e88650232 0x207c34e881a881b 0x219c076890c958b) (w 0x247a076c965108a 0x207a486c91d0d2e 0x2d6a563c8210d2e 0xcbc1be4ad38236)) (q (w 0x2b960408d6c86fb 0x2bbe467869711a1 0x37f23f7c7ef098d 0x218257ac323142e) (w 0x38e2583c8650d3a 0x1a744674b0d9a96 0x1adc6194b159196 0x1d5c3cd46b786ea)))))) (q (q (q (q (q (w 0x2b623cdc9251256 0x266c0834aaf955e 0x2abe5578bee966f 0x582558cab1134d) (w 0x91a262c4c5164e 0x37bc2fe4b279a6a 0x30c42e983db0c02 0x2de6075883296ef)) (q (w 0x24b416a80eb16a9 0xb841a14b7b906a 0x4440b9804a970f 0x352c59989ae9723) (w 0x2e4e0fb8eda9667 0x26be4d78e3b02c1 0x3a625ccc0eb0d55 0x2c0494bad81d6))) (q (q (w 0x2e2441f4bc5800a 0x2e265c488349793 0x243c4938ebd0891 0xa6c38d4bd19836) (w 0x2fd616482c717bb 0x2c063488b010685 0x3a12067c4e5019d 0x1f9c4874b7796ee)) (q (w 0x24741d98d468fcf 0x1aec4d1869f0eaa 0x10925fcc5e502c2 0x180c2ed811d0732) (w 0x2ff2608c34d0bfe 0x284468d4c19811a 0x311c61c4c1b8326 0x13a41fb4c3987ee)))) (q (q (q (w 0x58261fc59f09d3 0x27144094b4f969e 0x1e3c4ce8e92989b 0x318e4218c83103e) (w 0x1b0a080c10101a5 0x30ac26d46c384ca 0x25a42db4c2b89ae 0xb5c16c4c778b5e)) (q (w 0x14ca16bc497093e 0xeaa16cc9b50952 0x3c3211fc5ad047e 0x1a4a1d5c1a10356) (w 0xfea233c46712d6 0x22c0b1449780ee 0x45c08a8b1f0d62 0x16b620488ca893f))) (q (q (w 0x149429484031b35 0x156e2ad8cae8d27 0x11a4b5c5b916f9 0x323e2188b7d8c9e) (w 0x1a32651c431112d 0x143c652c64d0c8a 0x664113822517e2 0x2fc61d983f6844f)) (q (w 0xbf2622c5bb1889 0x39d22d3c3010b4e 0x21444f24cad80ca 0x38ea657c51510b6) (w 0x1043f74cb19a96 0x1fbe1d980fd02ca 0x2bca5c7cb8f02bd 0x1045e44cbb8bba))))) (q (q (q (q (w 0x2f260408e531866 0x2042667ce8f1345 0x2b14400880908e2 0x2b72238cccf1792) (w 0x1b8c4ed8d41162e 0x6b258bc6e513a2 0x2a144ed8add1572 0x17445048a0e835b)) (q (w 0x146ed85ca9413 0x2f260bc827a9573 0xd0a667c0811a09 0xacc1574cd7839a) (w 0x2fac5178460855f 0xb544114a2f8862 0xd4c1a785b699b7 0x2ef45aa4ced83fe))) (q (q (w 0x11f42994bbd96b6 0x11da677c50108fb 0x27a64fc89e917b2 0x27e61e583d50b3d) (w 0x2f660e381c10ac9 0x33de4648537118d 0x1172680c1e9133d 0x150c2db4d158726)) (q (w 0x349e38281f29a37 0x3a12698c9b30b69 0x209a5dfc5d1177e 0x10bc5d4805906f2) (w 0xfec4fc8389086e 0x2fc442485370dda 0x2d5c56889cb0766 0x33021c4c9a30ef6)))) (q (q (q (w 0xc745e64827863a 0x27066b289c093f3 0x208231dc7d70c75 0x1ede408881f0f6e) (w 0x204a3ebc07f1035 0x203c4088801097a 0x24ac78788fc897b 0x210a410c813121e)) (q (w 0x242c4b0891d1a3e 0x2f3634f895691fb 0x1c6a660cb1f19a5 0x36846904d1f80b6) (w 0x148c2f386809ad3 0x3912291c6bf0f0a 0x3bea6b8c5e502e6 0x35e633c85f10542))) (q (q (w 0x1724378829b1781 0x365c6b88d790b76 0x19840e385831b36 0x213c42388590dd2) (w 0x1eec66d84ef0c5e 0x1f2c35f87eb0fb6 0x36820e3c69d13c6 0x366c5e98d790b92)) (q (w 0x1fac0e384990a42 0x216435f87bb0fb6 0x18bc34e884f108e 0x21341878da0838f) (w 0x2192187c84710b2 0x2ec21c4d719652 0x1ad414e8a95058a 0x14e479f888f042e))))))) (q (q (q (q (q (q (w 0x278c39287cb0a22 0x198c69085850d2a 0x1e543af86bf0fb6 0x14846cd8d971426) (w 0x71c6b884890932 0x216457c84ef09e6 0x19ac34e884f108e 0x71e42b88650c5e)) (q (w 0x1614378829d1781 0x18bc34e86631a42 0xb8c18b429d8b92 0x1cec14e82a1061e) (w 0x17242e3874b0e7e 0x278c5bf86810f96 0x1a74427884710b2 0x1afc3ed862f1452))) (q (q (w 0x219434e84930932 0x2f9a14ec1c710ae 0x71c14e86bf0a46 0x2194317869d10ae) (w 0x200a14ec177038f 0x268c35d81791d26 0x219414e88230d3a 0x395c2d841c7838e)) (q (w 0x267c6c08d9e853b 0x14ea150c1e91362 0x63c3778d810e1e 0xa8412882550d5a) (w 0x2192150c1e91b1e 0x379c443430f8d2e 0x10c44f643178646 0x14461ba804689df)))) (q (q (q (w 0x3422291c3fd15ed 0x27e4551453b867e 0x2adc1348cfd164e 0x12744ab46ef83fe) (w 0x6145d488888e77 0x1fc442f484f8302 0x29740b485a69363 0x7d468b831f116e)) (q (w 0xfa404949ed87c6 0xc7c12288b7006a 0x1bc0c343e983ea 0x215a45bccf10a76) (w 0x39a45fd88031362 0x296445b8695133a 0xfa425c89ed02d2 0x2ac21f4c66b1462))) (q (q (w 0x1fc440049b1893a 0x138c63189b1107a 0x20d23f8c4b90cd6 0x19ac5188813113a) (w 0xb2c3358a310fe2 0x15dc0bd83211442 0x19ac1f484b913da 0x1b94613892a87d3)) (q (w 0x290c50d8ba70a82 0x28c41178835125a 0x1eac42047f18cd6 0x3ac56947ab9362) (w 0x1eae3d5884310ca 0x9144d8c1a11d31 0x20d452187f101d6 0xacc455864b0f56))))) (q (q (q (q (w 0x33c40c38a3119d2 0xfa40b9816d0aee 0x27b40ec833d0596 0x5cc52e866b0972) (w 0x25ac30047ab87d2 0x14ec6658a310156 0x29643d58a21060e 0x19ac4f683e902da)) (q (w 0x24b21f4ccf10972 0xf5a3d5c835152e 0x1ec3da43d78d36 0x168234dc16302be) (w 0x37e23dac181030a 0x115c08647f185aa 0x34d437f445781ae 0x2eaa14ec1ff053a))) (q (q (w 0xc04624896b8226 0x1a6469f8e510dfe 0x2a8c0ff895b12c6 0x3ac77346ff853a) (w 0x286e77c8c3693db 0x137435d8e7d1c99 0x21040b48b051346 0x286c07e80eb1212)) (q (w 0x258254bcef91c5a 0x21045fe8ab185aa 0x9f454b892b02ee 0x29ca54bc81d00fe) (w 0x2a5c4594ad392ce 0x3ac61b88b2952f 0x24ac77c8af79082 0x2a5e54b817302f2)))) (q (q (q (w 0x9f44598ab11831 0x68c12786ac95f3 0x2c7c0ef823d0472 0x26740b081170b96) (w 0x224450d8695140e 0x218c77c893d11de 0x5cc0b4881d00fe 0x2be442081771256)) (q (w 0x2a5c14b82991166 0x3be40898b52822f 0x258250dc1171166 0x5e440e807f02b6) (w 0x286c49581771082 0x45c089827d1166 0x274455882c4822f 0x56e0758ba70dca))) (q (q (w 0x3ac5d382d516b9 0x258434e86949437 0x3be45694a97933a 0x93426e892b133e) (w 0x1d341a18d0d02ee 0xc8c5e187c103be 0x12b408b88b31aa2 0x2b4e37087850dce)) (q (w 0x2b4c4b186970d29 0x26744b08a9712b6 0x5cc6c9881c952f 0x29ca569c8b3152e) (w 0x258434b8bdb0e1e 0xc140ef881d00fe 0x258c4598173152e 0x45c56981131432)))))) (q (q (q (q (q (w 0x2a5c4458840952f 0x2be612b8ee695a7 0x77c0bc881d01d6 0x1a6449589631aa2) (w 0x210408b8ad31df2 0x234459895b152e 0x2a5c57b46999166 0x1d347908d0c952f)) (q (w 0x24ac1de83231786 0x45c34c8a971df2 0x196208bc8f1127e 0x5dc420465981d6) (w 0x2a5e34e89608d33 0x222e0468ef91115 0x1aec6f9816910c5 0x23444588411346))) (q (q (w 0x22cc08b88cd1df2 0x12b477984e69117 0x28ea569cdf30dce 0x25841d7849108ae) (w 0x29cc53d806d00be 0x6ac0d482310576 0x1b8c07581191122 0x37cc37289f30daa)) (q (w 0x93c129827f050a 0x115e477893d15a6 0x56c22b87f112c1 0x20746da88630232) (w 0x5dc420817902e2 0x2334459888b1256 0x12244b04117822e 0x334a22bca7302b7)))) (q (q (q (w 0x2ec264488b81d6 0x268c3bd812716b6 0xea426e87e08993 0x134a3f0c4db09aa) (w 0x1b841d487851e5e 0x1f8408981610eaa 0x32344418ada8eab 0xb9c16247e183fe)) (q (w 0x1a5439280eb16b6 0x9a412448b39082 0xfa613483e895a7 0xce01c80330f65) (w 0x310201cc1f510e9 0x27746f94af78ae2 0x3bd412343e587ca 0x218c08c8311022e))) (q (q (w 0x27764668963077a 0x46408b8bab1891 0x233443183bd13ba 0x233443183bd0fba) (w 0x277620484828fbb 0x1f72593c1ff1699 0x24fc625853b198a 0x5825aec33d022e)) (q (w 0x374455f4bc19cc2 0x77c34e87f297cf 0x44c19f824712c2 0x256c08b88cd060e) (w 0x309e19787dc9833 0xcfc63c4c4182aa 0x31046258c191996 0x1f7408b8aa318d6))))) (q (q (q (q (w 0x33646794c1982aa 0x9065538ab30482 0x90460c8b3d0d21 0x45c2e885af154e) (w 0x55470842419546 0x1f720aac5d10482 0x5b45e0424182e2 0xef417189a50fba)) (q (w 0x3a746b249a58cd6 0x306628b86009783 0x1efc4594c418a32 0xc1c51082cb1786) (w 0x26944b181170fe6 0x3ac4d88ce49167 0x1efc62588410776 0x288473682cb07a2))) (q (q (w 0x45c13488f1127e 0x26c65e18ef91256 0x5dc35d8d7f1081 0x26c418382f10e62) (w 0x24ac0b8886305c6 0x22cc4d289631df2 0x64c0e7841a9167 0x163c0aa84d4839f)) (q (w 0x2ee463c8bc31896 0x2f045f384651416 0x24fc74e8369025e 0x2a5c5d5415591e2) (w 0x45c62488b312b6 0x26c60fa8902934b 0x10ce21980f50fd1 0x2fd23f4c4dd1655)))) (q (q (q (w 0x14c03d82490342 0x45c4778a5300ee 0x30a25fac9e313a2 0x30a608b8c4904d2) (w 0x1a2c3a5862d1ad1 0x17ac2dc85bf0b7a 0x22444b08cfb0932 0x278c4ba893d11de)) (q (w 0x116426e86bf0f76 0x253477c898d160a 0x115e2ac84568b7b 0x255477c898d0b7a) (w 0x1fdc22b8cfa8b7b 0x26344aa85bd12c6 0xc2c46645bd9df2 0xc1c10b8d23031e))) (q (q (w 0x22440e285e90cf2 0x17a608b88f1127a 0x360c13f86f112c1 0x19d42e486ff119a) (w 0x8bc47788910be2 0x276c35f87bb022e 0x258c2cc85e516ea 0x17a432b89608fef)) (q (w 0x116435f87eb0fee 0x365c38285bd131a 0x24f477c8b0511de 0x9fc6c145e992c6) (w 0x45c11786ff119a 0x195e5ba89db0b32 0x195c35a8bd312c1 0x17cc33a82190ce2)))))))) (q (q (q (q (q (q (w 0x366c38285e90bd6 0x24f447788911b2e 0x1afc3dd89e312ea 0x16f42f28ef9160a) (w 0x12644b0421992c6 0x86677c898d0432 0x121e24c8487151d 0x23bc4b0857f14e5)) (q (w 0x166435f87bb127a 0x864243815b0cd6 0x263458284590b7a 0x5a4420415b9df2) (w 0x120c4318961093a 0x2c7c02a88b28433 0x2d4408c87071426 0x23344318dc909ea))) (q (q (w 0x23bc4488c9f02d2 0x11644d186bb127a 0x12640ad895b160a 0x3be44c6849d1082) (w 0x45c22b8c690f7e 0x1274420815b12b6 0x56e77c898d12c2 0x26340ad821912c5)) (q (w 0x115c2c0415b9df2 0x1eec08b826912b6 0x93477c898d0d7e 0x1274537415b82b6) (w 0xd0c03782cb1082 0x45c2ee8c4b065e 0x15dc30089611df2 0x56c1fe8c290c06)))) (q (q (q (w 0x5b46ee8d5c8433 0x258c4b0851f02e6 0x10244ad8e2d0432 0x26f4420421982b6) (w 0x864665807702e6 0x38b4204895b0c06 0x3be44d186bb022e 0x56e0ad8c2907fa)) (q (w 0x91210ccbc1025d 0x1564539445795ee 0x56c120892a890f 0x5c472d88628b03) (w 0x1a6434e815b1256 0x2584466815b1256 0xc8c2dec95b090e 0x266c5908e748bd3))) (q (q (w 0xbf456d8069055a 0x45c0ff85e9116a 0x1a62de815b1256 0x1d1459085151571) (w 0x2fdc03082ad1336 0x7fc45a82fd15b6 0xc8c0ad892b022e 0x1a464685710f66)) (q (w 0x16f437f85bd022e 0x9a46914069822e 0x834728811711e2 0x836034811703fe) (w 0x24aa22bc25f08ad 0x312a2b8c15b02e2 0x9a4106833b0672 0xcee2b88069022e))))) (q (q (q (q (w 0x309c19d81f708ad 0x83403481170ae2 0x36ec03986008677 0x7dc12f85d5045a) (w 0x8643ee40739372 0xcec1068069127e 0x32ac2978a3c83ef 0x1f745dc8f13163a)) (q (w 0x312c10688f1127e 0xcec03981f704ca 0x45c0ad892b00d2 0x1a60ad892b02e2) (w 0x14ec0b88c2716b9 0x24ac08b893f0686 0xe4466407382b6 0x44c08b893f0232))) (q (q (w 0x2f6c03b82471d9a 0x35f474c87230d76 0x6840da80730596 0x3f40ad892b022e) (w 0x1bec0d84039890e 0xa2c01480430e32 0x30423c810f103a 0xa6451d849102f2)) (q (w 0x312c17189611082 0x156411782090f7e 0x9140ad892b00d2 0x35f44f986d500c6) (w 0x1b944e880fd058a 0xe4124807717b6 0x10e08b8073090e 0x1cc021817714b9)))) (q (q (q (w 0x256a021c15b1256 0x11e434e836b10ee 0x2584420849114a6 0x3f40ad892b02ee) (w 0x1dc5ed86e513e6 0x121c08b80390492 0x1cc16580428073 0x2ac442040398072)) (q (w 0x10e0ad892b02ee 0x256c03b8a9714a5 0x121c07e811704d2 0x266474c40698072) (w 0xe408b8119134a 0x218c24380fd0086 0x1a40ad892b02e2 0x233454b8bbc80d3))) (q (q (w 0x9a44ad833f00d2 0x3f402181170072 0x1d941d84039890e 0x258c19785168087) (w 0x9744ad8c4b111e 0x9343dc826904c2 0xff44aa811711e2 0x32fc667891a80d3)) (q (w 0x1e2c159864508ca 0x255464f8ae915fe 0x1ce0ad892b07fa 0x27ec26b89a1027d) (w 0x34141fb891b0752 0x1b9c4e581170102 0x1cc43188cd16a2 0x20740758b63077a)))))) (q (q (q (q (q (w 0x14bc29888631082 0x24ac0b8817702f2 0x1a41fe895502b6 0x11a457f81ce80d3) (w 0x2d8c1de87ed0b2a 0x5e4420881d01d6 0x23c449f863302ee 0x180c0ad892b0072)) (q (w 0x1ce034811704d2 0x1cc29989e50bc1 0x180c3008bf30446 0x45c478893f04d2) (w 0x1a401c815b1256 0x3ac54b8b6280d3 0x5dc0bc8841103a 0x56c495806912b6))) (q (q (w 0x5e444e881c80d3 0x56c49581771082 0x12a4681890880e7 0x1b9429989f30902) (w 0xe47808eaf09ba 0x3ac0b8886312aa 0x56c49581771082 0x14cc2548f1083ef)) (q (w 0xd740fb891b0a02 0x56c49583bd06be 0x253478c8a8e83ef 0x107c40e83fd0072) (w 0x256c34e81771082 0x1cc03481f7083a 0x902034c15b1256 0x56c4958117053a)))) (q (q (q (w 0x1f82039c0391546 0x9f42da41f78646 0x218c6bf88cc841b 0x5dc0b881f71082) (w 0x56c495811700e6 0x179403480391546 0x1ce34e8695133a 0xb8c0758bf5174d)) (q (w 0x5e42c08841103a 0x9a40ad892b02ee 0x8b634a899d022e 0x31e478981551db9) (w 0x56c4958141025e 0x45c13480391546 0xe41de822c8073 0x2584034807312b6))) (q (q (w 0x1a62fb8bf28073 0x1ce1ae85db1369 0x175c422862f0dd1 0x210c41788390072) (w 0x129425484810c9a 0x174c16c41179076 0x45c41f8b1907c2 0x129441c882f161e)) (q (w 0x18bc79f41178c9e 0x21144f28afe82ab 0x1204374862d0c5e 0x20fc41c882f0952) (w 0x20ec32680391086 0x7942d0415b8c9e 0x1d2c35a822d8b7e 0x18c4568876f06de))))) (q (q (q (q (w 0x2d5c58482a317b2 0x20ac4f18a6f0dd2 0x193401c853702b6 0x209441f869d0af2) (w 0xf242408837105a 0x20f441c882f161e 0x210c327883b022e 0x193c0398b0e822f)) (q (w 0x20bc25281171632 0x30d441440739072 0x2aa20adc24d04d2 0x56c1a18605060e) (w 0x19840bc85771002 0x26243ed87eb0596 0x193c41d84810d7e 0x20bc25281171632))) (q (q (w 0x1cc42286971072 0x193401c41179086 0x45c120c62f02b7 0x1ce4218073108a) (w 0x1ab208bc2411085 0x1c3c12781eb1982 0x20b44128083140a 0x20a40bc8801106e)) (q (w 0x211434b8695133a 0xb3c169883b107a 0x127c0b042d99086 0x170c03b86ad031e) (w 0x378c33c88231996 0xc1c18e8321030e 0x309416c8a2104d2 0x209416582d3059e)))) (q (w 0x45c41c8837105a 0x1afc3f58695133a 0x210c41e88450d2e 0x378c66f83e285b3) (w 0x33b84d2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,107212048482320),(14,1425454),(18,10847144907794660253719),(21,1042366670682198599163999010823),(25,1058448728514551943),(27,8892371099301103132841),(28,1982578),(32,1080943084063948881),(33,1010262439420710375717817466898),(35,1753174),(36,4888635183947949998675866315522182),(38,9335151511563211866289),(39,309515236545801054768156917789),(47,126033247002113479417102347),(49,96768768655499),(52,8892398124748231794858),(53,128657894252640),(54,16616688715103144019930474951534026758),(55,1085470876437438617),(57,1013429227599626264),(58,130302598029450),(60,576514084791599121),(62,16443408563),(74,11678122127),(75,14362542231),(80,82215848109282772222312456),(81,120409074057373),(84,1139540460647653546),(86,6493907013966452818001),(88,132503299317935),(89,10552798666439797186579),(92,1139543212312363181),(94,576523978181787674),(97,127242468005662085500534803),(100,103366643605651),(101,14020088509751603503133),(103,316942876781625930257130602525),(107,25577393810344079191474197003519500690074068238353),(108,85836869512945915763302412),(115,544988887400505424),(118,623986463087249807528184995854),(123,114852565094406983399596124),(127,8560329705973458714759),(128,64987511238522682488291475),(129,183632065593358),(130,1062978719844090060),(131,1026919683100868776),(132,117658147283078),(139,968357491157934104),(142,8892357580805304238225),(143,916151800327122249307646722098),(151,1139543212648169648),(152,1825580289944514897476308764278790),(153,83572547854352),(155,3800254485006878162958),(160,9335137998015013806255),(161,119859250954395),(162,107214867234971),(167,8855288438526039097456),(169,921139219441970303187357696050),(170,4612231017211802509372),(173,1761394),(178,70370489188366),(179,7584096344),(190,80273610948643),(195,8412526042313250930856),(196,873792345753075846),(197,873796743799586950),(198,124804368777350),(199,14905419600110310195234),(200,873791246241448070),(207,8412526041763293757582),(210,1139543212648063082),(214,1032518465439183130984138104858),(215,1139534415481233562),(216,10847144907794660253702),(220,95668787273862),(221,126455112851590),(227,702630269064978460),(228,133055068405939),(231,8634125667475641458857),(232,68915671633582329186009230),(233,1585329197751697425),(237,123314123386405015691821122),(247,163425616307353245215308726278),(248,10994736874783114616842),(249,10994736881380184383498),(251,9335142501614641176751),(252,563013179299569689),(256,1058470171944280203),(257,1058470170803527819),(258,8707921672960638042284),(259,1053937981860438154),(260,1053944578930204810),(261,1053944579064422538),(262,1058448728514576435),(268,9335137998015148032176),(272,139104530227387),(275,1139534415212716205),(277,1819518574713471015),(278,13355951674954057474093),(287,4766938248330156740082952647827598),(288,118205889585269),(300,1139543762470928569),(312,8154447280511064170674),(315,15906463915),(325,11289920815357093109778),(329,103916332540050),(330,133053390684339),(331,133052988022930),(334,9298240006267967332527),(336,270908146740281344097336323645859752025176091763425298),(343,139102986379445),(346,4722848424660730306640),(347,1139531664621772981),(350,1053969871657287846),(363,2454419176951112886146214660423705),(364,41875570507364789971231113420447621144),(370,199027308986435),(373,555396320233986056471815510634630354583562),(391,85770565034012),(395,9335034402026827432092),(405,9335142492817742848157),(411,157234122432529),(412,9335137998015349260457),(413,9298244509318241443992),(426,14794739153262386675778),(446,139104530170037),(448,576522881622990865),(449,117661167575174),(450,126457260597382),(451,891425031574052344718489354278),(452,21269980674613375845249318367881609230),(461,7416487435122425118868),(462,132506990485703),(463,13355960682153648021546),(464,1657386792259428400),(466,131957033476281),(467,626467785988668796628127727752),(469,93468018663463),(474,576511335945879578),(477,139104060121269),(480,119860459298954),(481,128656552321162),(482,1035924682728341550),(483,170430141186086),(487,307042983687451524422865059874),(488,9335137971074227364009),(491,68725987041360),(493,1062978719844090065),(497,9298244509318241452204),(498,562982392370012174),(499,1053962721878720659),(500,72846414716917036459466843),(501,183624683593798),(515,1139544312226742453),(518,1080966175620341787),(519,1139543759182569645),(520,122407908650548009959440401),(522,626470506182456906985476997296),(525,8633913992795529773222),(528,1085494517279621265),(531,626470808745939689869910900880),(533,2515266406971510306941989988876316),(537,104584702257691367991099411),(540,12470404365078758055954),(541,1139544862452310194),(542,12470512453668838203410),(544,16174686254),(548,576520133112717354),(549,73148646149317537614151818),(550,1089990970819895442),(558,16617236399593237087901235419493253126),(560,12765561280206010277917),(563,72846340947973834647601346),(568,582618912305818492874783280960772403552282),(570,896373164769245056595105497114),(574,581900735537872508563819724994),(577,68725986951197),(578,1139543212648169641),(582,6309146801864008130574),(586,76473487395749536770449580),(587,183628039012422),(589,623994626214584608231733461167),(592,1139540462392533173),(593,132506722246801),(595,8412692696941886718105),(598,3481903),(600,8117553796211801292946),(601,121510599245976),(602,71637156810886830148354200),(603,1094478076094660755),(605,277330306866150144393750085666),(606,67707889642689263953772560),(610,414381199000289294),(612,70374851690515),(613,76473524266702093262626986),(614,7895891089861858680847),(627,2176931999321182937105),(628,199566729756686),(629,4722929496052166516823),(631,34759975017706603835490326),(639,2150183023526277184971203076702218),(643,8412701696994047139994),(644,1139543762806726861),(645,9298240006267967611082),(648,14362140743),(651,9335115465721481019580),(652,132506990485680),(657,132498466873425),(661,1094507216441311400),(668,194620672491619),(669,1026924631440089256),(670,194621209395299),(671,1012735900393173226457181380626),(672,9003105586046356021395),(673,1859799),(674,16242262243),(685,626471110239497791938560762010),(694,58639396293446864416669830),(697,70126184012814280738275495),(701,13577312604388663763017),(703,4103505916690493054526937070523963172245274690),(707,13282160193960348811304),(708,492747810991224017340240771176099479879714),(709,73148683038287243408384145),(713,131957033582769),(715,1080992017096761486),(723,8043627195683057139855),(726,1080966171660525626),(730,1058448728716075162),(736,1103515515208163498),(738,133053592002706),(741,1089973925570625682),(742,708166386865478340437516607502),(743,76473487395749536770498732),(748,564559297458018821956389093522),(751,1080994218401956012),(752,1135037413930541228),(753,1135039063399170220),(765,1139545411335930037),(774,9335137971623983227054),(780,73450582456313818746601626),(782,74055672631994579234283722),(783,193528878473313),(784,8929215044004330766538),(788,623995230898868868974619549850),(793,1085489020795371696),(794,576517383058546710),(796,13724936101522781667380),(797,15053101676479338151988),(801,119860794843279),(802,134706416484532),(803,1135041812513849524),(804,1022415533516382378),(812,216198623187378193),(815,626470808745773039090908127403),(822,25943092630849457471620001501736549265350976479238),(823,1425423),(829,70375254458385),(832,563016481593196636),(835,134706416558269),(841,1010265462251925879490217705538),(842,3539072),(845,117578587792402862385053713),(848,76170997623352613364146330),(849,14757976291497346990176),(850,14351864145614343323654),(851,47834259308558),(852,14499438098204019736582),(853,211692274780913678),(854,14315123789751604543522),(855,2312442300355490579888528234397714),(856,14942159955973048975366),(857,15089733908562725388294),(858,15089887040847405711394),(859,3837386685927330725902),(860,3481969),(861,3514655),(862,3547451),(863,3383424),(864,72846193360510446223368386),(865,8892357563211104788655),(866,14647165183078376472610),(867,3481873),(868,3514641),(869,576519582752784426),(870,14794739135668052885538),(874,3449113),(875,3514649),(876,3547417),(877,188022327369750),(878,3416349),(879,70730204065627242857185294),(880,3383583),(884,544999334170386520),(885,129758143275051),(886,1558304301117038618),(887,76170997641389552667320462),(888,2535600816102142132265419658395682),(889,9298240006267967209642),(890,9335137998013403193519),(891,102816283992216),(897,1010267275345448851108805279782),(899,15090724718074006839310),(900,7464798320402929373157861349523473),(903,576517380306714638),(905,316946806048744545341571121166),(907,3186995),(909,282270278373146871828672757766),(910,1139531664621740208),(912,1844890605994411081750),(914,3547447),(916,1396182408294162473),(917,2213875024314650247182),(921,1693419988130209817),(924,596756016009261034817843495081),(925,1053900593431257113),(926,80273610948709),(927,14942313105852063088706),(928,11585037213481465954351),(929,1035908187906162790),(931,1080944184179867760),(932,810742502202245148),(933,15052993570294320398402),(934,8633923006042299809964),(935,73753441181594520896553131),(936,13355929156955450859567),(937,15369773080),(938,8080619730581785804814),(939,8634112177563386011744),(940,15975673094831216148526),(941,1558296054712582203),(943,3187027),(945,80273610948728),(947,2515308503280075497729613917339700),(949,1080983769819512859),(951,13208413754460270772294),(953,66194370797589734380724246),(954,130307833176253),(955,19193847834),(957,3514715),(959,1085496717980950733),(961,1053922586415644778),(963,846816878641549360890871201808),(964,2892057),(966,15705358563),(968,12618090917005437362198),(969,131956428898385),(972,40686628061198),(973,599233709661082659456545456166),(977,129205167038618),(980,2973999),(981,67705454285135574838468646),(982,3948044635120968810538),(985,1058448728514674830),(986,199018853261347),(987,916151799441246122774821748752),(988,130307833077937),(990,66526963793945),(992,1139513522478481561),(993,193521630584924),(994,810742502202212376),(995,4464634536726975143992),(996,287236849531992808751834193962),(997,3449203),(999,35063091961364546388115530),(1003,1080943082922696719),(1004,68725987041368),(1007,15089733922307694616582),(1008,76473487373227140587151535),(1010,13872496542763753201720),(1011,70730425570638329293258766),(1012,121504625598552),(1015,4868134863950022955201193249554446),(1016,66523607908377),(1017,576493741612023834),(1018,2028456387322249135360833805762570),(1020,19193348113),(1021,576509136654090262),(1022,76171219020333936411238600),(1023,14942272563556993163270),(1026,8634085135078860529707),(1027,102816485294234),(1040,4908897787115657153045541969133615),(1043,133603213615258),(1060,576519582350270546),(1061,1139540463198052540),(1063,199027308847139),(1065,123154967044112),(1066,1288149352678916118),(1076,13651153631026661310546),(1077,10589007621191241433136),(1079,837749804301860922),(1081,132505983885488),(1082,68915671633577930871070874),(1085,981864992377716826),(1087,1008886590141939808),(1089,1139522318705795242),(1091,9335034388832083738770),(1093,19193520153),(1095,563012083009585200),(1097,576519582283071502),(1099,4722911482202070597657),(1101,1135006073687965820),(1104,120409073991837),(1105,1080962878159519873),(1106,1049465718582927530),(1107,851283145454321793),(1108,1139540462862295197),(1109,1040428282691068039),(1110,1139543762806735053),(1111,1085463728873414798),(1112,1135006073687965825),(1114,1058449279075868826),(1115,72844680506794728377090201),(1118,1008923976758140986),(1136,12507189738243388162054),(1149,94011465785370),(1150,103372086783084846572830808),(1151,66195846811884692344004763),(1153,1139543759182471338),(1158,138553095888986),(1187,9298248983227028275317),(1203,12987084355170791555159),(1204,130304208887976),(1205,10402922513),(1206,73148646153823890047664332),(1207,1035951067181686880),(1208,1080947482043359324),(1209,157236270161942),(1210,3449209),(1211,1008908577555570715),(1212,316947410253454002462005059606),(1213,1085495067505189009),(1214,986403780672577675),(1215,1035947773545725979),(1216,2892063),(1217,9664659471),(1218,1697920285397155862),(1219,3514711),(1221,4746653345615100967226193844813838),(1222,70375254458448),(1223,8855473062466563088465),(1224,3481959),(1225,4722884455657577693222),(1226,76473487400253688167137481),(1227,1585335794821431325),(1229,139102986346675),(1230,3547423),(1231,1360143715536330794),(1233,3506304),(1235,1585335794821455960),(1236,96768164479022),(1237,15839617219),(1238,12987084350772745011217),(1239,1288149352678916110),(1240,1139543759182487725),(1241,8965991420966902775942),(1242,1085497268005109960),(1243,8892375605098747134086),(1245,20334198798),(1246,19193339918),(1247,139104596893867),(1248,76473450479742294387392700),(1249,1139543212648317130),(1250,19193315345),(1251,963850593868234838),(1252,3514721),(1253,3481935),(1254,3514703),(1255,1508731716511252494),(1256,3449143),(1257,1896081966126800918),(1258,1292603468309823568),(1259,38689205310399632647012378),(1260,93702893078760104319565851),(1261,3416379),(1262,68727060832285),(1263,1134987379708313724),(1264,594245071879327059109264850984),(1265,3440768),(1266,9335079445721964413122),(1267,14765744323),(1268,124825907931286051821649942),(1269,38690090862208706440118294),(1270,216198623455813649),(1271,157783676993558),(1272,16980418780),(1273,3449175),(1274,2810143),(1275,48384350666778),(1276,133603213615274),(1277,120960977551507),(1278,1135026960918650973),(1279,2547999),(1280,157783274340374),(1281,576493741612089370),(1282,576517380373864462),(1283,3547439),(1284,626471111014333120970506125481),(1285,9335079443522806939842),(1286,3416445),(1287,626470506330017341628304867497),(1288,842274846687830140),(1289,14315123807345938333762),(1290,2170465435547780508135207559380998),(1291,16980418748),(1292,139100771729562),(1293,66523809136665),(1294,1058448728581857446),(1295,9335137998014946844841),(1296,132503769120943),(1297,262473513392659557448776220682),(1298,2213875028713502097430),(1299,1094504467595583658),(1300,563013732679901276),(1301,2596457944502815885657300934148130),(1302,3416411),(1303,284754017687192385712879280150),(1304,16913268865),(1305,22482182158),(1306,43985162911761),(1307,16107962497),(1308,68725987016733),(1311,1085463728604979342),(1312,626466576730740223132629073934),(1313,1008926173768187931),(1314,126458870636646),(1315,842269899086766219),(1316,216198623455789070),(1317,216198623187353614),(1318,1085497268004847784),(1319,1035930179346415643),(1320,8590147598),(1321,8590114830),(1322,132505715417264),(1323,86749061669523914779918350),(1324,1135030266030686301),(1325,94909975052706117684494383),(1326,12416557208),(1327,544997684231733304),(1328,972895727079022663),(1329,35063091929836598136889370),(1330,132502963200105),(1331,76171219020309195453202601),(1332,118761685803158),(1333,1035947767102824487),(1334,103366642786347),(1335,576527279736946744),(1336,1135037413930401964),(1338,102816753819802),(1339,2066260542078180442126),(1340,7017998479299053705291418459914246),(1341,247607957310045204831870730246),(1342,2028404384168011861222355525255174),(1343,1026922431410020487),(1344,113643749955256794804297784),(1345,56630687973393),(1346,3416435),(1347,576527280542253081),(1348,9003105611336935686322),(1349,38690090848697359882567705),(1350,8053899350),(1351,8053997654),(1352,188023401275474),(1353,132506722107567),(1354,13651153631026661179442),(1356,8633913992245169733770),(1357,139100771664026),(1358,32340979549720044529565710),(1359,9298244482926741102748),(1360,1053944579064004651),(1361,16242229475),(1362,270248416054059022),(1363,129207784136843),(1365,1008924522420543584),(1366,8892393616199057277072),(1367,8670987648018593210537),(1369,1139543212648317098),(1370,1585399018283606108),(1371,1058448728581857422),(1372,8929206019209936732295),(1373,47832514314266),(1374,2213875032012842385434),(1375,1139544862318485724),(1376,1666395090623021115),(1377,76472970792326687528386754),(1378,131951060066320),(1379,138548129832976),(1380,139104060407965),(1381,6789090952341407989849),(1382,139100838338653),(1383,990912328639144083),(1384,3481963),(1385,132502896558222),(1386,139104060407989),(1387,842269349196808334),(1388,1058448728514699406),(1389,1089974476467503274),(1390,1414193508939948058),(1391,19194306647),(1392,3416427),(1393,34760602292582298973306927),(1394,810742502202146831),(1395,1103514963975757970),(1396,139104060407995),(1397,788222854663643278),(1398,65977879126102),(1399,138550948405306),(1400,2150098843603310626698781677142022),(1401,1085497268072218825),(1402,1139513522142937256),(1404,508932599234871313),(1405,14698438810),(1406,576524531696156754),(1407,139104597278907),(1408,911200341589544677946864574544),(1409,14020088508102268911676),(1410,70375254491216),(1411,131951865372700),(1412,3449191),(1413,8412728729038447247554),(1414,981886983817371675),(1415,8412728726839155589314),(1416,113643749955257344492765209),(1417,1058442130840731787),(1418,131953878638650),(1419,10589223795069578067990),(1420,8892357587952331268290),(1421,102815948423322),(1423,1751936541212729354),(1424,1139544861244612796),(1425,120410617782426),(1426,157236001456153),(1427,1103511113872875695),(1428,563016481593032760),(1429,70375254491224),(1430,916142128071627735384957280306),(1431,120960976576539),(1432,2028466291749516060052333485178886),(1433,8043483010668542902286),(1434,569508638877955760931893379114),(1435,9335079442970366541992),(1436,20871036942),(1437,30789681201166),(1438,121509659238538),(1439,8670992143371883397274),(1440,132506990739625),(1441,13356005721448725102683),(1442,414381198463688726),(1443,1612345848116207663),(1444,132502963167313),(1445,1558304301117038621),(1446,134702725243050),(1447,4722803380417380696078),(1448,157234122432534),(1449,8590319642),(1450,70372502683670),(1451,3473536),(1452,2744448),(1453,8590147606),(1455,30789681233942),(1456,132506722107537),(1457,8590114833),(1458,66196437098682903925309578),(1459,23018520590),(1460,4243161012903637884942),(1461,4722803380417380696086),(1462,1657386792527921249),(1463,193522167455817),(1464,76171182131347188388020378),(1465,188022327492678),(1466,3408000),(1467,76473450479740095230066868),(1468,119856968712215),(1469,1008889888005423154),(1470,1892438),(1471,563016481593065532),(1472,576529479565672540),(1473,576527278595784729),(1474,70374650470470),(1475,846775697804689560),(1476,1008889888005423130),(1477,554663028300202893545627140121),(1478,576493191252230170),(1479,414381199000289302),(1480,534850550051423518200377278598),(1481,8671005639326553186472),(1482,8154375214670621786268),(1483,30225580726323877744304167),(1484,211692274780938254),(1485,12617908281),(1486,262474119626695491017844785186),(1487,7158129430352400441490),(1488,544983389170769934),(1489,70374851321870),(1490,4237315833064222388369022851401518292576829506),(1491,19193348121),(1492,1630361895557619754),(1493,8590147601),(1494,30788875927577),(1495,579393721486876025016562384936),(1496,120960976511003),(1497,8412701700842472407194),(1498,102815746990234),(1499,1558314196654506013),(1500,1139543212648267957),(1501,14020088512500852293692),(1503,9335137998015014084826),(1505,139104463233197),(1506,9866182799),(1507,8670987639222433071242),(1508,8855450562615200546984),(1509,1540284404713799705),(1510,128651518361697),(1511,1008927827197239452),(1512,76171182126842491328790570),(1514,1612355193965133865),(1515,113643749955257345633574951),(1517,19193847822),(1518,282270278373169389826809610246),(1519,157236270391355),(1520,132506990731433),(1521,1094477525197996179),(1522,3394610782212584554510),(1523,5132053817309495511269981197672624),(1524,76473487395749536770457772),(1525,12618090910408166268950),(1526,27808651491857247890653210),(1527,8670987648018593210506),(1528,1504261105521393678),(1529,1049465168827113642),(1531,103366643761299),(1532,626470506403772729495510007822),(1533,157236269916174),(1534,30789681225742),(1535,16443400372),(1536,76472970792326687394119834),(1537,4125806661722910743014263376384913609589063714),(1538,134706416214162),(1539,1089973925906169995),(1540,1950085030084952078),(1541,1008921229120831632),(1542,873796744135131270),(1543,15235178663),(1544,626470506219350394582536347824),(1545,1135039063399309484),(1546,32644945066125572801159182),(1547,32644945066119525420056590),(1548,76473450484228299546919088),(1549,6936818041063719772284),(1550,576524531696025650),(1551,576487143736950822),(1552,1396179110363332646),(1553,29922832695026112912244742),(1554,132503702012077),(1557,8929210537655118545042),(1558,1035951066040360999),(1559,1414199006430928938),(1560,129207784546474),(1561,1504258906229702670),(1563,8590319638),(1564,12323433926726932578318),(1565,188022394642514),(1566,1080966175620202523),(1567,3984978658962830868494),(1568,9335137998562622144688),(1569,47832514314254),(1570,13577366650333239771216),(1571,1504264404458881038),(1574,1288152648394735638),(1575,1026919682966675591),(1576,68915929865480813361356946),(1577,837768498281513018),(1578,7158183480145401471146),(1579,7158183480145401471149),(1580,133055739748507),(1581,1139543762470928564),(1582,986399381686542483),(1583,102816753819818),(1584,101716571013289),(1586,1053962723422060682),(1587,8634062613231090950282),(1589,1139539913509036205),(1590,1085496718249033901),(1591,123159598211216),(1592,702645111263797276),(1593,981868288160776281),(1594,72846340947976033335263408),(1595,1058470170803470504),(1596,1139543212648366256),(1597,126456253702278),(1598,118209983070266),(1599,1504261105521393734),(1600,8634062633022300250250),(1601,106394770266968808303362145),(1602,8929070911222122234002),(1603,1135026963334570077),(1604,9335151511563211866284),(1605,626471413208682846405227020459),(1606,1058470170803527855),(1607,127001311273043),(1608,1139542662825058485),(1609,623994626140594960057253593254),(1610,792729753027223687),(1611,788223404620783751),(1612,96768768532615),(1613,1053944579802652841),(1614,1288113612510421009),(1615,139100771778736),(1616,96768768688143),(1617,38690090862214756103282713),(1618,9335115469020821160116),(1619,1026919682631098536),(1620,72846193360509896266252482),(1621,1139544862318485692),(1622,121510666264719),(1623,1139534415615557660),(1624,119859250954267),(1625,15772459210),(1626,963872585039945786),(1627,131957033410728),(1628,5608467799828595417175),(1629,9335137995814782705837),(1630,123159664853081),(1631,1053963273782313164),(1633,126458133012614),(1634,139100570378413),(1635,123709554401361),(1636,79172890648591),(1637,128104850071694),(1638,70730536080009972552138919),(1640,157233317101590),(1641,19193520150),(1642,626470808782806145974608036021),(1643,103365905555623),(1645,702645112874147868),(1646,13208386729564038815782),(1647,103365905588376),(1648,1135026965348057115),(1649,9297861653864911741016),(1650,8744810635517526139046),(1651,130305752514731),(1652,76171219020333934464827560),(1653,96768767614991),(1654,129205704024239),(1655,626468692683033506501638095042),(1656,16175112368),(1658,6494042135149681918086),(1659,8634112156672665083962),(1660,1135033558256984169),(1662,1026919682966675598),(1663,98967590600824),(1664,11142315362309506465839),(1666,3948013103322346209294),(1667,1008927822968979600),(1668,8412566580757278351528),(1669,1139540463198101691),(1670,1139543212648267963),(1671,1139540463198101692),(1672,1062978719843836079),(1673,124806650757288),(1674,136128400686889749762659555718424179056646),(1675,102816686661805),(1676,9298249016208954138736),(1677,129207046324394),(1678,71032730812568866141847708),(1679,282272998751415932072799461382),(1681,8670843516337842946223),(1682,3166841946425577600608726120151796729356886022),(1683,14905446625006609326090),(1684,990912328102273181),(1685,1058466323049701515),(1686,9335142488417951441051),(1687,103367622207080622914215958),(1688,601709890642776143012215996550),(1689,1504255606821888014),(1691,120410617364555),(1692,127005338452137),(1693,66195846802871445708161179),(1694,1612345298024849446),(1695,1058472918575866025),(1696,1396179110363332630),(1697,1139513522210095258),(1698,1053941280395296874),(1699,1139541005906608234),(1700,1085463728873611399),(1701,119857236893723),(1702,3039519),(1703,8486484121854260568154),(1704,139100771729578),(1705,139104597409979),(1706,8892141388229699272872),(1707,6369444191570174390306302847287346),(1708,14362542103),(1709,66526963794000),(1711,1008905284121591904),(1712,66526963761232),(1713,70729023428980979902242951),(1715,579425458483167335003517681831),(1717,1035911480333361175),(1718,810742502202146832),(1719,1035926881885814886),(1721,2951812344557387202574),(1722,1630433370859986986),(1723,126451890642983),(1725,183623408468015),(1726,170430141235238),(1727,157234122432537),(1728,14942159963120948363279),(1730,139104463184045),(1732,9335119933581074186256),(1733,1139544860841705629),(1734,26391433527318),(1736,792729753027199111),(1737,157233317101585),(1739,122408351372412926619615298),(1741,123315045737123898500644930),(1742,1139531116342124698),(1746,1094495670428459155),(1748,599233708111389552671066538156),(1750,1914089222441812010),(1755,70371898474513),(1756,563012083009732650),(1757,1085497267669303441),(1760,70375254491153),(1762,1080983767806246939),(1764,123314123386407213708361757),(1766,70374851567638),(1767,132506721788013),(1768,626470506071744914045481230512),(1769,1360181098864492558),(1770,576514084724908058),(1771,12765583798204147130397),(1772,576523978249035802),(1773,119857237680263),(1775,1103507265045233832),(1776,1080962878159519856),(1777,9298244509318241558704),(1778,9298212975316300472413),(1780,11437828105245613670422),(1784,13208386729564038815791),(1785,157234122432526),(1786,139103456174248),(1787,1139544862251368629),(1788,30789480005657),(1789,1080963428250927248),(1792,72542412068313880431288347),(1793,8670956114573656211590),(1794,139100771663923),(1796,139104395657389),(1797,981883686357368922),(1798,1139543212648358057),(1799,1080990361923018823),(1801,12987192454208312582236),(1802,69518621698681124309262435),(1803,1134990677303369817),(1804,12987642866949487001697),(1806,9298239962828600221777),(1807,131956764057681),(1809,1585399025598472284),(1810,8302007669518789459982),(1811,34759975017706603029930001),(1812,76473450479738993033724076),(1813,76473487400253688972263598),(1818,1135039612953878697),(1819,8855504605810728960144),(1823,216198623455821838),(1824,102816686710960),(1827,123155570753564),(1828,86446682568592477694132326),(1829,1139534415481233517),(1831,103916399558776),(1833,12322934004626560786446),(1834,188030850195478),(1836,11879653422),(1838,132503769120814),(1839,8855473062466562695215),(1841,1008892088639234076),(1842,1288161444487888922),(1843,1288161449924313200),(1845,10402922518),(1846,626470506330030859573341421744),(1847,1080987070233444441),(1848,8633913992243559088167),(1849,96768768434215),(1851,76473450479738993235148974),(1852,76473450416684750496833712),(1853,16175112400),(1854,990912328974688403),(1855,1085492866602901675),(1857,1094503367077224661),(1858,9335137998015014060236),(1859,16913399937),(1860,72846414644858892733243558),(1862,981863892194385942),(1863,131956831428710),(1864,414381199000559638),(1866,1878059874660343834),(1867,1080983763846643793),(1868,30788875927574),(1869,1085494517279613073),(1870,1139543212648112304),(1871,1292565532004139034),(1872,131957099864170),(1873,131956026122330),(1874,1008905284121591937),(1875,1085490667579646081),(1877,123159933100122),(1878,1139543212446843053),(1879,157236269916185),(1880,1288115265536458843),(1882,8855473053671140745258),(1883,1035907082286850064),(1884,73450656103665879947215002),(1885,1085463728806281351),(1886,9298240005718076661856),(1887,101716906541213),(1888,7158178969948368552070),(1889,1080990361922691111),(1890,139100771532843),(1891,9335151511563211858072),(1895,96768432914478),(1896,29058850830),(1899,8560262142083443318919),(1901,1035924683063902376),(1905,183623811121199),(1907,216198623455789073),(1909,11142090152090762821673),(1910,157240564826126),(1911,6287794585089327899150326666977302),(1912,827035228849936520822332448782),(1915,4722848400468722704410),(1919,3210102802479558344718),(1921,12765664862997775466522),(1922,1053908291220725859),(1925,1089974476467544234),(1926,93469629595694),(1928,626470808524578760987141374156),(1929,1139543762806776013),(1930,1396179110363185174),(1931,1058448727910498350),(1933,9335137999114123043026),(1934,1044962122310148135),(1938,626470808782882726412008825053),(1939,599228872408111096901603049607),(1944,91818885767306),(1945,121510666264731),(1946,1932092074401251350),(1947,8590647322),(1948,1085494517749383337),(1949,106665178685613),(1951,563013732679901244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576592 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7433c8dcf0f89 0x9f437b874d060e 0xcec41481ab0586 0x1fac16c86630aee) (w 0x1a5435f87250fb6 0x45c41d88430d2e 0x17e462a4117908a 0x19e426e83070a66)) (q (w 0x1afc2dc87eb1702 0x150c01c8d110c5e 0x1cc41781ff0c9a 0x346a16cc8450d2e) (w 0x1c3c1fb81df0752 0xff421188010106 0x2d5c4e580730a66 0x180436083da86df))) (q (q (w 0x16c40ef899f049a 0xdbc26e86770b72 0x1a5435f8a070fd6 0x1a5c41788390a86) (w 0xb644148843108a 0x210c42282411086 0x200208bc83b022e 0x5c40bc8823066e)) (q (w 0x1a5c16cc695133a 0x45c4158843108a 0xcde5ac8c7e822f 0x2d2a08bc64f022d) (w 0x16e42cf87af0ef6 0x145441184dd073a 0xecc01c883b0a6e 0x2c644f28995107a)))) (q (q (q (w 0x32a428088330c9a 0x45c417883900e6 0x5e45e283aa86df 0x194c0ef89910aca) (w 0x1f3c3d688490ef2 0x14dc214844d0986 0x20021cec3b30072 0x1df44ce8179138a)) (q (w 0xe7423f80e51696 0x20ec4ca883d06de 0x20cc4f284dd1632 0x1454411864d0a02) (w 0x20bc41c80731952 0x20aa1b7c843022e 0x4b42dc88231152 0xecc7128c3f0236))) (q (q (w 0x20cc742883d0a6e 0xd8c3268aa30072 0x2004040883b07fa 0xdbc28785330846) (w 0x29021cec073022e 0x20e4040839d087e 0x20041fe835f105e 0xdbc28785330846)) (q (w 0x45e3278073022e 0x3da1b7c5371685 0x18421cecc45198e 0x2114763862d17ae) (w 0x26443e58cdd073a 0x278c3dd87db0fd6 0x20f429b86bf16ae 0x193401c869d00e6))))) (q (q (q (q (w 0x210c327883b0af2 0x33ba039c117107e 0x2e8c389883307fa 0x208c03f82570356) (w 0xc8c3f081711052 0x150c34e882f1072 0x193c41d85790c9a 0x1cc08b883f1086)) (q (w 0xa741c08828873b 0x150c41d8073073a 0x20fc421869d0c9e 0x1ce0bc8801022e) (w 0x1a7403982d91055 0xb664218117107e 0x355a1c0c5b90ea1 0xe7614387250d7a))) (q (q (w 0x1a321d5c64b0071 0x1de41838ad10702 0x7a41d986ed17da 0x137c2708a128703) (w 0xef60f48a2a8763 0xa1c13f82850541 0x2d5c1de8a0715a2 0x1a7c42142a18d2a)) (q (w 0x2f45978c1c8793 0x1e1438443db850e 0x3b1411c43e18f76 0x107e6c9807f0226) (w 0x113641f869d1085 0xdc170445784d2 0x194420a8aff0566 0x1514421869d107e)))) (q (q (q (w 0xb6422b83431a46 0x20bc41c83c9106a 0x193c01b44578646 0x151420782e117d2) (w 0x20d41f68d5a806f 0x2bfc0b084dd082a 0x29d415981131d8e 0x168c29b883b006e)) (q (w 0x2d5c4ce8ad10b42 0x210c2dc81df0d2a 0x348c12c8f0b107a 0xc8c41788390686) (w 0xf82234c4570072 0x20d441f824d0d7e 0x99c400845700e6 0x147c0bd448784d2))) (q (q (w 0x169c607824a893f 0x127c41a8b2103ee 0x2c9c17e8aff02ae 0x99c19188b503fe) (w 0x127e12e826115ea 0x121c41884571e6d 0x13415682ff0226 0x98457a8269093e)) (q (w 0x115e234832304ba 0x5ec09c8bf90fcd 0x180c63a83fd0156 0x18f417081d90bfe) (w 0xd0c50b843b0566 0x315417d811300ee 0x2572234c3231a46 0x2c44496881f135a)))))) (q (q (q (q (q (w 0x1b944ba8a37197a 0x12d2243c6e10f0a 0x24a24fc5df06ba 0x5c424f8d0b1bb6) (w 0x31540fe82cb090e 0x11a4644863d0c5a 0xd0c79d80471a46 0x1dc089832302ba)) (q (w 0x28dc0b244879ab2 0x44c03b848702f2 0x592243cd5908d2 0x121c41f88430d3a) (w 0x19346ac811308d2 0x9f4621446980ee 0xd0c165864d008e 0x1dc2348a190646))) (q (q (w 0x2bd431f843a88d3 0x285c43a81cd05f6 0x11a412444878646 0xd0c79d8c55090e) (w 0x3cec50884698646 0x129619183430cd6 0x1b942af89750ccd 0x18b40ae89f71d32)) (q (w 0x192c21d807711ca 0xb2c24382fb0492 0x240078cb911ea 0x284441780f10026) (w 0x11c19183430cd6 0x41a254c113094a 0x12d617e8c6113f2 0x286403b827d17f9)))) (q (q (q (w 0x12d424384a90492 0x285c3358a11105e 0x129419183430596 0x44c13e8aba890f) (w 0x64c0fa8eb905fa 0x11c1a184870596 0x322a243c323142e 0x97457a89f90c7e)) (q (w 0xc8c243826904c2 0x2a9c59e8c8c890f 0x129657f8323116a 0x22d40308c0f1625) (w 0x12a619181ff05fa 0x1dda25ac481169d 0x28dc25a892910d6 0x14040bd87930222))) (q (q (w 0x1ecc03b802d1572 0x12a40c58033036e 0xaac67684a51546 0x44c0ab82fd17ee) (w 0x32242dc88b503fe 0xc8c0238d5315fe 0xd04133824d090e 0x6de134826115ea)) (q (w 0x11c252ca371e6d 0xc8c15682ff0226 0x98457a81b704d2 0x24744c187ee8953) (w 0x12d6023849112ae 0x2b14751808116d1 0x137425a803916b6 0x115c6ac8ae91a16))))) (q (q (q (q (w 0x12a428f8177093e 0x9a41338047090e 0xbfc0898641164e 0x98457a81b7055a) (w 0x4c44341b78646 0xc8c50b84151642 0x1a7c59544a995fe 0x23f225ac8f511b6)) (q (w 0x32f434f8b2513ea 0x108466a8b5b1716 0xe40238d5902f6 0x55c2548cbd096a) (w 0xacc0898aff09ba 0x115c01b80b114ea 0x7fc2e7866b1422 0x121c0db83431e16))) (q (q (w 0x26c424386510646 0xf2441a41b7890e 0xc8c0cc8c5a8793 0x2042210c9030446) (w 0x337a22bc91915f2 0x3a82243c323043a 0x57c5ad86e31d2a 0x2c6c08984dd1ab2)) (q (w 0x38dc66f44a9890e 0x150e0c9832315d2 0x12a44198a1b1239 0xbf413e8b1b0226) (w 0x5e42a18323090e 0x2e5426544a9836e 0x150c28081570952 0x121c58d82fd02f2)))) (q (q (q (w 0x12a621081b70646 0x5dc2548a5d1849 0x13743e3806a8953 0xbf40fd822315d2) (w 0xc8c0238abb04fa 0x310a0fdc2cb0952 0x13743e3881300fe 0x2864111827d15d2)) (q (w 0x11c0fd81131536 0x5cc0db801d0952 0x44c55d41fb8596 0x10ec4df827d1636) (w 0x108402381fb0c5a 0x192c6bb41fb8596 0x58c37289d11afa 0x7ec40f80fd00fe))) (q (q (w 0x7421080470596 0x12920fdc173036e 0x382410e8b1b0226 0x12a402381fb193e) (w 0x2cac5c1883483f7 0x1084595892c8843 0x150c26e8cbd146e 0x11c64f8e0904da)) (q (w 0xbf413e84a9036e 0xb8419181fb090e 0x7ee0cc819303f6 0x327a210cd591b19) (w 0xc8c56d8f0b1bf6 0x29245368b3a890f 0x3adc5458816894b 0x1fc400881f158a))))))) (q (q (q (q (q (q (w 0xb5441d44a98fae 0x292c2528d770356 0xb2c6be44cb8952 0x1b941a181ab13a2) (w 0x132c0b1824d1cbe 0x11c00e8d590952 0x37a2254c1b70646 0x1aac37281df13a2)) (q (w 0x234265c1ab02c6 0x32ac2fd8e7e8a87 0x9f43a682fd1cda 0x20ec03f82d517fa) (w 0x150c4a7881711ca 0x12a40fd8323142e 0x5e46ac81b7003a 0x18fc147843a8953))) (q (q (w 0x15c630d86508abf 0x160600e8a45186d 0x11e43b8899d1115 0x32f400e858106ea) (w 0x35640db80470952 0x12a42a1883a8953 0x35640db801d0646 0x125624a874c8953)) (q (w 0xaf22a1c69f0a51 0x1c8c4c3847906d6 0xce43a6827d058a 0x322430d85ce8673) (w 0xdac3fd45818e9a 0x3c2c12c85a90aea 0xce451b85810c96 0xd0c16581cd03b2)))) (q (q (q (w 0x220a2c0c32304e6 0x15ac2d745958b56 0x28643f48b368b4f 0x285c5ad81131486) (w 0xa3461545bd8646 0x7ec57a855f1432 0x28dc65e85bd1cd6 0x9c428d45bd83f6)) (q (w 0x1a3425083dd055a 0x9c6191859515d2 0xc8c2af84950b7a 0x32f46ac858115ea) (w 0x7ec02381b70952 0x1e12250c17902da 0x18341a1459593d2 0x160457a84a104f2))) (q (q (w 0x11c0bc8cbd1ab2 0x12a40fd81b70646 0x207c713891c8943 0x2fac03f8b668b03) (w 0x16022dec8331002 0x20842de8c370d3e 0x11c0bd801d0656 0xe465e84a1036e)) (q (w 0x73419c45818abe 0x9d42c783430596 0xc8c023858115ea 0x32f425481fb036e) (w 0x3c9468643399ab2 0x192c1918a170ba2 0x24722c0c4a90672 0x11ec21888330922))))) (q (q (q (q (w 0xbc024447988f2 0xbe29789e5074e 0xaf401780090371 0x3b443b8847906d6) (w 0x14046a985f7011a 0x327c59b82ad0966 0x285c02381950c1a 0xe46ac801d0942)) (q (w 0x1d3419c84a90c96 0xc8c0db81fb0b02 0x192c2c0874d1b52 0x12a40fd81b70646) (w 0x125432584a8805f 0x7ec0178323036e 0xdac5b384788093 0x75462d85a90aea))) (q (q (w 0xe46fd827b0396 0xd0c1658b3a8373 0xce624383230372 0x200c40f811b1435) (w 0x115c266807f0b7a 0x77c17d81af0672 0x1243258039090e 0x12a40fd804704fa)) (q (w 0x740b8802f0942 0x1e1a024cd59036e 0x2e3a0d7c4cd00fe 0x14cc218833989ba) (w 0xe940ec8cb708ae 0xb1c2d481a10aea 0x6e41a182cb04b2 0x128423c836b035e)))) (q (q (q (w 0x77c6ac801d005e 0x1d34325803905fa 0x274425481b703f6 0x44c3bb86e513e6) (w 0x11c191804905fe 0x19042d58620835f 0x14045908d0b084e 0xbf432581af0646)) (q (w 0x6dc19180490e9a 0xbc25084a903f6 0x28dc6db84bc8093 0x6dc017801d1ab2) (w 0x156a017c4a10092 0xbc19581390a1a 0xc8c250804902f6 0x1494334892c805f))) (q (q (w 0x15d44ba87850aee 0xdac37286e10342 0x1264fb87771d32 0x16ba0d7c9bb0475) (w 0x6ba0dcc5d104e2 0x93400e81a1011a 0x6dc0fd87c1193e 0x33520d7c113005e)) (q (w 0x15d41a68ddb01fe 0xe6c2338b9084b3 0x15d41a682590212 0x266c15580a90bee) (w 0x19440dc874d05f6 0x285c13a8af50abe 0x6bc0bb8c9f02d2 0x6dc19181fb0f82)))))) (q (q (q (q (q (w 0xe0c2ba4109805e 0x77c71f41b98ca2 0x16dc7018d1c84b3 0x74046825917ee) (w 0x15c464442598226 0x6e432582590e9a 0x64447d8bf68373 0xd5c1ae85df154e)) (q (w 0x934089801d0372 0x2bfa0dcc27b03aa 0x3fc5058ac315ce 0x141918a170ca2) (w 0x1a0c26940ff8012 0x16ac07f843b17fe 0x9ec0ea8dfb05f6 0x5cc0d781b91bb6))) (q (q (w 0x1f040848169193e 0xbc0db832303f6 0x186c5ca8afe81ff 0x3fc17e8adb0b6e) (w 0x6dc0848dfb02d2 0x7ec3e08173193e 0x125207fc02f0646 0x3fc3a68c890c36)) (q (w 0x4240db832303f6 0x33430d8c0481ff 0xf745e783688213 0x1d342d789ab099e) (w 0x2ba4346846b0212 0x5dc0b48a1701fe 0xbc0db832303f6 0x316c47d8b4c81ff)))) (q (q (q (w 0x327c126801d0d1a 0x6dc19181fb0f82 0x16a424341af805e 0x8842a281af0ba2) (w 0xbc0db817301fe 0x3f46c640ff8226 0x93454d81df003a 0xbc3e08c9f01fe)) (q (w 0xbe02381b703f6 0x744028ee710a5 0xb547778a1a81ff 0x4b450d41af8232) (w 0x3ac59c8d408373 0xa1c0dc41d5811a 0x75616a81d48373 0x3ac37289d1035d))) (q (q (w 0x24d40b8885f1afe 0x6be5e6892711ce 0x2a840d781771079 0x2f34493822f1192) (w 0x5dc50d883c835f 0x2a6c4ab827d0226 0x7ee5e689271aa2 0x8864ac869712ad)) (q (w 0x6be0ef81af03f6 0x231a0fdc22f1009 0x9660d580390c96 0x9c647c869711e9) (w 0x9ee0ce81971161 0x6a414482811429 0xcae16382c50346 0xe0e6ac80eb00e5))))) (q (q (q (q (w 0x3b1c6a881091535 0x77c51b81771d0e 0x4260d781e9162a 0x2744163832b04b1) (w 0x1fc16a81630dca 0x5e441588091542 0x230c45c81fb02ee 0x9660d781e9045e)) (q (w 0x38d46bb869712a1 0x354417e831f114e 0x2ff4163827d0356 0x274412c810903be) (w 0xcae03f81630dca 0x1c427c83730e7d 0x2a3c0a681511dfe 0x1abc05a81150182))) (q (q (w 0x253c1a182c9060e 0x33fc71a82751aee 0x7a40ef860713f2 0x1b944e886e30dba) (w 0x964612807f02c6 0x78c0c0818f0212 0x5c44328965035e 0x14dc1c340719462)) (q (w 0x2a32060cd77129e 0x35408a80c3086a 0x292c0d482bb142a 0x38d44538343049a) (w 0x1c401c80c10ab2 0x1794518817110ca 0x1fc0b186e51612 0x9641658c2505aa)))) (q (q (q (w 0xb3435a87a70212 0xcac16881af03c6 0x341c59b40718302 0x327c35182750a3e) (w 0x1c43358d511536 0x26c2f281df1286 0xb2c61282d50216 0xb34366810904b2)) (q (w 0xb440c081af03c6 0xd1c6bd40718656 0x30637389cb068a 0xb544a28e0517f9) (w 0x77c03889410d2e 0x96403f81630182 0x211434b884280e3 0x30e51881770183))) (q (q (w 0x2912039c17700e5 0x132c03980d58c9e 0x1c40618323005e 0x204a038c25900fe) (w 0x4cc40f81770d3e 0xb141658c9f04f2 0x44c0af86e513a2 0x42e6a88a9b04fa)) (q (w 0x42412c80711462 0x5e4563411583be 0x964038810b022a 0x12a038c10903be) (w 0x11fc088839b0062 0x120425a84a68063 0x55c2ed817b0062 0x34b405482ab09ba)))))))) (q (q (q (q (q (q (q (w 0x9e43268af5166e 0x35446128c9f04ea 0x12e1918a171536 0x23416189ff02c1) (w 0x3c2c3258a450356 0x9f4089804b0596 0x28c41918d511536 0x11c07580e500e6)) (q (w 0x77c084807101fa 0x7ec0bb882a8097 0x7a403880eb0096 0x2f34493404b835e) (w 0xe429b8a4480e3 0x16e4326864f0b42 0x8dc3858ae10d1a 0x6ac06a40a9849a))) (q (q (w 0x12c0388a310152 0x3f402340a9855a 0x9d41378ea50152 0xbc11780fe8153) (w 0x2a45188279049a 0x1c840d58a450c9e 0x93413e804b0152 0x38fc1c18cb08153)) (q (w 0x5c40bb824d1492 0x377a06ac08d1642 0x12c06a40ff8aae 0x9d413780ff0152) (w 0x30c4f68ac68153 0x12c13c80a901ab 0x3ac16c40a9849a 0x42e0bc8dfa8213)))) (q (q (q (w 0x5e458384e71589 0x12c58a811182e2 0x2b1208ac0a9049a 0x5dc0bc83831dce) (w 0x2a40258115049a 0x36a2054c0a9146e 0x4561538295081e 0x1934023808d1885)) (q (w 0xb2c13e822f022a 0x2ff208ac0a90686 0x5e456380c300fe 0xd0c1658a31029b) (w 0x2a613e81150152 0x289208acb331629 0x11c74780fd0356 0x19343258b15081a))) (q (q (w 0x9f41918335052a 0x2a474382a9060e 0x6be0bb85cc82a3 0xc7c114852b0529) (w 0x54405482a91162 0x1fc6bb86aa83f7 0x30c56380eb05aa 0x9f40258179029a)) (q (w 0x7ee0a881fb1c6a 0x7ec11282751161 0x7ee0a880a90552 0x314c3a484e71029) (w 0x93413a82790022 0x96628084d4846f 0x2fc2195c1791005 0x1b9c46488bf1396))))) (q (q (q (q (w 0x12bc58785cd1666 0x2c644f2863d08da 0x107420c83fd0096 0x4dc59a43738846) (w 0x19340bb80471ab2 0xc1c13e83731e72 0x41c12c80c50026 0xcd4066823719e2)) (q (w 0xa5414980d10096 0x7ec19981510646 0x2aea062c0a90552 0x5dc02381790266) (w 0x32c4062807f0c9a 0xa5406680d104b2 0x7ec19183350526 0x31605482a904fa))) (q (q (w 0x4de460869f119d 0x1aec3268bdb008d 0xc1c02582ed0e62 0xa5409b827d0152) (w 0x31405482a90646 0x2a60628a31011a 0x2e62062c30f10cd 0x30c56381ab00fe)) (q (w 0x253a0fdc04b02a3 0x38d411bc9510d2e 0x1caa149c31f114e 0xc3e03f811901d6) (w 0x1a5c0b880c310ca 0x2bbc56383070096 0xdce51881fb0526 0x5c4061830f10cd)))) (q (q (q (w 0xe0e03f8aa4861f 0x2b1c1b9830f15dd 0x28c402581fb0526 0x7ee5188179060e) (w 0x38d40bc8151046d 0x2562149ca310096 0xa1c34b89450b12 0x60c0258aef14b6)) (q (w 0x8bc2dc874d061f 0x276c129824f0152 0x3ac0b186e315c2 0x1a5c1e7437380fe) (w 0xfdc3a68a5b061e 0x272c1b9860107fa 0x1b8c37389db15c2 0x1fc075818302c6))) (q (q (w 0x93c129814d0532 0x2974563815105c2 0x5e406180d50596 0x8bc1a1817702e2) (w 0x28c42f280a90096 0x11a061c29303f6 0x3ac41541518c9a 0x9e412680d483f7)) (q (w 0xe2061c04b0186 0x1904347429382a2 0x176c7528369065e 0x3a92187c9f10bba) (w 0x38221b9cbe115aa 0xe6e0cc81931d7e 0x57a1b9c30f06e5 0x1a7c47a43a5962e)))))) (q (q (q (q (q (w 0xc8c3a643a791b6 0xccc1978ea4879f 0x106637b874c881f 0xba21dcbc30e99) (w 0xe9c62044578c9a 0x2a7223cc27508cf 0x121e0d58287011a 0xff4023808d0d6d)) (q (w 0x2d04300864d0aee 0x6ac13a84870072 0x4dc1838be1148a 0x30c03884790646) (w 0x2d1c5a48c3288f3 0x2c244e6864d008e 0x23411e870d0e22 0x121e0d582750096))) (q (q (w 0x121e243864b1489 0xfe224ac4e90b45 0xff40468a9d1e3a 0x14dc522858f1e72) (w 0x1cbc4e58ad10b42 0xc8c09b828705da 0xaf2250c275060e 0x3bb426c44a799ae)) (q (w 0x26741e4846501d6 0x14143ae81730d1e 0xdac60883f918de 0x1682254c275032e) (w 0x6ac29b823d0f52 0xecc2548eaa895f 0x129c1fe84950752 0x12bc522858f1e72)))) (q (q (q (w 0xe42a284a1011a 0x9d423c85b9090e 0x11e606180710096 0xe9c28b8a0b061d) (w 0x29da243c40f142e 0xd0c09b82cb050e 0xaf432781a1005e 0xe6420784af148a)) (q (w 0x12541d98eab090e 0x11e4038804b07fa 0x273c61944a18186 0x11c3258a450356) (w 0x1ee425080390c9a 0x4da250c04b07fa 0xbc0d080fd1e2a 0x29143278575008e))) (q (q (w 0x274401c8545095e 0x8e4752870d0c7e 0x1a34620824d04de 0xe6420783a70942) (w 0x12541d98eab090e 0x11e4038804b07fa 0x3aac24383a30186 0x12c1fe84950766)) (q (w 0xe66061847900e2 0x18fc315842916e5 0x2d1c2bb8ead1d4a 0x2c24326804706ea) (w 0x8f401c870d13e6 0x1e3452281ab095e 0x11e403880a90096 0x17321d1c3990186))))) (q (q (q (q (w 0x30ac06382b905ba 0x1434179811309b6 0x25b401c82870d06 0x3aac017864b026e) (w 0x168c1d483b30c9e 0x1c444ed8ae10d76 0x3a9412682390e16 0x2bcc2c6860316c2)) (q (w 0x12c1ae835f1976 0x11e420780710152 0x31e1d183990186 0x11c26e84310985) (w 0x934300864f061e 0x1ebc503877b0472 0xe9c1d985a30f62 0x282c5e18372861f))) (q (q (w 0x12c303830f1d56 0x11e406183a700e2 0xe641d18e7b018e 0x130a063c3a30756) (w 0xe434884dd191e 0x101c66a8eab0766 0x3a940388af3074e 0x4da187c40f04de)) (q (w 0x1a34316874d0f92 0x8bc1878a450a6e 0x1c2c51680710152 0xe4025824d0472) (w 0x16e41378ea5080e 0x11e4207808d018e 0x1d3409b430f8186 0x1a343168611050e)))) (q (q (q (w 0xc3c1fe8d730b36 0x1c2c54284070072 0x93413782391d4a 0x1c4054804b045e) (w 0x103c04680c70b72 0x16e462080c308f2 0x11e4207808d018e 0xb82063c0c3074e)) (q (w 0x4fa187c34302ee 0x382c28084d702e2 0xf0c0418c150766 0x440068d6d18a6) (w 0x5dc210400d9a8a 0x12c063824d0c9a 0x1b7c5f28a6a827f 0x5dc6ac808d0d56))) (q (q (w 0x2a241a88429082a 0x137428a864d005e 0x12c31f837d1642 0x30c50b80c70152) (w 0x4fe063813f061e 0x30a1aec30f018d 0x48c1c043738e3a 0x21441038d511176)) (q (w 0x8bc00788e911ae 0x20f21bec0c30152 0x4b41c08d470372 0x2b8a0dcc0c30bca) (w 0x247448a883305aa 0x6e62dc81b9122e 0x2324463808d095d 0x10540bb81b90e9a))))))) (q (q (q (q (q (q (w 0x140428a868306fa 0x12c117837309ba 0x17742dc85550152 0xe41ae80c70186) (w 0x75441e41b9827e 0x75606185e51a8e 0x7543a8888b1065 0x1c4457086bb02ee)) (q (w 0x12c04682390e16 0x4fc2dc8039018e 0x3c420eac1b9049a 0x2c842998b0f0c82) (w 0x305a1aec50113ce 0x22fc40483b30106 0x341ae81d51192 0x93413c87b90e9a))) (q (q (w 0x16e42ee85db0372 0x2a4025822f0aaa 0x3609f80c70186 0x8e438886bb135d) (w 0xeec1a1824d011a 0x1a340b885010c8a 0x31c02586911096 0x8bc05480c30876)) (q (w 0x1f12006c13f001a 0x1cac6b680eb02ea 0x314c04681190706 0xcd4199832f0e92) (w 0x12c00683070646 0x45a006c0c70186 0x1c446ac86bb1116 0x4fe0bb823d0d56)))) (q (q (q (w 0x6e644582d90b99 0x293c0eac2870755 0x31f41aec72b05da 0x43a08bc11701d6) (w 0x32d40ee82d5007e 0xd742c788cf1056 0x45c0238d59166a 0x1b8c37289db0daa)) (q (w 0x68413a81ab0372 0x5e419e808d027e 0xc1c191833502ee 0x3406180c70096) (w 0x29ac6b5898a822f 0xdac2328ac3057a 0xfdc1fc868f0752 0x31d41fe841d0a5e))) (q (q (w 0x4fc0d081970c06 0x1b9c4e582cb0096 0xd0c0ec874d0372 0x23411780a90326) (w 0x5c40bc817704ea 0x31c061800d022e 0x1b41db805e8187 0xb1413f828514f6)) (q (w 0x231c42e8a4f049e 0x35ac4a4893111c6 0x6ac0bf81bd1d6e 0x1b8c165813f0352) (w 0x12b411c86e513a2 0xd0c3a681b90dce 0x9d411780a90326 0x45c0b8817902ee))))) (q (q (q (q (w 0x12c04680c7001a 0x30c1a682bc8373 0x6841a181d90372 0x31c025808d027e) (w 0x3608b800d04ea 0x3b0a061c17703f5 0x8f411c8eb704ae 0x5e41c18ac4818f)) (q (w 0x45e0068a370096 0x228c1598bc90685 0x3a7c6f9413f946e 0x65c0cd88a28373) (w 0x45c58a41fb833a 0x28dc0b88b0708ae 0x356474c4117801a 0x5dc0bc82cb1c02))) (q (q (w 0x9fe51b824d0686 0x3451b804b0221 0x6ac08b830704fe 0x192c32681711d1e) (w 0x3422b8b15146e 0x18fc6fb41118072 0x103414381b8822f 0x3a3a0dccb07162a)) (q (w 0x5740d580fd16fa 0x234006804b047a 0x1cbc39884ad0d76 0xa1c025840d05e6) (w 0x12e0068111162a 0x8bc0548193079e 0x4460068a3702e2 0x9fe199832f1145)))) (q (q (q (w 0x5dc0b884190095 0x8bc51b811104fe 0x34743800d0152 0x18446a68d7e801b) (w 0x12e143854f0a92 0x2a6184828305dd 0x2192088c2a70685 0x10c40768d2f176e)) (q (w 0x9e432c8ac681db 0x542141ce87049a 0xa1c53d803906ee 0x28d41fb805d03e6) (w 0x5e4563859907fa 0x5460b186e71396 0x14f42b2864b046d 0x390457782870072))) (q (q (w 0x1e5c0a886030aee 0x250436286b50e02 0xb1c16582d511e6 0x6044e88b090592) (w 0x94c12786ab0dca 0x1fc075828302c6 0x3040bc8ac70cb2 0xa6400685991d0e)) (q (w 0x3ac0968e9883e7 0xacc6558b211d46 0xcbc00683430596 0x2c5445d8e6c84a7) (w 0xb2c0898bac8507 0x94c1418c9f14ea 0x94e197800d033a 0x210c736869d107d)))))) (q (q (q (q (q (w 0x6740068253105e 0x2c645794253865e 0x101c42589e51546 0x20fc71485d11772) (w 0x210c16c869d005e 0x6740cc822f105e 0x2652141c32f001a 0x212c28089e51632)) (q (w 0x17445dc89ab080e 0xa16197800d033a 0x94c117810b03e6 0x694476410b83e6) (w 0x166447a82710d3a 0x7ce17e8aee834b 0x272c1fb83a90b4d 0x17fc1fe888b0dce))) (q (q (w 0x94e060800d0c02 0x77c13e828703e5 0x94c126814d01aa 0xe40bc80c105aa) (w 0x7ce0d582370c96 0x532129c2791b75 0x7cc18e8aef050e 0x192c01c80c105aa)) (q (w 0x2b1c04181ab046e 0x5e406a41f384a6 0x390211ac2350466 0x15d457785a918be) (w 0x3b8c01c836b050e 0xff42fc85f50c96 0x93c25d42bd801a 0x182c18e8667094a)))) (q (q (q (w 0x1141438ba115de 0x2c3c0878039008e 0xaf429984810c96 0x1b9c4ba86d51396) (w 0x2b1c16081630dca 0xa640d28179029a 0x8dc2f2817f0342 0x174c06082d50356)) (q (w 0x67411a800d03e6 0x1b1439b8318808b 0x1294089824f1a4a 0xa1c577831d05fe) (w 0x9f44a288f70532 0xeac0b186e30dba 0x53456388670582 0x68c0bf817902e2))) (q (q (w 0x7ce0d582370352 0xa1c577831d05f9 0x13740f942bd84fa 0x1a5c16a8235008a) (w 0x116142810b0182 0x15d41d4836b0f31 0x19b430885350b6e 0x2a1440382bd0226)) (q (w 0x7e43718aef0dba 0x2b1c43280eb02c6 0x5fc0d0817902e2 0x6a40d180c1001a) (w 0x259408581ab046e 0x1144a088f3050a 0x7cc2518cc883e7 0x3c2c72041f3808a))))) (q (q (q (q (w 0x21940fc8aef063a 0x3040f985f702e2 0x181c142804512ca 0x1d2c24780d683e7) (w 0x183c02f83af085a 0xa24336806d0d62 0xb2c53a814d0226 0x1b547208539151a)) (q (w 0x2bbc3cb86dd150a 0x1ad40c786e30dca 0x93c075816303f2 0x2b1c432824d0466) (w 0x16640bc817101aa 0x3040bf8299001a 0x25940d581a90346 0x17e0ef894111e6))) (q (q (w 0x114142810b03e6 0x42c0d582370756 0x17c2d840d5850a 0x6ac11b864b0072) (w 0x6ac11b856b001a 0x16c41d4848c81af 0x17c01c41f38b5e 0xea451983f680bf)) (q (w 0x3324546805f0b66 0x94c06b85fd07fa 0x8dc02280d50c96 0x42c00682850356) (w 0x17e327802e808b 0x1df4248899d1d61 0x10c45838461145e 0x3a8c26e851501e2)))) (q (q (q (w 0x2c843478039008e 0x8bc09f864b0c9e 0x2c54141827f0332 0x42c0d58e8f00be) (w 0x292a022c0451d0e 0x2b14113807f1ab2 0x3a3c126826d0356 0x228c6c2864b0686)) (q (w 0x3402282e104fe 0x344c57a8e2881ab 0x86206bc00d045e 0x35c0cd826f0666) (w 0x356022800d01aa 0x114458826f170d 0x219206bc0d51d0e 0x53416a896507ca))) (q (q (w 0xcc45138039050e 0x2b1c04180d7043e 0x30941298c6d15de 0x304458826f0baa) (w 0x11417080d51d0e 0x40c2d94045801a 0x1aac37381df1396 0x2b1c1fe81ab138a)) (q (w 0x94c300808d046e 0x3a1c13a800d17c2 0x35606080eb008a 0xf0432884dd08f9) (w 0x2a9c2db86070cfe 0xc1429a853d0c12 0x1e9c54f8151070e 0x1ad40b887010f2e))))))))) (q (q (q (q (q (q (q (w 0x93c0ef827d0d8a 0x25944798941112a 0x1aac16482cb059a 0x6ac6fc87f10cb2) (w 0x65c0d28599046e 0x16e402285e5037a 0x3474380d50ba6 0x2c244e886e3141a)) (q (w 0x30407581630dca 0x17414384fe81af 0xb344a08895049e 0x1fc432c86ab0592) (w 0x274400685991bf2 0x40e07581630dca 0x2ff46a0828915e1 0xfc10981dd0596))) (q (q (w 0x8c402e80a7014a 0x5fc0d0834701d6 0x1b405040a58352 0x2e8401f854f10ca) (w 0x644214803d0c1e 0x4f458589fb09a6 0xc8418280ed121a 0xa04143828915de)) (q (w 0x3a1c0de819704fa 0x27cc3718a85145a 0x58c37386c70dca 0xf602380c101d6) (w 0x10d439f83af0d61 0x310c30a854f0456 0xfe0bf83470c22 0x93c01f85a90079)))) (q (q (q (w 0x25c1b680a513da 0x15d43278535008e 0x40c0d0817f0352 0xfe41a383a906d6) (w 0x192c1fe803907ee 0x25406b8f390b1e 0x6f42cc822f158e 0x1ce4227835f060e)) (q (w 0x6940cb80d50ba6 0x1147438275001a 0x1b944e886e3150a 0x58c37389cb0d8e) (w 0x2b1c03f80c101d6 0x1a5c4a0403d82f2 0x2c5c577403f928a 0x2ecc2d4811315b6))) (q (q (w 0x3b40d0890d0aea 0xe41b583a90206 0xff43258a3507ee 0x6f40ca8f390b1e) (w 0x3542e9873906be 0x27cc3718a2d032e 0x58c37389cb0dca 0x1fc023817101d6)) (q (w 0xf40d28179158e 0x3040228e8704ea 0x2e6c163406d801a 0x1b411b80958356) (w 0x3ac0b186e513a2 0x2b1c060803d00fe 0x3a1c022827502f2 0x1b944e8809480db))))) (q (q (q (q (w 0x25603f80eb02c6 0x1b404a864f046d 0x9d40bc8ac7007a 0xf60228e870182) (w 0x10c426284dd0359 0xe42138ea3025a 0x1b8c32780470c96 0x2c540ca80eb02c6)) (q (w 0x1fc04d805f1c1a 0x1b60068045007a 0x113403681791589 0x34022803d1c1a) (w 0x2c5a04ac33f00db 0x3c403f81af081a 0x193c32580470072 0xcd4226805f162a))) (q (q (w 0x3834562809500da 0x5e40068045007a 0x1b944e9895c80db 0x1964075816304ae) (w 0x6ac0bc8ac500fe 0x38aa03fc06d1d1e 0x287c10c8a090646 0x113204ac19704ea)) (q (w 0xf4036809500fe 0x3411781a5008a 0x66c13d403d82ee 0x10c419c81ac808b) (w 0x2f7c371812d01fa 0xf742b589c280db 0x11ac1d389c106d2 0x174450b86911956)))) (q (q (q (w 0x3451b8e0d081e 0x3bc203fc03d1462 0x1f443e68a071396 0x23457983fd049a) (w 0x174450b821900fe 0x28c40068e0d081e 0x4da04ac03d146e 0x18b4308828700be)) (q (w 0x3a9420380391956 0x103c50b821904de 0x3451885d11c1a 0x25604a803d146e) (w 0x23404a853503e5 0x93403f8af307fa 0x38342078a170432 0x28dc0068a310ba2))) (q (q (w 0x131c755407f807a 0x28645168113099e 0x267c07f82050e16 0x1374126826f04ea) (w 0x285c34882191956 0x1fc52285d1045e 0x270c1d48ab303be 0x3401e8a31146e)) (q (w 0x2541918e76812b 0x28c451b800d045e 0x1a7c4324095807a 0x29601e809b90ae) (w 0x48c17886eb098d 0xe9c26e8dd11d56 0x2a8c22b81370aa2 0x1e7c35e8275060e)))))) (q (q (q (q (q (w 0x15dc2b2879d0ef6 0x342e88df51682 0x25429a81ab146e 0xcd4052807f148a) (w 0x16ca052c03d1462 0x214c60580831ba6 0x29455f863d023a 0x15dc2b2879f140e)) (q (w 0x9d42428b411d3a 0x28c42e883a71bea 0x29140d58a37001a 0x2a8c2a88535007a) (w 0x3a9a052c07f012a 0x2a8c0528219080e 0x174403f80950aa2 0x3401e8a371462))) (q (q (w 0x28dc1348466801b 0xe201ec00d003a 0x2a24078813709de 0xf24023802f197a) (w 0x282c2318eab0c9e 0x33c410c83a706d2 0x2c42ed82690596 0x3a940378a210566)) (q (w 0x28dc006801d0bba 0x2d1409b407f807a 0xecc0ab8d4301d6 0x8640388eab179e) (w 0xf24058826919e2 0x28dc006801d00de 0x14340bd409589ba 0x1bc03f8e9b012a)))) (q (q (q (w 0x7401e85dd1d4a 0xacc3478a37001a 0xf42ee8ea51442 0x1fe51b800d003a) (w 0x3400e8d6719c9 0x326401d847e812b 0x3400e82690376 0x29603b81608077)) (q (w 0x1ec44ce803b15a6 0x316431985370b42 0x286457f80390226 0x77c04a81b708ae) (w 0xacc03f8a451db6 0x28841d38ea50162 0x9a4678821900e2 0x17742dc800d003a))) (q (q (w 0x11fa01eca37007a 0x1406481c9136e 0x18cc6838c851432 0x2ac22b81b71442) (w 0x3400e82690c06 0x1a3c637864480ff 0x74401b80ab00fe 0x7640e684570c06)) (q (w 0xf40ca83d11836 0x9a45108cf10432 0x3400e8a37074e 0x2f1479340378cd6) (w 0x2ffc1b18cbf0126 0x7440318645143a 0x285c0b8817908ae 0x2bfc159830f039a))))) (q (q (q (q (w 0x3400e8343006e 0x19342388046807b 0xe44e584d30c96 0x1b9c35d85ab17fe) (w 0x1a4434780770372 0x9240ef80eb16a2 0x113458a8b07081a 0xf4464d81cd18c2)) (q (w 0x5dc1a1851f061e 0x3400e817102f2 0xd0c15b803d006e 0x19c6ed8cf4807b) (w 0xc5c53a8c5f0076 0x740ec81b70c9e 0x25201dc2a7001a 0x61c01d8e890ade))) (q (q (w 0x864301860103b2 0x29740b8817919e2 0x14bc296834302ee 0xf4280800d003a) (w 0x1d3c203403b806e 0x3b5c0c440678566 0xc3c07181d901a6 0x25c0d289e500ce)) (q (w 0x18c122864d0412 0x143c2968a5d0492 0x2e3c21481fb0a5e 0x46c74c81a109ba) (w 0xa1c01c814304fa 0x1b944e882c5162a 0xf42808ea31d5e 0xd0c1658171160e)))) (q (q (q (w 0x740bb844d01d6 0x18e01d8037001a 0x7fc64885df1949 0x9f403181b71aa2) (w 0x3abc37289d1058a 0x11345838ea301d6 0x143c28985010076 0x5dc0b88a5d007a)) (q (w 0x3400e83430596 0x392c2d0403b806e 0x1b8c6828ae11d46 0x44c5d380410102) (w 0x3fc29b81df1432 0x7dc0268ea1169a 0x147c32680391546 0x193c7478267158a))) (q (q (w 0x3ac0b88b07036e 0x9844518177089a 0xec134803704ba 0x3a8a01ec00d003a) (w 0x11bc036849f1a1e 0x1b8c542861115da 0x3ac2068b511436 0x18b43208039050e)) (q (w 0x1347508117160e 0x228c0bb844d02e2 0xf458a825d04c2 0x3400e803b04d2) (w 0x3642084041806e 0x16e42ae80510bde 0x63c2d88c031446 0x77c10885350382))))))) (q (q (q (q (q (q (w 0x184430982c9058a 0x274435c82f315ba 0x257436e89db150a 0x1b9437388f3112a) (w 0x10345a88a1b0dc6 0xa1c583804b01d6 0x18b431f803902e2 0x99c562824d0cd6)) (q (w 0x228c0bb844d0532 0x2c5401b825d04c2 0x7401d8269007a 0x12e0208599001a) (w 0xbcc02381df1a35 0x288a026c28700da 0x2504108805d034e 0x286c17982ef0592))) (q (q (w 0x274437189db001a 0x1460758b510dca 0x1400580930495 0xae431580df0b52) (w 0x3a3c2b9805104fa 0x13401c864b0b26 0x1b8c21483a913b6 0x3ac5a88e91168a)) (q (w 0xa641a0852d0a5e 0x143c26e868d0b32 0x1040d281fb13ca 0x9844518177089a) (w 0x2c1c091826704ba 0xf458a868f0a2a 0xdc0258b211d46 0x3400e803b04d2)))) (q (q (q (w 0xee0848d58806f 0xf62898873146d 0x452020caad146d 0xc1c020850f141e) (w 0x61c03b8323066a 0xf4659832f0666 0x3400e86891356 0x140451b404b806e)) (q (w 0x32cc025804d9ba2 0x12e01b86891356 0x102026c04d006d 0xdc3448cad0a02) (w 0xf60ef803d0096 0x140402681971d49 0x10601b832f0666 0x3a9451b8ccb18f1))) (q (q (w 0x7401b832f0666 0x204562404b801a 0x12c297812f022a 0xc1c0ef803d0082) (w 0x1a244d58323066a 0x104656403d806e 0x1a244d582470b66 0x13601b800d003a)) (q (w 0x12c09b80771665 0xc8c19a83070082 0x5e40ef86891356 0xf601b804d007a) (w 0x298c2d786170071 0xc1c75586430246 0x174401b8323026e 0x1422020c62d146e))))) (q (q (q (q (w 0x1042128c0b0c3a 0x2ac51b85d1157e 0x4bc45684248083 0x10404d404d9d3a) (w 0x2ac026864d008e 0x12c51b812f1d3a 0x10601b803d066a 0x2a8c7428bc50961)) (q (w 0x28241298bff1996 0x2afc2e88c791c1a 0x61c1918335143e 0xcbc199803d13e2) (w 0x7402081a5006e 0x1704345403d801a 0xb54729895c8097 0x91c0d080771d32))) (q (q (w 0x77c7478047048a 0xe4178864b0c9a 0x1b9c58b89db1396 0x3ac6bf81190dc6) (w 0x2c1c1838179158a 0x11341918b15066a 0xdc0208177007a 0xdc19f800d003a)) (q (w 0x10619f8036807b 0x1367478a831589 0x352c0238a570eed 0x1dc1fe852f1d06) (w 0x2fcc123860318ea 0xd4401e8037066a 0x5e40208047009a 0x3400e864b0852)))) (q (q (q (w 0x1cc435d815e80a3 0x3a0c6a5806385e2 0x77c3018c750a5e 0x35640268051039e) (w 0xc8c19a8307008e 0xd44325803d006e 0x740bb81790852 0x19340cb8041001a)) (q (w 0x746aa827e809b 0xdc1978333001a 0x136020804d00a3 0x250453d837b0055) (w 0x68403b8e9905aa 0x91412380471caa 0x77c0f681e50c9a 0x276c4f982f105de))) (q (q (w 0x4640af86e30dca 0x3a3c2268ac50076 0xcd41838b071d42 0xf432581bd006e) (w 0x74028817702f2 0x2892015c041001a 0x18ac0d08d4b04fa 0x14bc3428ce51e36)) (q (w 0x193430185ff1ab2 0x1e34026802b039e 0xc8c19a83070c96 0x1440bb803d006e) (w 0xae020800d003a 0xe1432880e508fd 0x358c0da8d4b144a 0x14bc6728f1b0342)))))) (q (q (q (q (q (w 0x180c2ff841d0a62 0xc1c006801d039e 0xdc19183350666 0xa1c0208051007a) (w 0xe92026c02b0072 0x19e583803b0232 0x5dc01b8335009a 0x13601580390082)) (q (w 0x10fc6a5803b1449 0x33940d081b50ca2 0x19c0e785ff18ea 0xe4143804d06a2) (w 0x1440cb81770056 0xcd4183800d003a 0x10401e80370646 0x2ec1518a7c8057))) (q (q (w 0x152c01381ed03ca 0x1ed417286150c22 0x1f2c66e85690b42 0x1cbc396899115a2) (w 0xc1c56e8abd144a 0xa1c0d085b9037a 0x6d452280710a6e 0x28dc0e785ff19ca)) (q (w 0x74020803d0646 0xac01b840f001a 0x196c08c8864809b 0xdc19a899119ba) (w 0xa8c35a863a80a3 0x79422a854f0caa 0xbb430a86110302 0x19ac028872f0f9a)))) (q (q (q (w 0x14629b8037060e 0x130421484d91d55 0x1f442cf86150752 0x44c028839d0f62) (w 0xc1c1438537009a 0x1dd42dc81bd00e2 0x33940da8a450342 0xc8c51b81cf0bfe)) (q (w 0x3400e8041007a 0x1360158037081e 0xcd401581190135 0x250453d4051806e) (w 0x30ec23d865d06f6 0xb9421481ed03ca 0x2b844f9862b05e2 0x1b8c372827d13b6))) (q (q (w 0x3f43bb8a251d32 0xe4326804700a2 0x33340da8a45009a 0x16e43428ce50342) (w 0x103c0de81cf0bfe 0xc1c006801d146e 0xdc191832f0666 0xf401580710082)) (q (w 0xec4f781628057 0xb5467280810342 0x73c404882b0bfe 0x4dc467817902ee) (w 0xac6298261162a 0xccc1978323007a 0xae006801d006e 0x193451a8511046d))))) (q (q (q (w 0x180c01c83fd0c96 0x2a7c16581d91a82 0x5dc01d8aef02e2 0x7474382691462) (w 0x5e4563802b001a 0x1b944e8802b1462 0x15b410682c8806f 0x2adc0ff81a1006a)) (q (w 0x64c138833b1926 0x5dc01d86e513a2 0x3400e8e8704d2 0xac518803702f2) (w 0xb541ba8aec807b 0x30416385650ace 0xec3728b0913a2 0x8dc2bb8a3102ee))) (q (w 0x9a45f981ff0442 0x163c01b800d003a 0x1060158e87007a 0xea44868b0b09ad) (w 0x9c451885a51752 0x26c02b008a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1056815),(8,1026919682631073939),(10,107212048482320),(14,1425454),(18,10847144907794660253719),(21,2072705),(23,16980295867),(24,4381532852081048213366829793575056),(25,1058448728514551943),(27,157792402219137),(28,1982578),(29,15100739607),(30,157795489226881),(31,16912490597),(32,157791261040678),(33,1010262439420710375717817466898),(34,16913309825),(35,1753174),(36,38386042757495697728288546395064057878),(37,9335147005764628611242),(38,109415166066378692428054570),(39,309515236545801054768156917789),(47,16980435131),(49,270248416054034454),(52,8892398124748231794858),(53,128657894252640),(55,1085470876437438617),(57,123709488062488),(58,130302598029450),(60,576514084791599121),(62,16443408563),(80,82215848109282772222312456),(81,120409074057373),(82,19194306586),(84,11585073224685896048666),(86,6493907013966452818001),(88,132503299317935),(89,10552798666439797186579),(92,1139543212312363181),(94,576523978181787674),(96,138548666703896),(97,123707540848663),(98,138548935139356),(99,91282754853966965561966606),(101,14020088509751603503133),(103,316942876781625930257130602525),(115,544988887400505424),(123,114852565094406983399596124),(128,64987511238522682488291475),(130,1062978719844090060),(131,1026919683100868776),(136,103366241181872),(139,1139544312495554741),(143,916151800327122249307646722098),(152,1825580289944514897476308764278790),(153,83572547854352),(160,9335137998015013806255),(162,107214867234971),(167,8855288438526039097456),(169,921139219441970303187357696050),(170,4612231017211802509372),(173,1761394),(178,70370489188366),(179,7584096344),(190,80273610948643),(195,8412526042313250930856),(196,873792345753075846),(197,873796743799586950),(198,124804368777350),(199,14905419600110310195234),(200,873791246241448070),(207,8412526041763293757582),(216,10847144907794660253702),(219,139102583742639),(221,126455112851590),(227,702630269064978460),(228,133055068405939),(233,1585329197751697425),(234,15502630963),(237,123314123386405015691821122),(247,163425616307353245215308726278),(248,10994736874783114616842),(256,1058470171944280203),(257,1058470170803527819),(259,1053937981860438154),(261,1053944579064422538),(268,9335137998015148032176),(272,138554169630826),(277,1819518574713471015),(278,13355951674954057474093),(283,138553901195366),(287,4766938248330156740082952647827598),(288,118205889585269),(300,1139534415481421978),(312,16913031297),(315,15906463915),(325,11289920815357093109778),(329,933974),(330,133053390684339),(331,133052988022930),(334,9298240006267967332527),(336,2596457948433337617075271555735586),(343,139102986379445),(346,4722848424660730306640),(363,2454419176951112886146214660423705),(364,123709487775768),(370,199027308986435),(373,555396320233986056471815510634630354583562),(391,1013413282332410024),(405,123705527336976),(411,576519582283071558),(426,14794739153262386675778),(439,109412398879118454434881627),(452,21269980674613375845249318367881609230),(461,139104395567261),(463,13355960682153648021546),(464,1657386792259428400),(466,792696760295440406),(469,1892466),(472,117269494288334069109948482),(474,576511335945879578),(478,2596457946619690480110059634679842),(481,128656552321162),(482,1035924682728341550),(483,170430141186086),(487,9335106446426121814188),(491,68725987041360),(493,66499000329233421088284714),(496,1020139063828902778260771176465),(497,9298244509318241452204),(498,562982392370012174),(499,1053962721878720659),(500,72846414716917036459466843),(501,183624683593798),(525,8633913992795529773222),(527,91284452058028177837383697),(533,2515266406971510306941989988876316),(537,104584702257691367991099411),(540,12470404365078758055954),(542,12470512453668838203410),(544,16174686254),(548,576520133112717354),(549,73148646149317537614151818),(558,16617236399593237087901235419493253126),(564,76473524082046262001918104),(570,896373164769245056595105497114),(577,68725986951197),(587,183628039012422),(589,623994626214584608231733461167),(598,3481903),(603,1094478076094660755),(612,70374851690515),(629,4722929496052166516823),(643,8412701696994047139994),(644,1139543762806726861),(645,9298240006267967611082),(652,132506990485680),(657,132498466873425),(668,194620672491619),(669,1026924631440089256),(671,1012735900393173226457181380626),(672,9003105586046356021395),(673,1585333595798175824),(674,16242262243),(694,58639396293446864416669830),(701,13577312604388663763017),(703,4103505916690493054526937070523963172245274690),(707,13282160193960348811304),(709,73148683038287243408384145),(714,106692020637066614201057302),(715,1080992017096761486),(726,1080966171660525626),(730,1058448728716075162),(738,133053592002706),(741,1089973925570625682),(743,76473487395749536770498732),(748,564559297458018821956389093522),(751,1080994218401956012),(752,1135037413930541228),(753,1135039063399170220),(780,73450582456313818746601626),(783,193528878473313),(784,8929215044004330766538),(788,623995230898868868974619549850),(794,576517383058546710),(796,13724936101522781667380),(803,1135041812513849524),(804,1022415533516382378),(815,626470808745773039090908127403),(823,1425423),(829,70375254458385),(832,563016481593196636),(835,134706416558269),(841,1010265462251925879490217705538),(842,3539072),(845,117578587792402862385053713),(848,76170997623352613364146330),(850,14351864145614343323654),(851,47834259308558),(852,14499438098204019736582),(854,14315123789751604543522),(856,14942159955973048975366),(857,15089733908562725388294),(860,3481969),(861,3514655),(862,3547451),(863,3383424),(865,8892357563211104788655),(868,3514641),(869,576519582752784426),(874,3449113),(875,3514649),(876,3547417),(877,188022327369750),(880,3383583),(884,544999334170386520),(886,1558304301117038618),(887,76170997641389552667320462),(888,2535600816102142132265419658395682),(889,9298240006267967209642),(890,9335137998013403193519),(897,1010267275345448851108805279782),(899,15090724718074006839310),(903,576517380306714638),(907,3186995),(909,282270278373146871828672757766),(914,3547447),(916,1396182408294162473),(917,2213875024314650247182),(921,1693419988130209817),(924,596756016009261034817843495081),(925,1053900593431257113),(926,80273610948709),(927,14942313105852063088706),(928,11585037213481465954351),(929,1035908187906162790),(931,1080944184179867760),(933,15052993570294320398402),(937,15369773080),(938,8080619730581785804814),(939,8634112177563386011744),(940,15975673094831216148526),(941,1558296054712582203),(943,3187027),(945,80273610948728),(947,2515308503280075497729613917339700),(949,1080983769819512859),(951,13208413754460270772294),(953,66194370797589734380724246),(955,19193847834),(957,3514715),(959,1085496717980950733),(961,1053922586415644778),(964,2892057),(966,15705358563),(968,12618090917005437362198),(969,131956428898385),(973,599233709661082659456545456166),(977,129205167038618),(981,67705454285135574838468646),(985,1058448728514674830),(987,916151799441246122774821748752),(990,66526963793945),(992,1139513522478481561),(993,193521630584924),(995,4464634536726975143992),(997,3449203),(1003,1080943082922696719),(1004,68725987041368),(1007,15089733922307694616582),(1010,13872496542763753201720),(1017,576493741612023834),(1018,2028456387322249135360833805762570),(1020,19193348113),(1021,576509136654090262),(1022,76171219020333936411238600),(1023,14942272563556993163270),(1027,102816485294234),(1043,133603213615258),(1060,576519582350270546),(1063,199027308847139),(1066,1288149352678916118),(1076,13651153631026661310546),(1079,837749804301860922),(1085,981864992377716826),(1087,1008886590141939808),(1093,19193520153),(1095,563012083009585200),(1097,576519582283071502),(1099,4722911482202070597657),(1101,1135006073687965820),(1104,120409073991837),(1106,1049465718582927530),(1109,1040428282691068039),(1111,1085463728873414798),(1112,1135006073687965825),(1115,72844680506794728377090201),(1118,1008923976758140986),(1136,12507189738243388162054),(1151,66195846811884692344004763),(1153,1139543759182471338),(1158,138553095888986),(1187,9298248983227028275317),(1203,12987084355170791555159),(1204,130304208887976),(1205,10402922513),(1206,73148646153823890047664332),(1207,1035951067181686880),(1208,1080947482043359324),(1209,157236270161942),(1210,3449209),(1211,1008908577555570715),(1212,316947410253454002462005059606),(1213,1085495067505189009),(1214,986403780672577675),(1215,1035947773545725979),(1216,2892063),(1217,9664659471),(1218,1697920285397155862),(1219,3514711),(1222,70375254458448),(1223,8855473062466563088465),(1224,3481959),(1225,4722884455657577693222),(1227,1585335794821431325),(1229,139102986346675),(1230,3547423),(1233,3506304),(1235,1585335794821455960),(1236,96768164479022),(1239,1288149352678916110),(1241,8965991420966902775942),(1242,1085497268005109960),(1246,19193339918),(1250,19193315345),(1251,963850593868234838),(1252,3514721),(1253,3481935),(1254,3514703),(1256,3449143),(1258,1292603468309823568),(1259,38689205310399632647012378),(1260,93702893078760104319565851),(1261,3416379),(1262,68727060832285),(1263,1134987379708313724),(1264,594245071879327059109264850984),(1265,3440768),(1267,14765744323),(1269,38690090862208706440118294),(1272,16980418780),(1273,3449175),(1276,133603213615274),(1278,1135026960918650973),(1280,157783274340374),(1281,576493741612089370),(1282,576517380373864462),(1283,3547439),(1285,9335079443522806939842),(1289,14315123807345938333762),(1290,2170465435547780508135207559380998),(1292,139100771729562),(1293,66523809136665),(1296,132503769120943),(1300,563013732679901276),(1301,2596457944502815885657300934148130),(1302,3416411),(1304,16913268865),(1306,43985162911761),(1308,68725987016733),(1311,1085463728604979342),(1313,1008926173768187931),(1315,842269899086766219),(1318,1085497268004847784),(1319,1035930179346415643),(1320,8590147598),(1321,8590114830),(1322,132505715417264),(1324,1135030266030686301),(1326,12416557208),(1327,544997684231733304),(1328,972895727079022663),(1330,132502963200105),(1331,76171219020309195453202601),(1332,118761685803158),(1333,1035947767102824487),(1335,576527279736946744),(1336,1135037413930401964),(1338,102816753819802),(1340,7017998479299053705291418459914246),(1341,247607957310045204831870730246),(1343,1026922431410020487),(1344,113643749955256794804297784),(1345,56630687973393),(1346,3416435),(1347,576527280542253081),(1350,8053899350),(1351,8053997654),(1352,188023401275474),(1353,132506722107567),(1354,13651153631026661179442),(1356,8633913992245169733770),(1357,139100771664026),(1361,16242229475),(1363,129207784136843),(1365,1008924522420543584),(1366,8892393616199057277072),(1367,8670987648018593210537),(1369,1139543212648317098),(1370,1585399018283606108),(1371,1058448728581857422),(1376,1666395090623021115),(1379,138548129832976),(1380,139104060407965),(1381,6789090952341407989849),(1382,139100838338653),(1383,990912328639144083),(1384,3481963),(1387,842269349196808334),(1388,1058448728514699406),(1389,1089974476467503274),(1390,1414193508939948058),(1391,19194306647),(1392,3416427),(1394,810742502202146831),(1397,788222854663643278),(1399,138550948405306),(1402,1139513522142937256),(1405,14698438810),(1406,576524531696156754),(1407,139104597278907),(1408,911200341589544677946864574544),(1409,14020088508102268911676),(1410,70375254491216),(1412,3449191),(1414,981886983817371675),(1415,8412728726839155589314),(1420,8892357587952331268290),(1423,1751936541212729354),(1425,120410617782426),(1428,563016481593032760),(1429,70375254491224),(1430,916142128071627735384957280306),(1432,2028466291749516060052333485178886),(1439,8670992143371883397274),(1444,132502963167313),(1448,157234122432534),(1449,8590319642),(1450,70372502683670),(1451,3473536),(1452,2744448),(1453,8590147606),(1455,30789681233942),(1456,132506722107537),(1457,8590114833),(1458,66196437098682903925309578),(1461,4722803380417380696086),(1462,1657386792527921249),(1463,193522167455817),(1464,76171182131347188388020378),(1466,3408000),(1467,76473450479740095230066868),(1468,119856968712215),(1469,1008889888005423154),(1470,1892438),(1471,563016481593065532),(1473,576527278595784729),(1474,70374650470470),(1476,1008889888005423130),(1478,576493191252230170),(1481,8671005639326553186472),(1483,30225580726323877744304167),(1486,262474119626695491017844785186),(1487,7158129430352400441490),(1489,70374851321870),(1490,4237315833064222388369022851401518292576829506),(1492,1630361895557619754),(1493,8590147601),(1495,579393721486876025016562384936),(1496,120960976511003),(1498,102815746990234),(1499,1558314196654506013),(1500,1139543212648267957),(1501,14020088512500852293692),(1503,9335137998015014084826),(1505,139104463233197),(1506,9866182799),(1507,8670987639222433071242),(1509,1540284404713799705),(1511,1008927827197239452),(1512,76171182126842491328790570),(1514,1612355193965133865),(1517,19193847822),(1518,282270278373169389826809610246),(1520,132506990731433),(1521,1094477525197996179),(1523,5132053817309495511269981197672624),(1524,76473487395749536770457772),(1527,8670987648018593210506),(1528,1504261105521393678),(1529,1049465168827113642),(1531,103366643761299),(1533,157236269916174),(1534,30789681225742),(1536,76472970792326687394119834),(1538,134706416214162),(1539,1089973925906169995),(1540,1950085030084952078),(1542,873796744135131270),(1545,1135039063399309484),(1548,76473450484228299546919088),(1550,576524531696025650),(1551,576487143736950822),(1552,1396179110363332646),(1553,29922832695026112912244742),(1558,1035951066040360999),(1559,1414199006430928938),(1560,129207784546474),(1561,1504258906229702670),(1563,8590319638),(1564,12323433926726932578318),(1565,188022394642514),(1566,1080966175620202523),(1568,9335137998562622144688),(1571,1504264404458881038),(1574,1288152648394735638),(1575,1026919682966675591),(1576,68915929865480813361356946),(1578,7158183480145401471146),(1579,7158183480145401471149),(1580,133055739748507),(1581,1139543762470928564),(1582,986399381686542483),(1586,1053962723422060682),(1587,8634062613231090950282),(1589,1139539913509036205),(1592,702645111263797276),(1593,981868288160776281),(1595,1058470170803470504),(1597,126456253702278),(1600,8634062633022300250250),(1601,106394770266968808303362145),(1603,1135026963334570077),(1604,9335151511563211866284),(1606,1058470170803527855),(1610,792729753027223687),(1611,788223404620783751),(1612,96768768532615),(1613,1053944579802652841),(1614,1288113612510421009),(1615,139100771778736),(1616,96768768688143),(1617,38690090862214756103282713),(1619,1026919682631098536),(1623,1139534415615557660),(1624,119859250954267),(1630,123159664853081),(1631,1053963273782313164),(1633,126458133012614),(1634,139100570378413),(1637,128104850071694),(1640,157233317101590),(1641,19193520150),(1642,626470808782806145974608036021),(1645,702645112874147868),(1646,13208386729564038815782),(1648,1135026965348057115),(1649,9297861653864911741016),(1650,8744810635517526139046),(1651,130305752514731),(1652,76171219020333934464827560),(1653,96768767614991),(1654,129205704024239),(1656,16175112368),(1659,8634112156672665083962),(1660,1135033558256984169),(1662,1026919682966675598),(1663,98967590600824),(1664,11142315362309506465839),(1668,8412566580757278351528),(1672,1062978719843836079),(1673,124806650757288),(1674,136128400686889749762659555718424179056646),(1675,102816686661805),(1676,9298249016208954138736),(1679,282272998751415932072799461382),(1681,8670843516337842946223),(1683,14905446625006609326090),(1684,990912328102273181),(1685,1058466323049701515),(1687,103367622207080622914215958),(1688,601709890642776143012215996550),(1689,1504255606821888014),(1691,120410617364555),(1692,127005338452137),(1693,66195846802871445708161179),(1694,1612345298024849446),(1695,1058472918575866025),(1696,1396179110363332630),(1700,1085463728873611399),(1703,8486484121854260568154),(1704,139100771729578),(1705,139104597409979),(1708,14362542103),(1709,66526963794000),(1711,1008905284121591904),(1712,66526963761232),(1717,1035911480333361175),(1719,1035926881885814886),(1722,1630433370859986986),(1725,183623408468015),(1726,170430141235238),(1727,157234122432537),(1728,14942159963120948363279),(1732,9335119933581074186256),(1733,1139544860841705629),(1736,792729753027199111),(1739,122408351372412926619615298),(1741,123315045737123898500644930),(1742,1139531116342124698),(1746,1094495670428459155),(1750,1914089222441812010),(1756,563012083009732650),(1760,70375254491153),(1762,1080983767806246939),(1764,123314123386407213708361757),(1766,70374851567638),(1770,576514084724908058),(1771,12765583798204147130397),(1772,576523978249035802),(1776,1080962878159519856),(1777,9298244509318241558704),(1778,9298212975316300472413),(1784,13208386729564038815791),(1785,157234122432526),(1787,1139544862251368629),(1789,1080963428250927248),(1793,8670956114573656211590),(1796,139104395657389),(1797,981883686357368922),(1799,1080990361923018823),(1801,12987192454208312582236),(1802,69518621698681124309262435),(1803,1134990677303369817),(1804,12987642866949487001697),(1806,9298239962828600221777),(1807,131956764057681),(1809,1585399025598472284),(1812,76473450479738993033724076),(1818,1135039612953878697),(1827,123155570753564),(1828,86446682568592477694132326),(1831,103916399558776),(1834,188030850195478),(1836,11879653422),(1838,132503769120814),(1841,1008892088639234076),(1842,1288161444487888922),(1843,1288161449924313200),(1847,1080987070233444441),(1848,8633913992243559088167),(1849,96768768434215),(1851,76473450479738993235148974),(1852,76473450416684750496833712),(1853,16175112400),(1854,990912328974688403),(1855,1085492866602901675),(1859,16913399937),(1860,72846414644858892733243558),(1862,981863892194385942),(1867,1080983763846643793),(1868,30788875927574),(1870,1139543212648112304),(1879,157236269916185),(1880,1288115265536458843),(1882,8855473053671140745258),(1883,1035907082286850064),(1884,73450656103665879947215002),(1885,1085463728806281351),(1886,9298240005718076661856),(1887,101716906541213),(1888,7158178969948368552070),(1889,1080990361922691111),(1895,96768432914478),(1901,1035924683063902376),(1909,11142090152090762821673),(1915,4722848400468722704410),(1921,12765664862997775466522),(1922,1053908291220725859),(1925,1089974476467544234),(1926,93469629595694),(1929,1139543762806776013),(1931,1058448727910498350),(1944,91818885767306),(1945,121510666264731),(1946,1932092074401251350),(1947,8590647322),(1948,1085494517749383337),(1949,106665178685613),(1951,563013732679901244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576592 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x180448685e109ad 0xfec1fe83a90766 0x1040268561146a 0x272c3718ae10326) (w 0x2b1c0bb803b0dce 0x8dc2c88a3102f2 0xbe40ef8ccb00ee 0x7fc11081d91442)) (q (w 0x3a1c134858f17e6 0xdc006801d007a 0xec4e240378056 0x28c40bb8179158e) (w 0xc3a01bc02b006e 0x9a451888b10452 0x3400e802b1d0e 0x229476d403d806e))) (q (q (w 0x3400e8e8704d2 0x312020c02b006e 0x2040b8872b0232 0x28c401d8179158e) (w 0x754164404d8056 0x77c76d82450342 0xc1c18e8aef009a 0x3400e8e8704d2)) (q (w 0x58c37289d1006e 0xec0bc8ac70102 0x11a028c02b1462 0x10a432682371506) (w 0x16a401c862b0c96 0x2c45778ce51a82 0xb1c0d082450566 0xf40288a210596)))) (q (q (q (w 0x2040b186e513a2 0x28c401d8179158e 0x740158e8704d2 0x18844864067801a) (w 0xd8c1d9864b0c9e 0x88453885e10b46 0x9dc03381ff19d2 0xb1c0d0824503be)) (q (w 0x6640288a210596 0x3a1c13485b9007a 0x2b8401b800d003a 0x58c37289d10dc6) (w 0xec0bc8ac70102 0x284a01ec02b1462 0x10fc352804706da 0x24340c182890052))) (q (q (w 0xeb45fe82c708da 0xacc1588bf1076e 0x288411080390596 0x34240ff864b030e) (w 0x2744060803f03ea 0x14c401b8a4d0dca 0x1b9c4e583f70a5e 0x2c64227808102c6)) (q (w 0x28d41a2804504e2 0x9a401e860107fa 0x2b1c006801d1d0e 0xac518803b02f2) (w 0xb2c6a083aa807f 0x2bbc02683071442 0x1b944e881df007e 0xdc526808102c6))))) (q (q (q (q (w 0x747438269007a 0xec0bc8ac7001a 0x17fc020802b1462 0xac7438269007a) (w 0x28c40bb800d003a 0xae31a800d8056 0x176201bc267103d 0x201c1828be311ea)) (q (w 0x28044e2403d9286 0xfc07e8a8e807f 0x6ec0e58a47103e 0x9f4303803d0342) (w 0x247201ec003060a 0xfe00689571126 0x393c64b898314a5 0x10642180eb001a))) (q (q (w 0x325c49687930905 0x5dc43289651a92 0x10419083231c9e 0xc1401e89b30602) (w 0x142e2803d91ea 0x2fdc3b140418602 0x1b0c65040458082 0xdbc338895d0712)) (q (w 0x250c44a894111e6 0x9f44f187cb0c22 0x2b4429b83b30b3e 0x2592026c00d16ae) (w 0x1d8c146804d1536 0xf401c894f0082 0x134632891c809b 0x1043b180d112ae)))) (q (q (q (w 0x1a2433e8964809b 0xdd44858e7d09ba 0x33fc56c807707f6 0x34441d485b90452) (w 0x1fac0268c8d17de 0x253c4d186bf139a 0x1d8c146803d1546 0x3402283070082)) (q (w 0xf6182803d180e 0x201c180832919fd 0x1160068baa8083 0x24b43268cbd0fb1) (w 0x5e42c5817312ca 0x348c48e8e4f0646 0x7fc47a82671a76 0x14669f803c809b))) (q (q (w 0x894324406783fe 0x201c182830119fe 0x33fc350806703fe 0x1440ff88070082) (w 0x34528404183fe 0x207c4b5804080a3 0x3343b18091001a 0x313a033c04100c2)) (q (w 0x24c5e28b9f063a 0x10403088f51286 0x1340ff806705fa 0x3f452940418082) (w 0x319400684451216 0x10403b813b0016 0x2440478762809b 0x242c07e8b6280c3)))))) (q (q (q (q (q (w 0x3ac0394067801a 0x18440f806716c6 0x1fe2033c00d009a 0x272c35d8d331762) (w 0x2c145ab89a309ba 0x1dc033892d0816 0x340268061103e 0x21940b5803a809b)) (q (w 0x102c35d892d17f6 0x247401f89a316c6 0x1340208077001a 0x1b65f1803880cf) (w 0x284c42484511655 0x9c09586a50762 0x272c35d83fb02c2 0x268c529840307fe))) (q (q (w 0x23cc03b803f16ae 0x24741d988951282 0x2bc0208957009a 0x34033881f00c2) (w 0x2fec0b78864804f 0x207c48e89a30d76 0x19c013800d125a 0x2d4a013c077009a)) (q (w 0x344d1403f801a 0x1360068b628083 0x2712030c1270865 0x19e006840b13aa) (w 0x2caa038c0831d6d 0x3424e8a87159a 0x1fe221803880e7 0xe2047c28f0071)))) (q (q (q (w 0x181c32340918c56 0x25e4d98038812b 0xe204dc6070a89 0x189401c40a78c46) (w 0x31630382968183 0x1492064c00d0a51 0x3433240cd801a 0x356006866881a7)) (q (w 0xe206bc00d0cc5 0x189c01c40d9888e 0x38e00685f081bf 0x19e2076c00d0bd9) (w 0x3429340ff801a 0x42630386508207 0xe2085c6070529 0x3452941158522))) (q (q (w 0x4be3038aa2823b 0x2caa09bc00d1501 0x345aa413d801a 0x50e0068b82827f) (w 0x275a0a6c00d16d5 0x345c24151801a 0x5be00686be82af 0x278a0c1c00d0d29)) (q (w 0x345ba4187801a 0x6a60068b56834b 0x225a0d6c00d1091 0x345c641af801a) (w 0x6f60068b5a8373 0x18820e7c60712d9 0x344c641d18c0e 0x76630385ca83ab))))) (q (q (q (q (w 0x1a1a0eec607180d 0x181c62c41f38c0e 0x7e6006899283ef 0x2bf20fdc4b70071) (w 0x150401c4205801a 0x8360068b048413 0x251a109c6071a31 0x181c62d42218c0e)) (q (w 0x8a63038be8844f 0x28aa118c00d1405 0x369401c4233801a 0x8de0068c1e846b) (w 0x2e92125c00d1409 0x3461b424f801a 0x9b60068dd484a7 0x25e2138c00d0fe5))) (q (q (w 0x347094275801a 0x9fe0068dd884f7 0xe2141c60719a9 0x181c5e142858c52) (w 0xa460068c82851f 0x29ba08fc607023d 0x346e64295801a 0xac63038508852f)) (q (w 0x1c3a03cc00d00f1 0x3ae401c42b7801a 0xaf630385c48573 0x3a32187c00d0769) (w 0x3475a4317801a 0xca63038f128633 0x3c2a198c6070895 0x181c56d43398c0e)))) (q (q (q (w 0xd763038c048677 0x13aa05ec00d0179 0x345d1435f801a 0xdb600689ea86c7) (w 0x11221b7c00d0d95 0x340674373801a 0xdf6303865e819f 0x259a15ac00d0569)) (q (w 0x343b94381801a 0x59600681648707 0x1e6a1c2c00d0ff5 0x338a1c3c00d0c0e) (w 0x3460e4399801a 0xe8e30c8038873b 0x3cda1d3c6071205 0x344b843ad801a))) (q (q (w 0xed60068ef6875f 0x2dea1dbc00d150d 0x3434943bb801a 0xf260068ca28783) (w 0x2c021e8c00d1711 0x209c01c43dd801a 0x102e4fc8038880f 0xe22206c00d0f55)) (q (w 0x346e04389801a 0x10466988038881f 0x19ea0e4c6070391 0x343aa4415801a) (w 0x107600684c88833 0x2d6219bc00d066d 0x341de4421801a 0xa8600682a0877b))))))) (q (q (q (q (q (q (w 0xf821edc00d07b5 0x181c2e743e1801a 0x109e2348038884b 0xe2006c00d0091) (w 0x12c01c4049822e 0x12e4e881868073 0x64c53341178592 0x10ce70b892e885b)) (q (w 0x7ee0fd8ec10601 0xdba21ac16f0fd5 0x77c327815b1c2a 0x110e13f815a8877) (w 0x36b2223c04b058d 0x1682224c1a90a6e 0x6a456883731a9e 0x23240fc88c68897))) (q (q (w 0x113e0bb803a889b 0x231a22bc57919b9 0x2302230c8c91be2 0xed2231c8cb02ce) (w 0x7dc0ad43b5850e 0x16e407f41f788fe 0x27cc0c34467860e 0x11b63278d5888d3)) (q (w 0x1462238c9910351 0x66c50585dd04de 0x26d41fe80e688f3 0x11c47a83570756) (w 0x140423c88db02b6 0x2e2073c5dd09ba 0x39c34882250756 0x20c12540b98bba)))) (q (q (q (w 0x1842112c01d01cf 0xa3c05c42bb8576 0x1804297851a8173 0x2f3c60c447986b2) (w 0x11e470482e102ee 0x664348868d08d6 0xccc13785dd0326 0x3b6a05cc39b0172)) (q (w 0xf72137c19303ea 0x6a410686b909ba 0xb1401282c285c3 0xcce0ef8448804b) (w 0x6ba154c2a90215 0x137413d439b8c5e 0x11f63e5818688f3 0x2c0a242c9fd1259))) (q (q (w 0x14044f84435886a 0x250c2488752890f 0x12341db8752891b 0x66c0cb82211286) (w 0x5a441c448f833a 0xb5452f893a8923 0x5dc29788391cf6 0xeac6b78943091a)) (q (w 0x123c0ce81970336 0x1ba416b8752892b 0x22042a385c70fca 0x89216bc94311ba) (w 0x108c126881504d2 0xb5c49d89b519e2 0x2dfc10d818712ea 0x56c6b786810442))))) (q (q (q (q (w 0xd8424a89010c9e 0x65c44d89430aaa 0x86e26e819d0336 0x20e45db816b10b5) (w 0x5ae4a184310792 0x1f94112c2d50ea5 0x123c480864f1ade 0x674110818712ea)) (q (w 0xb5e4a1819b032e 0x250c246822514bd 0xeac0ad8d6f008e 0x6740cd819705ae) (w 0x30cc0418440844b 0x15542a985fd07fa 0x6a44e5881519e2 0xdac11f801c85af))) (q (q (w 0xfdc1f980770106 0x7440e783a90b62 0x15541b383650aa2 0x244a041c3ab07fa) (w 0xeac110808302d6 0x28b44e582d71266 0x65c44d81a50352 0x33c410d819d0336)) (q (w 0x154c2fe8423102a 0x11bc112893b0aaa 0xea457283f68107 0x65c0cd855118ee) (w 0x5ae0d489cb033a 0x32fc4898ae517e1 0x24dc29b82050852 0x8840d489cb02d6)))) (q (q (q (w 0x2404327815b1ade 0x17f421183fd0106 0x67410d82251276 0x154c1b2819b032e) (w 0x2bd446240838aaa 0x69451686ed0246 0x32bc0cd8197033a 0x244c4f884dd06c2)) (q (w 0x41449b8083090e 0x121c2aa83650aa2 0x39ec71140838106 0x5bc106878507fa) (w 0x27c426e80831246 0x48e2dd8448820b 0x39ec0418e1f1245 0x1274248416b87fa))) (q (q (w 0x250c24181d510b6 0x41444d80831246 0x6740cb819b02d6 0x416126824a8107) (w 0x279a073c25701cd 0x1020a2c1450a06 0x1c4604416b9e6a 0xda2038c2370306)) (q (w 0x20c58741978106 0x4604180108337 0x41a003c083000d 0x20c60041078106) (w 0x73e0418c50833b 0x33f20e8c083189d 0x20c65342058106 0x88604185068437)))))) (q (q (q (q (q (w 0x39fa112c0830571 0x20c0cf42378106 0x8fe0418738833f 0x1b0a12bc08314fd) (w 0x20c5bb42b98106 0xd86041853a85af 0x2f9a1b2c0830ddd 0x20c10c43678106)) (q (w 0x8663c9888e8107 0x35a1b4c24d04ce 0x56c3178387057e 0x1dc5ed8163008e) (w 0x15dc66586bb12ea 0x378c6748041030e 0xdae4968269125e 0x1aec3bb827f0525))) (q (q (w 0x230442b80410232 0xe1e1838c9f066a 0x378c1b5821f17e5 0x87e5108269070e) (w 0x46445281df04e1 0x357c460832d10ae 0x9a46f18e3506c2 0x1ac10f8a21060e)) (q (w 0x2f840da8ce484e3 0x9c41978c9f1abe 0x9a4510821f00d6 0x215c6c5890e80d7) (w 0x68474c8119025a 0xacc41a80eb0836 0x230464d8d5f00de 0x1ac19e82cb04d2)))) (q (q (q (w 0x193c0db421f8172 0x3b02138c21f036f 0x28c09d817b1156 0x357c45b82a714ea) (w 0xfa44878c5718aa 0x10b4497833d11b6 0x5ee035826904e2 0x3ac023824106d9)) (q (w 0x1bc0d08835081a 0xf8c6af841b0aee 0x24bc19e82cb125a 0x1ac1348271085a) (w 0x3f4026406f82f6 0x464221804d808e 0x5cc42b88130622 0x23040378a5d02d2))) (q (q (w 0x1ac138892f02f6 0x3b6c1118ce880df 0x9a464d821f149a 0x33a20bdc06f00d6) (w 0x16e4199421f885a 0x1f042138c4118aa 0x24940bd826f043e 0x9a4035833d00de)) (q (w 0x109a035c92711b6 0xf42037c7c1084a 0x5c12b83bb1a3e 0x31540ef8ec10b46) (w 0x18b431b862f0412 0x6944ba8ae10fca 0x1bc4978ebd030e 0x24a446c88db125a))))) (q (q (q (q (w 0x2494171892700d6 0x9bc19e83410596 0x2aac023406f8682 0x364048417b97b6) (w 0x77c17a8ec10246 0x5ec03b82471b22 0x1043168a590d76 0xc844978f3f086a)) (q (w 0xd0c64f830706c2 0x249c035892911b6 0x24603789250f1a 0x249c4948219125d) (w 0x115c15d87e482f7 0x124496862d0eae 0x2c243e5817b1912 0xcfc6af818712ea))) (q (q (w 0x244126826104ce 0x1ac494806f1a2e 0x1e4a024c925124e 0x85c42b888f02da) (w 0x94140818f062a 0x21f41e6873f0dfa 0x1564117892111b2 0x96494818713a2)) (q (w 0x942d181df0671 0x35c1ca84590b0a 0x18bc34081551652 0x694570818712ea) (w 0x24b41a182cb1252 0xc1c0aa892c804b 0x1244948927004a 0xeac0358ebd125e)))) (q (q (q (w 0x249c49483690092 0x30e2012c06b125e 0x92037c8130102 0x3132012c049036e) (w 0x1aec08c885702da 0x11c07e8041037a 0x8b2024c0251182 0xb340d886ad0a6e)) (q (w 0xa1c6a082c905a2 0x1ec35486f902b6 0x5b441a88130d36 0x4a4092885702d2) (w 0x21f40de811d16a2 0x1aec460892111b2 0x2b840c389d10082 0x2464938929034a))) (q (q (w 0x20d40b98c9d1025 0x10404886bb01d6 0x8bc01280491182 0x238421e402580d6) (w 0xac0b58451017e 0x6f4029808b06ea 0x34540874049823a 0x3952035c3d3021a)) (q (w 0x21a2048c8d301fa 0x1f2c1d583490696 0x23cc02f88f7030e 0x740f4836e817f) (w 0x5ee45c834b068e 0x27340ef8497048d 0x5ec134804106de 0xd2c1a38345017e)))))))) (q (q (q (q (q (q (q (w 0xd241a58ac0817f 0x2adc1d588b902f7 0x204542880b04d6 0x1b6c353876900ee) (w 0xd1432788d301fa 0x2fe05f88e70692 0xd1c1a284211af5 0x2fe05f81b7913e)) (q (w 0x202a0bdc47d02f5 0x2041fe857712f6 0x26441fd83f30ac6 0x3f472a876d1396) (w 0x234c1a58347068a 0xfca104c0bf11c6 0x56c10442178842 0x2a4a10cc17b0413))) (q (q (w 0x22e40ff8d1100d2 0x2fc104812f0432 0xd1c1a282168413 0x15a2104c20907fa) (w 0x82444f81ab08e2 0x2fc471834b068a 0xfcc291859e8413 0x2c244e58ad10ac6)) (q (w 0xd1c1a281870352 0x239c05f88e30696 0x1dbc47940bf8412 0xd2c1a283ab11c6) (w 0x2fc475817b08e2 0x1ecc172417b9172 0xfcc0d080770bce 0x2b442b1856907f6)))) (q (q (q (w 0x61c0d48b091396 0x6dc1a58347068a 0x5ec05f88eb11c6 0x2fc3278090817f) (w 0xfea048c041130e 0x147465f40bf8842 0x10e359804282f7 0x6de043812b02c1)) (q (w 0x8262b18a610c29 0x85e3d98ad90375 0x67a10cc99b0189 0x7fc56c8ad7100e) (w 0x9060c98b92845b 0xb246be805317b9 0x2674392877717b6 0x137c3b342618122))) (q (q (w 0x2c7a138c09109c2 0xace048803f00b2 0x2ee215dc15b005d 0x34f444242cd977e) (w 0xec2168c17f030a 0x100c172c1b7163e 0x1040ea813d0d76 0xe2c19b43158122)) (q (w 0xcb604885210762 0x6e2166c2cd05ad 0x2443fa41b983be 0xa1c50d895c85af) (w 0x99c3c943339196 0x39bc07e83a5029a 0x5dc494864f120e 0x44c199883f1196))))) (q (q (q (q (w 0xb4c4ae43338276 0x1a9435681a71842 0x6f46f980f900aa 0x1aec4e8830d0612) (w 0x1040c38231017a 0x24e444680af050e 0x218409d88cb0226 0x4d6048894b026a)) (q (w 0x383c043808b0085 0x3f43bb86e513e6 0x2234057815b120e 0x24409a81130972) (w 0xccc021c11300a2 0x10e1d5804280a3 0x10c028803f0039 0x19c40d40438226))) (q (q (w 0x10c26a84dd02da 0x24a448380fd01b2 0x26041c0405182b6 0x24a4028886116a2) (w 0x36402184d509ba 0x241c07e895d1196 0x30f40de405182b6 0x14407e850300cf)) (q (w 0x241c06c804309aa 0x2cfc1d1405182b6 0x1440098005012e 0x2c02180d909b6) (w 0x364021800b18ca 0xe141f781d480a3 0x24a426e8078826b 0xf944af825909aa)))) (q (q (q (w 0x232c4308c3d0102 0x5cc02181691036 0x334a03cc0d104fa 0x50c4ae41a781fa) (w 0x241c03c883f04fa 0x24a43c9810280f3 0x13741a18e6704ce 0x1e1435d804309aa)) (q (w 0x412184c16f0082 0x193c4a58343011a 0x42c1538309003a 0x14406880790552) (w 0x2a6c13b8d5280f3 0x42e04682b6820b 0x1bcc13bc01d03be 0x4bc3d18105053a))) (q (q (w 0x136c028864f1296 0x10c068800b18ca 0x1aec0d3410580f2 0xa9e00e81a78082) (w 0x3440058c6503fe 0x34fc09742a98086 0x178c15482a70b62 0xa3402887a31bc2)) (q (w 0x3440058c651646 0x41448380790086 0x4160828079005e 0x2b3c235802f0129) (w 0xa3408280d100a2 0x39f4235807c812b 0x10c17f8105012a 0xc140ef831880fb)))))) (q (q (q (q (q (w 0x241a04ac0430c9e 0x256129809501fa 0x2c04a8b650039 0xc7c0a740958086) (w 0x6d4575414f80fa 0x271400e80771036 0x10435d81a7023a 0x11ec707814f01fa)) (q (w 0x1114483842901fa 0x2560208987012a 0x34408281f309a9 0x144021807d012a) (w 0x254a03cc07900fb 0x5c403340958a6e 0x19e483807d01fa 0xffc1ba83eb0419))) (q (q (w 0x1acc37e81db0362 0x4a404581350d62 0x273412981bd023a 0xb240e080910082) (w 0x2bc0c3813f13a2 0x19c4948939111a 0x14403e88cb050e 0x206a028c90701fa)) (q (w 0x35fc4e2886102da 0x10435d883f01d6 0x1fe40b9881a80cf 0x19c08080dd187a) (w 0x232c02180410d76 0x144222807900fa 0x5c46e281bc8087 0x5d401d40518086)))) (q (q (q (w 0x2041b1405180a2 0x218448c80511036 0x9c2021c04302e2 0x3344d3829f0722) (w 0x25d43c280d301aa 0x5345af86e50dc2 0x244172405182be 0x1e60488a1480cf)) (q (w 0x1ac2000c0910001 0x244359407d8122 0x34e048857e815f 0xd5206ec0910855) (w 0x24439f41018122 0x53e0488a12820b 0x1a920bac0910e95 0x24435441f38122))) (q (q (w 0xa9e048853e84e3 0x1ffa154c0910de1 0x2443ef42e58122 0x7be04881ee8613) (w 0x366a18cc0911b2d 0x244027431f8122 0xbae04882ea809f 0x3602119c0910465)) (q (w 0x24458f43338122 0xcfe0488a7a867b 0x37221a0c091172d 0x24409843458122) (w 0x93e048824e8263 0x11721a3c0910e35 0x24438343498122 0x76e04881da8697))))) (q (q (q (q (w 0xf02067c091019d 0x2441c443558122 0xa8604882a086c3 0xef21b4c0910761) (w 0x244024436b8122 0x1ae048806a8093 0x24600e8ec3088d 0x1a820a3c1471619)) (q (w 0xc8c1be436d98d6 0xe16129801c86fb 0x13521c3c16712bd 0x7cc0a7407f80fe) (w 0xb1409b8289029f 0x85610a81ee826f 0xe261d98ba90b3e 0x76a1d8c113007d))) (q (q (w 0x4d408e43bd87d6 0xf062348476826b 0xe4c00c84e10691 0x43c08680cd0192) (w 0x14c39186d71392 0x3ac5fe82c516be 0x64095806a8693 0x57c4de80cd0192)) (q (w 0x1b5c35d89c9021e 0x182c0a8401981d6 0x404145812b09c2 0x1b3c368871703e6) (w 0x6c05a845f01b6 0xa7c087810d072e 0xe4409b8346816b 0x324095802109c2)))) (q (q (q (w 0x1e3c0af89bd019a 0x2d436986d90dc2 0x1ccc06a82c7053e 0xd2400c87e30e46) (w 0x1ab200cc49d01d6 0x165c2ba40b583e6 0x68402583c681b7 0x17dc2d7404b850e)) (q (w 0x36c2ba8a990492 0x12c1a7834d06ae 0x21bc1d58189031a 0x20bc0b980928097) (w 0x21bc47a82870286 0x82a025c1890096 0x12c5be40db978e 0x6241a7818d01b6))) (q (q (w 0x1062025c05f0756 0xeb44e340db8812 0x62457d81130c9e 0x3f424482748203) (w 0x193c1d589c711ea 0x21ec0c4887f09c6 0x4de02589df0202 0x10c41cd8177105d)) (q (w 0x193c4e388f510f6 0x4040c4804b13be 0x1d0a025c3ab026e 0x271a080c04b04ee) (w 0x4b405e413782b6 0xe7c47481ff10de 0x6240ef81a915a2 0x21ec02587430202))))))) (q (q (q (q (q (q (w 0x4de07e81368287 0xf541c78b3102d5 0xdcc15a83750056 0x33b40ad8783138e) (w 0x77c0ac812d1176 0x4040c4873d02fa 0x21c045804b0e86 0x54409b81bc82a3)) (q (w 0x29a20a1c14310f6 0x5b40bd41518902 0x9240dd81cd193e 0xd44676826702f2) (w 0x203403b835906b6 0x12c08081430102 0x44c3bb417b8312 0x6240a18afb02fb))) (q (q (w 0x5420c6c0410d76 0x13740de813d01ca 0x271c57d89e70226 0x5460c48143031a) (w 0x54446d814515f5 0x50e0c4814302f6 0x2bec0a2c11302c1 0x6240a180410d76)) (q (w 0x2fe1ba80be82a3 0xecc05f843b138d 0x1e0c0a1804b0e86 0x21ec080818919da) (w 0x2f409b404b82a2 0x12c437812d02ba 0x54443d80410d76 0x286a025c1df0286)))) (q (q (q (w 0x12640a74101850e 0x40c1e58057085e 0x5843ad8dd7019a 0x139435d877b1392) (w 0xb2c0d082c2826f 0xc1c0ef8343048a 0x1c8c3988add05e6 0xee40574143850e)) (q (w 0x131c00f843702ea 0xd8c0de830f04da 0x53e020877b0236 0xffc1fb83cd0419) (w 0x29e20aec041139a 0xfea0bdc1610116 0x5ea0c4c08b06f2 0xda2033c1bd00ce))) (q (q (w 0xfdc011838b03e6 0x6dc09384bf07e6 0x1aec2018066824f 0x71a033c0410ef6) (w 0x45a0bdcb7f09da 0x71c4304117985a 0xc4c5bf418d90ce 0x1ca45ce8610838f)) (q (w 0x82e2558a68839b 0x72121c2430039 0x1ca40f8426b84d6 0xcf403e86ad0e0a) (w 0x9fc0548055061a 0x46407c80f3017a 0x9b61438b511be6 0xaa413ac2d301ad))))) (q (q (q (q (w 0x1264249824f175e 0x28e424180cb09ee 0x1f6c49a88890c5e 0xe72127c16f0fd6) (w 0x71c12742778852 0x5a442f41c789ee 0x255c4ac81c7049f 0x8a411b8342838f)) (q (w 0x89c19d82230f82 0x9a44a9428b8646 0x206420f83e1003a 0xb741a18173049a) (w 0x9b446483230516 0x24d4444816910be 0x1af4392899d140e 0x71c0b789570306))) (q (q (w 0xa5c48b41c782b6 0x9b60e3890501fa 0xfa44a984090419 0x232401789591bca) (w 0x147c129801d04da 0x245c0e3890501fa 0x71c1d6890484db 0xa2c08c824e8517)) (q (w 0x13dc127428b9192 0x2564017828a849f 0x255a127c1c7049e 0xa2e0e389050912) (w 0x1ddc14bc1130705 0x334136878f133a 0x71c48280fd049e 0x22c18441c78516)))) (q (q (q (w 0x1dc73882c8849f 0x9b60c1811d0e4a 0xa2e0e3873b1079 0x254c40c841703a9) (w 0x2522154c26904ce 0x2d2414a42dd8056 0x297c4a982f383aa 0x255c16a89490552)) (q (w 0x193c14581c7107a 0x44c08088c88553 0x1c946a088c88203 0x18b43b8895915fe) (w 0xb540d78bcb0736 0x6be0e3883d01e2 0x256400684f710bd 0x44c080802f0272))) (q (q (w 0x147c0d7842909aa 0xaa448280f105aa 0xa2c4ab83ab0136 0x1f1a006c1c7107a) (w 0x3426e80cd0b2a 0x255c16a828b0756 0x20f4154890501e2 0x241407882dd038e)) (q (w 0x71c41e828b0552 0x255c16a82f2801b 0x9a44a981c7107a 0x5b440c841712a6) (w 0x4f40ea84e510be 0x36145800d122e 0xd24096828700a1 0x24d444480eb0032)))))) (q (q (q (q (q (w 0x20f44ab849d05aa 0x19cc06e4019838e 0x33422d839107a6 0x25d43c2873301aa) (w 0xd0437286e100c6 0x5345af8e9902be 0xbe075849d05aa 0x150c066801b00d5)) (q (w 0x27443c2810f058e 0xb5437286e10daa 0xbc094888b093a 0x3400e89351112) (w 0x20f4075801912ae 0x2cc098401b838e 0x14c04486d70d76 0x286c1628bfd0e46))) (q (q (w 0x6c46480a304fa 0x3400e888901d6 0x20f44ab849d05aa 0x6448b885f038e) (w 0x4840f382f08033 0x2bfc03988c9060e 0xd144ac89db015e 0x6941c8862d09ba)) (q (w 0xedc14a813d1472 0x7449a88891ac2 0x255c24e82d5001a 0x20f407480ef0032) (w 0xa7c09f400d838e 0x6e08287d50c72 0xe5c0648789021d 0xb5414a801b0722)))) (q (q (q (w 0x20f44ab800d093a 0x13d42788935038e 0x12741db801909ee 0x4f40e3883d12ae) (w 0x71c41e8957093a 0x20f43de89568037 0x52c56e402f838e 0x1b5c4ed810d0292)) (q (w 0x1466a087230e3e 0x144464832300e5 0x6c01784f712b2 0xb5424e8019001a) (w 0x360e3883d12ae 0x66010802303f1 0x6e02c805b06dd 0xa9a011c1c31dd5))) (q (q (w 0x72017c0f508e6 0x7d400e40519e76 0x1ae56b801c80c7 0x1ce43c80491229) (w 0x215a04dc049129d 0x8b400e40b38a1a 0xac09a8924819b 0x3a612e824081ab)) (q (w 0x3be0d8807d0df9 0x592078c977121d 0x1be413880870252 0x350416482d30362) (w 0x3d60c18725050e 0x4c1a7804b0b6d 0x43612f826e8203 0x1f0a087c1671295))))) (q (q (q (q (w 0x752017c02f077a 0x5fc11e41218826 0x12244c141498302 0x225404d414b823a) (w 0x52e0a580d4829b 0x53606a84890299 0x5320d7c2a301fd 0x4ac598414d81fa)) (q (w 0x71e07e82928363 0x2df20f3c2651e71 0x13cc08141f581fa 0x11940ce410387fe) (w 0x20c74e819706ce 0x1f4382419d8562 0xdc41fa41f183e2 0x1f418c808b0806))) (q (q (w 0xea430a85390f2a 0x137426a84d70852 0x40c0ed41f98b32 0x6f404587850612) (w 0x4d608e813502de 0x230446584091ab5 0xe0455a422d919e 0x76e0ed83548483)) (q (w 0x9762a5854d16d9 0x2dbc0ba849306a9 0x3e40b141758206 0x9be14b81bc84bf) (w 0x93e08e824f0379 0x93c07c80f3015d 0x122407e826e849f 0x1fc0234271808e)))) (q (q (q (w 0xa2e0408d3280ff 0x1eec249849901a5 0x230c0b7822d02ce 0x34a116c8cb0812) (w 0x59c3e18b6f0926 0x2cb2069c25d0812 0x1a0407f84dd05ce 0x1f0a14ac1130c5e)) (q (w 0x12214bc409024e 0x367442b429f81fa 0x140405942a784b2 0x257406d892c8167) (w 0x153c2a680fe8553 0x253c3c8891c81ff 0x223449c8066858b 0x13ea033ce970ed6))) (q (q (w 0x97a16ec78102ba 0x6dc0f9425f8116 0x1aec1968379083a 0x75419b820d0766) (w 0x231c2d688c90082 0x2cc20dbc8c310da 0x135a178c4050802 0xc240ed42f38a16)) (q (w 0x257c09a810301f6 0x20a07dc88d1272 0x39dc5598e29043a 0x1240178166826b) (w 0x231c46585ad06ea 0x27340b787851186 0x61c58482d10082 0x76e22c82dc805f))))))))) (q (q (q (q (q (q (q (q (w 0x6144448db91131 0x5e418b41858302 0x7040bf80ee843b 0x3244d38e9681df) (w 0x21540b688108193 0x9400e41c192e6 0x211c0b4882485a3 0x92407a803685bb)) (q (w 0x7416481a102fe 0x1dc040808b024a 0x4740de825313a2 0xde2ac8287030e) (w 0xb1c16a81731055 0x202413382490342 0x274403b8081003a 0x233c0c3811d04a6))) (q (q (w 0xde1d581f5006e 0x208a07ac48904dd 0x211441b8825009e 0x49407782c8809f) (w 0x1cca077c2871a82 0x247c31782d5130a 0x9be5bc891d1066 0xe72186c1691961)) (q (w 0x34493430f8c5a 0x24c41b58950801b 0xed44ec817f0356 0x61c4e881e9050e) (w 0x2b22189c183140e 0x2340ed43178a1a 0x6ac127810f0f86 0x4a40bf8c2d1d86)))) (q (q (q (w 0xa1c1da89d90232 0x27440b7878503d2 0x19ac0c18a07030e 0x12e401b800d0626) (w 0x1d0453589d8821f 0x1af40878287076a 0x61c0c189d1140e 0x43e00681e9006e)) (q (w 0x76e49882a112a1 0xb9c19f80ff1289 0x6ac12a82510592 0x4a40c281db1a02) (w 0x1c9c24582da81ff 0xe0c07a8023185e 0x24a4048895f0666 0x340f480ff111a))) (q (q (w 0x61c4e8816f0fd6 0x3f40c186bd140e 0x2243bb81250226 0x7402086bb17b6) (w 0xc5c6ba84d68047 0x94419f40918a1a 0xb2461e80ff84aa 0x217442c8d010356)) (q (w 0x4a404480230122 0x1ddc5ed8b510226 0x11c00681e901fa 0x1aec00e810f02b6) (w 0x281c0c389d10082 0xdc0d28ae10306 0x76e3bb82928047 0x24444ec808901fd))))) (q (q (q (q (w 0x1dac68081ab056e 0x7a44bf812d0252 0x60c503818713a2 0xdc02086bb03b6) (w 0x8c00e810f001a 0xa942be80b48047 0x185430882090176 0x61c3e58b0905de)) (q (w 0x2ee07281830d7a 0x25442dd82951519 0x1f2c0b787eb006e 0x115421c40ff830e) (w 0x14dc087c6150c22 0x3e4184876501fe 0x4b40c387cb01fa 0x3fe0c28287024a))) (q (q (w 0x8ac2df81e50891 0x1f407785370c22 0x4746a082c90042 0x2744117818501fe) (w 0x49409481870f96 0x1f2c143811f050e 0x253a010c037030e 0x61402440ef806e)) (q (w 0x3bc07d80fd025a 0x56c02380fd01ea 0x8c012800d0042 0x1f0a010c16f0f0a) (w 0x24440b78785063e 0x47403d81c081df 0x15ec077830901f2 0x1dac67088790b76)))) (q (q (q (w 0x34096802112fe 0x5bc3dd8023004a 0x8601b80410d76 0x2a34317858504e9) (w 0x24c44a8830b0d5a 0x1d8408785371296 0x6040f681f30002 0x9fc14380bd0422)) (q (w 0x5bc3ed84b902b6 0x3be02381870f96 0x28a40ad862f1519 0x24544a8894b09c6) (w 0x2f54242813c81f7 0xa9405d86ad0902 0x7b4308833d0a9e 0xa1c05e85370422))) (q (q (w 0x61c3e58b0904fe 0x6140ad81bd01f2 0x56a05dc025001a 0x257c48c83d700ce) (w 0x3e407780fb0176 0x1ddc0de804701e6 0x8c012800d0042 0x8601b80410d76)) (q (w 0x177c1ee816914b9 0x5b426b83df131e 0x293c19a850d062e 0xdc0b787bb1296) (w 0x187c26a40678226 0xa1c29b86150852 0x61c3e5816f0f0a 0x3be09680488177)))))) (q (q (q (q (q (w 0x3fe0c08091108d 0x56c02380fd01dd 0x44c08c80ff0176 0x331205dc1a515c2) (w 0x177c0cc81931d7e 0x143418b84d707be 0x44c03380bb187a 0xb2c3f2891c80cf)) (q (w 0x137434783dd0c5a 0x5b4408841703a6 0x25fc3b58cb1066a 0x1eec3c2812d00ce) (w 0x19e01b816f0fb6 0x161461081bf01d9 0x217405486ad05a6 0x252c41d8a8d02d2))) (q (q (w 0x43c2a485370b3a 0x7b40f980010ec2 0xa1c05e82110302 0x1eec25c815b04fe) (w 0x61c3e589d102de 0x2a602381830d7a 0x20ec067816910b9 0x2ee4988885122a)) (q (w 0x54c18d8137021d 0xa9439a87d30ec2 0x184419e80010a9e 0x14dc108818103da) (w 0x1f2c13f8287017a 0x10435d8777030e 0x56c0de80f901e6 0x3e407580a90176)))) (q (q (q (w 0x1ddc0de804701e6 0x1aec010866b00ce 0x9400680370082 0x7e43e140018046) (w 0x4940948113050e 0x1e144a588851262 0x1f2c02089cd02de 0x9c2010c951030e)) (q (w 0x8e01b894f02b6 0x19e3478429061d 0x8419a850d1b3a 0x293c0898023050e) (w 0xdc492803712fe 0x19cc21940218002 0x1e4c26e81d507b6 0xbb40b4816d075e))) (q (q (w 0x60c35e828703be 0x3a43798119031a 0x8e0008037025e 0x8c658816904dd) (w 0x5340234023825a 0x2ee01b80a982b6 0x210a011c023025a 0x3ac069886502d2)) (q (w 0x1eec3c2866b0232 0xcbc17040cf82de 0x92413382050f26 0xb2403b82cb0342) (w 0x1664067811d1a82 0x33e143818713a2 0x135c6c483a90515 0x30f4286831702da))))) (q (q (q (q (w 0x27340108599019e 0x401181130082 0x382c16f8b78819f 0x137416582af1a82) (w 0x204420b81d305c2 0x1dac658833502da 0x4b401b80e9019e 0x61c4e8816f0f0a)) (q (w 0x4b405d80010046 0xea40b6806e8047 0x215c494811305e6 0xcd4033406f8232) (w 0xa1c03780b3054e 0x46442b8113025e 0x11a033c041139a 0x3c4033815b053e))) (q (q (w 0x401b802310fa 0x7c2010c021025a 0x3cc0c080550422 0x58400f827f017a) (w 0x1040de801f8d76 0x84000822f0b32 0x1560e381bc8047 0xaa2010c0210046)) (q (w 0x308c16782a304ee 0x92c61081e10386 0x43c29c81ab056e 0x52418487970eca) (w 0x1664094812502b2 0x12e40c18a070f96 0x412980fd01f2 0x740c389d1050e)))) (q (q (q (w 0x8400e803f0042 0x20440b98b788003 0x1dac53580e70592 0x274400e812d12fe) (w 0xfc1438037030e 0x6010801d0002 0x4011c1c704a5 0x482000c021003a)) (q (w 0x5a441d40218932 0x1d940878537149e 0x3e407582dd0612 0x464143803701fa) (w 0xb22033c125025a 0x1f2c033826d1ce6 0xa1c134818713a2 0x1be000800d00cf))) (q (q (w 0x58403b81b9048d 0xa1c03781430d76 0x11a037c00104d2 0x1bc0e3815b0296) (w 0xc345bc406f806e 0x1dc0dc88ae8167 0x19c0a186bb02c2 0x1122033c269050e)) (q (w 0x336c43240bb94ca 0x684163816d02e6 0x4744e88077147e 0x4640e380bd830e) (w 0x4037806700aa 0x2444a84067801a 0x6ac4988a4f06d6 0x4b44ec817f14d6))))))) (q (q (q (q (q (q (w 0x7a41da82870226 0x60c503818713a2 0x1be01b81a515c2 0x34033801d0046) (w 0x95c23c84d68047 0x924122809319ce 0x19e1658c210342 0x77c1238f310489)) (q (w 0x19c510830705da 0x9a43bf8201155a 0x3a400080b3050e 0x1e1409681130046) (w 0x1af40c389d102de 0x19e01b812f0306 0x274408e8ceb0591 0x5cc0274091830e))) (q (q (w 0x672027c28702da 0x19c02782cd15f6 0x4bc143809101d6 0x44c00082690046) (w 0x4b401b80a9006e 0xe9400f8142809f 0x8bc0118599003f 0x154027800104d2)) (q (w 0x114c09e404f809e 0xa8c1ce843908a2 0x30840f081c3031e 0x14e40d582b70496) (w 0x1e5c3b2810f0a92 0x5640a4830900fa 0x4a4096828701f2 0x61c3e589d1024a)))) (q (q (q (w 0xe1407e8183140e 0x7401f801d0b32 0xe12011c023009e 0x8e0278023038e) (w 0x34012806f0039 0x20d40758090804b 0x6ba027c26902d2 0x70c2d886ad0b72)) (q (w 0x77c17481e11842 0x8cc3f589d10496 0x5bc0c3808d067a 0x4d408b8c2d125e) (w 0x4a442b804f003a 0x249443e89210232 0x941438037025e 0x7a027c0010046))) (q (q (w 0x942cc822f04d2 0x7e02780010046 0x8c41e883111c8d 0x13c00f8135125e) (w 0x40978287004a 0x11a000c0370046 0x5a40ad8cbd0056 0x215c0e38037124a)) (q (w 0x15400080230232 0xe2c1a240018002 0x118c3e1813107f2 0x230446181b70b5a) (w 0x1044e6816f0f0a 0x3e405781591196 0x232467b801b01e6 0xa2410a401f90da))))) (q (q (q (q (w 0xea430a836f0b3e 0x137426a84d70852 0x23040db87c3117e 0x61c3e5816f0f0a) (w 0x33dc46581a515c2 0x231c464811d0032 0x6c00f80370002 0x401b88c919ee)) (q (w 0x1fa00fc113045e 0xa5c26e88bf005e 0x21b446181670f86 0x273435d816f0f0a) (w 0x8e08988cb0082 0x56c02380f5119d 0x8a012c0011182 0x401b88c1003e))) (q (q (w 0xae0b98808803f 0x3ac415802f808a 0x7e000801f037a 0x2c244648457119d) (w 0xdc46381ab030e 0x7c00e81c7009f 0xd1a02ac0011196 0x22404280678536)) (q (w 0x6f408e82c9058e 0x6ac027805500df 0x2744463801f003a 0x44658037030e) (w 0x6ac0e3806e803f 0x40c389d1118e 0x19c163404f806e 0x20240d0807b00ab)))) (q (q (q (w 0x1dc02980bd0492 0x4740128091028e 0x7413481c7037a 0x40c389d1009e) (w 0x14845f84025803e 0x230c046831506c2 0x273446488c110da 0xdc01288c70082)) (q (w 0xd14207404f8002 0x4c4057871504b6 0x6c0f182b3038a 0x23401f82b70496) (w 0x1184226838d009e 0x231c43688c30356 0x61c58488c91182 0x9467b801f0bca))) (q (q (w 0x407980f9006e 0x2e424188d0809f 0x19e744841b07fa 0x167c1a2805d015d) (w 0xff42dc820d0892 0xe342bb86030bfe 0x19c0d0844d19ba 0x741348169109a)) (q (w 0x3ac079882b009e 0x231c43688c301f2 0x61c58488c91182 0x33dc00f81a515c2) (w 0x13e0008037004a 0x6840ef80bb19b9 0x741348249048e 0x13c08e8077011a)))))) (q (q (q (q (q (w 0x2c2446488c7004a 0x7c01b8001030e 0x22402a82c8803f 0x6f2012c0530356) (w 0x230401b81c70046 0xdec0ab40238002 0x68402388bd04c2 0x74134824902b6)) (q (w 0x4744e88077004a 0x231c0c38183037a 0x71c0118001006e 0x83c03e8d268047) (w 0x56415b824b00b2 0xbaa012c0f301f2 0xa5c22c805b015e 0x118c3e18c4702ba))) (q (q (w 0x231c43688c302b2 0x232c00f85991182 0x273435d816f0f0a 0x3cc07c80370082) (w 0x5d4116404f8002 0x20ac027802e80ab 0x152017c00101d6 0x24414488cf015e)) (q (w 0x97c00e880904ce 0x474029808d138a 0x21b4461802f037a 0x7c2cc88c1118e) (w 0x1aec0b787850046 0xbe01b80010082 0x674467817511a1 0x5844d7834b0226)))) (q (q (q (w 0x213443688c31176 0x13c040802a809f 0x7c460826902d2 0x5bc3c2802f0046) (w 0x3ac41580410d76 0x9401f40238002 0x231c4368023003a 0x7c2cc8001006e)) (q (w 0x20ac16a88ce803f 0xb1c4e2880902e6 0xbc13482490342 0x61c4e880410d76) (w 0x400f811d00ee 0x600f811d0cde 0x5e4404401f8186 0x10435d801f138a))) (q (q (w 0x113c000401f8002 0x5c44e288028047 0x1aec143809104ce 0x740de81190082) (w 0x122015c00104a6 0x5dc000402f908e 0x5c40178e488093 0x4640ad80470092)) (q (w 0xdc02081bd0d76 0xae01580010972 0x8c015821d0001 0x3c0804001803e) (w 0x83200fc3530012 0x3241c3402389ba 0xae12084850912 0xbe0ea84831c2d))))) (q (q (q (q (w 0x18542148d3706dd 0x105201bc1870f96 0x9ea024c8031cc6 0xe640248e1709ee) (w 0x13e133801c8093 0x72029c1ff0039 0x91400e40558366 0x16e132801c80b3)) (q (w 0x7202ec22f040d 0x8bc04c406783fa 0x1ee0da801c80df 0x7203fc2630039) (w 0x73c00e408583ba 0x2660e8801c8123 0x72054cc550039 0x2fbc00e40b3973e))) (q (q (w 0x2ee102801c8173 0x7205ecc990039 0x364400e40c39996 0x33e69d801c8193) (w 0x37ea058c0b10039 0x80400e40d3845e 0x3be112801c81d3 0x72078cbf30039)) (q (w 0x16d400e40ff833e 0x43e1b6801c8203 0x7208bc56d0039 0x50400e41199a22) (w 0x49624d801c8243 0xf9a094c6f50039 0xdf400e412d845e 0x4d675d801c8263)))) (q (q (q (w 0x7209bc8ff0039 0xae400e4141955e 0x51e64a801c8287 0x720a5c4110039) (w 0xd9400e414d853a 0xce019801c82a7 0x72034c0690039 0x9c00e403d807a)) (q (w 0x55e676801c804f 0x720acc22f079d 0x43400e415d9d82 0x5c60fd801c821b) (w 0x720c2c2170039 0x79c00e41939a72 0x6762208058803b 0x67e2a785490c21))) (q (q (w 0x278204ac0951295 0x1e4441d41af8b86 0xb8c00041b39066 0x40a281d8836b) (w 0x2fdc3448e7c836f 0x1dc05f8047036e 0x16dc1d48119030a 0x6160008053025e)) (q (w 0x76426782191aa1 0x16dc0a68185000a 0x616000812f00a6 0xc8c204833905c1) (w 0x26740c2894b124a 0x14c097814d0306 0xaec00041858002 0x4041df82848373)))))))) (q (q (q (q (q (q (w 0x16406780550296 0x1442058d131cb2 0x6e4000814d00a6 0xb847324185830a) (w 0x327c089804f0f26 0x18c09884251432 0x4c6000832305a2 0x2fdc0dfc35d1911)) (q (w 0xc8c09883a71aa2 0xd2c1a241c18002 0x7020e1c7c307e2 0x6140e3c183133a) (w 0x13741d48d28839f 0x25442dd86810b46 0x47c01b8537129e 0x2b4409c80a304fa))) (q (q (w 0x40c387cb0352 0x253c0918964806f 0x153444c81c28147 0x1124091836f0ede) (w 0x26740b787850a6e 0x840d489910306 0x7464ee89508387 0xfb41a541c38386)) (q (w 0x2540ba848306de 0x70c446893912be 0x60c4ce816f0f0a 0x28e051895c82eb) (w 0xb4401b818d02ea 0x112201bc1df001a 0x20e1c9251d7a 0x6c0f741d39142)))) (q (q (q (w 0x1dc0b0811d016e 0xa4126820f0486 0x115c3b783a10342 0x5bc3dd85370af2) (w 0x6a44c88183133a 0x6e0ba81d1036a 0xa040658493035d 0x40c5b7899717aa)) (q (w 0x257c04a811f0426 0x1fac3c2801b1296 0x1f2c0d4899102de 0x63470c801b830e) (w 0x1e1400682d103a6 0x6140e7803702de 0x2140e48c648053 0xde0008807060a))) (q (q (w 0x205bc1c3124d 0x23c00040cb851a 0x40e18e8000811f 0x20d7c3270001) (w 0x14c00041c3864a 0x25e04b800080a7 0x209dc13b0001 0xbec00041398272)) (q (w 0x73e17b80008393 0x20e8c3210001 0xc0400041d385fa 0x776181800083b7) (w 0x20f0c2ff0001 0x18c00041e5860a 0x19e033800080c7 0x20f3c3230001))))) (q (q (q (q (w 0xbd40004115822a 0x7b617c800083d3 0x20f7ca750001 0x2dc4000406d80da) (w 0x7ce4be800083e3 0x2042c0850001 0x327c00041f99536 0x2a6054800083f7)) (q (w 0x205cc0b90001 0x1ac00041fd9e2e 0x7fe695800080d7 0x2100cc5d0001) (w 0x8d400040cf819e 0x3be0778000840b 0x2101c2030001 0xcec00042078672))) (q (q (w 0x40608080008413 0x2087c10f0001 0x464000420f976a 0x48609080008233) (w 0x2092c1250001 0x4b400041298252 0x1460288000825b 0x2108ce7d0001)) (q (w 0x7640004137826e 0x84e1d1800083b3 0x210ac3a70001 0x101c00041418282) (w 0x86650c8000842f 0x20a5c14b0001 0x54c000414d829a 0xce019800082a7)))) (q (q (q (w 0x201ec03d0001 0x9c000421d900e 0x55e0ab8000804f 0x20acc1590001) (w 0x434000415d82ba 0x5c60b88000821b 0x202fc05f0001 0x6d41304001819a)) (q (w 0x8960da8388819b 0x472012c1b50049 0x36410941b59ab2 0x51a06cc15d012e) (w 0x5fc04d414780fe 0x12e407e80cd01ea 0x8140a880170306 0x5bc3c2824109ba))) (q (q (w 0x19c0ad804705a2 0x56a00bc1850052 0x3f406a40298052 0x5f401e82d10912) (w 0x26e0238183133a 0x26a066c3ad008d 0x5e0c280170052 0x30ec2448a91129d)) (q (w 0x39e426b4029808e 0xac410d83c300b6 0x26e0338053035e 0x164411087fd032d) (w 0x70c10d805b024a 0x19c0298c65087e 0x35608681e10136 0x2b2a003c103000d)))))) (q (q (q (q (q (w 0xe640248257005a 0x51c07080c9017a 0x354003819500b6 0x111421f81510136) (w 0x1043c289870052 0xb44632842902de 0x19c00b810d03c2 0x1104674400780a6)) (q (w 0x29540fb82ae805b 0xdfc2208e5d017a 0x19c09d81510506 0x26e00b810903da) (w 0x86c052c0a50269 0x267400b810d0136 0x19c09d81510306 0x2674052409b8226))) (q (q (w 0x43404d802d0306 0x19c09d8151002e 0x1e00380530226 0x10a416884690051) (w 0x1e34003815b0426 0x44c1d6409b80a6 0x1c0ad80470136 0x19c633815c800f)) (q (w 0x26e02980070392 0x14052c0b10189 0x2f6782894e8163 0x1c00b80b10135) (w 0x249454188128137 0x10a402384690052 0x3bc0a38c6502b6 0x7240f4809b012e)))) (q (q (q (w 0x1e0298067000e 0x74c0f28441026d 0x2f140558b608053 0x12204bc00103b2) (w 0x5bc24087850062 0x1fe440940318732 0x4240c18031133a 0x9ac02d80330556)) (q (w 0x13440c580c5040e 0x4e409d81cf019e 0x1a401480970226 0x46409080e90b6e) (w 0xc60038017025e 0x380c0ff80a70405 0x16405980550296 0x23c08a8143020e))) (q (q (w 0x5c08680310052 0x11040674031800e 0xc40038017006e 0x19406f81f28063) (w 0x16476780550322 0x23c08a8143020e 0x43400380310052 0x2e40e34007802e)) (q (w 0x5e0978007010a 0x16ec06e839f12a1 0x84225849307b2 0x47c0cf81670f86) (w 0x6a4568816f0f0a 0x8605181870f96 0x6340b4816d0521 0x5bc3c281750053))))) (q (q (q (w 0x34051812f029a 0x77c097814d016e 0xa2018c007002e 0x6e0b787850036) (w 0xb4401e812f029a 0xc4097814d001a 0x6e400bc007002e 0xc601582928053)) (q (w 0xa40b78785002e 0x14c5e84017800e 0x290c0b0403383be 0xb440008077041e) (w 0x5c0c1899d0066 0x246200bc0070052 0x3ec160847508ae 0x6f40ba80470042))) (q (w 0x4c400680a30056 0x60c4ce80170226 0x1043bd816f0f0a 0x1c0d48ad11322) (w 0x10c05303be 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,129202952192046),(3,1035951074295955502),(6,15705309290),(8,98967590600851),(10,107212048482320),(11,8855473106453202681902),(12,517972787932028935),(13,343044507442832884212560479614276446461998),(14,1085494517749325870),(15,1925315),(16,594280740356625510494676721710),(17,14831853648),(18,3911173640228849278999),(19,9597550638),(22,76171219020333934196359214),(23,1134990675491291165),(24,106394770366087587490054241),(27,8634062608283288363054),(28,9335115480016474161266),(29,15100739607),(31,385050),(32,428),(33,131956496031856),(34,213009),(35,1753174),(37,94018043199622),(38,1753105),(39,11879456814),(40,13020536878),(41,15771983918),(44,96768433111086),(46,1053936882281431087),(47,2072807),(48,12766687287315840819219),(49,11611234350),(51,11476754478),(53,95118091730990),(54,93468824330354),(55,78624343506991),(56,1035907082354024490),(57,8486484121303363805206),(58,130302598029450),(60,264949393471234821048244518918),(61,127004935774254),(62,1823976541990764550),(63,97318121644078),(65,1139543212648005808),(66,84671724412974),(72,7158147446950402867246),(74,8855491124144945102947),(76,98967925874734),(80,82215848109282772222312456),(82,1085465926285811758),(83,15235440754),(84,873801693615439918),(86,6493907013966452818001),(87,1841990940500246534),(90,247603725516224686323537100806),(92,1058470171876868142),(93,98967925932078),(94,1053968764695896163),(95,56630687907854),(96,15235178610),(97,128104447197230),(98,98968060182643),(99,91282754853966965561966606),(100,792726452680319022),(101,12148170899),(102,1753114),(105,1080963428250681391),(107,1693419988130267192),(108,4584366846801696243785426157846574),(109,986403774699151374),(111,14161436786),(113,1657386792527724592),(115,62129319567377),(116,1058470171943985198),(118,1657386792527921200),(120,1049465168827072558),(123,114852565094406983399596124),(127,810742502202130478),(128,129204562903086),(129,1548469),(130,1824012830304206920),(131,98968060395688),(132,15436791923),(133,6912598058),(134,132506587602990),(135,1058470168857100334),(136,103366241181872),(139,58639396270920619204329518),(140,129758144512046),(142,180238),(143,916151800253308249208303517746),(145,4612203994514123972650),(147,55501069840784209811181177627587395611),(148,1139543212648120366),(150,128657558495279),(151,15436898419),(153,83572547854352),(158,6510313560),(159,3758506006),(160,1058470171877122094),(161,1085466478256726062),(162,19194404878),(164,166029410197518),(165,71031549932690281230909486),(167,19109822904853084104540081897697722397),(169,1135036314149830702),(170,4612231017211802509372),(171,15772180526),(172,1139539360531972143),(173,1761394),(174,873792345753042990),(178,1745010702),(179,7584096344),(181,47834259308566),(183,413),(184,7158183462000640540718),(189,47152719195987749615919164),(193,432),(195,420),(196,183625354657799),(197,873796743799586950),(198,1135039057962623004),(199,14905419600110310195234),(201,127005002899502),(205,1013429227600052418),(206,132502561013806),(207,203417369485362),(210,416),(211,712751),(212,424),(214,58830046847058),(216,2028466291749516060052333485318150),(217,846820508149292975717028659222),(218,14362542094),(219,1288122961715159054),(220,2072690),(221,126455112851590),(222,213014),(223,626470204061502298493289644147),(224,86447531235939851487305774),(230,33800682143498843958459825928895303099596692357154),(232,1548445),(234,6510280784),(236,93468824322163),(237,12617859226),(238,103366039781530),(240,12617924762),(242,11946770586),(243,2072765),(244,12685041835),(247,12416622746),(248,9298240006267967193242),(250,1892375),(252,16979935386),(253,16980050096),(254,129203757498414),(255,129207314825355),(256,120410080772243),(260,103366173999219),(261,1013428126745829526),(262,6510313552),(263,11409793178),(264,120960977658003),(266,139099832139891),(267,12147966066),(268,16980000922),(269,98967590625448),(270,12148097178),(271,76171219020333935068840108),(274,896300930824261701660527640582),(275,1139540460714754163),(276,76473413581726354863652979),(283,132503232192683),(287,72846082621489861283414185),(293,56628070440974),(300,1139534415481421978),(302,202317723639905),(327,139104395567219),(329,933974),(346,481941791085092944),(347,56628003291150),(350,103915862507635),(354,103371644061175398013788182),(360,128657893621806),(363,247614305093047990154204168202),(364,123709487775768),(370,1824007879146037254),(376,2292159900726768337505959981170694),(404,1139543211977056371),(405,123705527336976),(406,117269752556264099083411545),(408,70730241085215083955568755),(414,213857293492234),(431,563013182521303127),(439,58830449360938),(462,63779392602162),(469,1892466),(470,712730),(471,131951596675164),(472,1269807),(477,123155503644722),(480,48384350765078),(482,1035924682728341550),(497,9298244509318241452204),(526,6107512851),(540,12470404365078758055954),(544,16174686254),(548,517973337956999210),(549,8486484121854327742506),(551,1843223),(555,108203325485551235583762470),(563,1711498163213279348),(566,15503392791),(577,68725986951197),(598,3481903),(668,194620672491619),(707,13282160193960348811304),(832,563016481593196636),(861,3514655),(868,3514641),(897,1010267275345448851108805279782),(931,1080944184179867760),(940,15975673094831216148526),(943,3187027),(955,19193847834),(957,3514715),(966,15705358563),(987,916151799441246122774821748752),(993,193521630584924),(997,3449203),(1003,1080943082922696719),(1063,199027308847139),(1204,130304208887976),(1207,1035951067181686880),(1219,3514711),(1224,3481959),(1230,3547423),(1236,96768164479022),(1250,19193315345),(1254,3514703),(1256,3449143),(1267,14765744323),(1278,1135026960918650973),(1354,13651153631026661179442),(1363,129207784136843),(1369,1139543212648317098),(1384,3481963),(1391,19194306647),(1392,3416427),(1428,563016481593032760),(1501,14020088512500852293692),(1514,1612355193965133865),(1517,19193847822),(1528,1504261105521393678),(1533,157236269916174),(1542,873796744135131270),(1545,1135039063399309484),(1560,129207784546474),(1568,9335137998562622144688),(1586,1053962723422060682),(1592,702645111263797276),(1593,981868288160776281),(1597,126456253702278),(1600,8634062633022300250250),(1603,1135026963334570077),(1633,126458133012614),(1640,157233317101590),(1660,1135033558256984169),(1687,103367622207080622914215958),(1708,14362542103),(1717,1035911480333361175),(1784,13208386729564038815791),(1787,1139544862251368629),(1806,9298239962828600221777),(1836,11879653422),(1838,132503769120814),(1879,157236269916185),(1880,1288115265536458843),(1895,96768432914478),(1921,12765664862997775466522),(1926,93469629595694),(1945,121510666264731)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576592 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1f0a014caa70171 0x70400d895d13fa 0x1e140c1899d001a 0x4bc014802102de) (w 0xc200dc007002e 0x1c0b787850372 0x6840fe401b8036 0x26440b0856500ee)) (q (w 0x14d40c181a9133a 0x249408982d10052 0x5c00d892912de 0x21405c4017800e) (w 0x213c093401b8052 0x267420481670f86 0x27340b787850306 0x9740d48ad10082))) (q (q (w 0x402010c16f0f76 0x4bc06080391e66 0x14c55985d10252 0x6e097801a8053) (w 0x2ac06081170201 0xf1430180350282 0x11040ce815301e2 0x1c00d802900a6)) (q (w 0x53c4334029802e 0x124c44c891f128a 0x321c09e8bbb0932 0x30c18381d1004e) (w 0x3410f83e31cba 0x5bc3f58441005a 0x16e40ef844a804f 0x79c0068c410152)))) (q (q (q (w 0x11040148007002e 0x9a015c1b9002e 0x1c0158017021a 0x2b7c02340078052) (w 0xb41f1815b0186 0x60c4ce810d0882 0xa400b802b000e 0x892003c02905a2)) (q (w 0x5e1d985370312 0x572013c03b0239 0x8fa014c0531902 0x96427e8c1300fe) (w 0x111410880110126 0x46188119021e 0xa401b81d9043a 0x4bc0038109010a))) (q (q (w 0x3fc04c80c88053 0x2714099813e8057 0x5dc0f0803b04fa 0xc602086bb0206) (w 0x9e0bb8077004d 0x1c0bc80310056 0xa400281d900c6 0x7fc05380e88053)) (q (w 0xd404c80588067 0x410e80330296 0x19c06c400180a6 0x3c340e580fe8067) (w 0xd610e806b1d9e 0xcc01bc0df03c9 0xe601480010f1a 0xe426d80650069))))) (q (q (q (q (w 0xcc03681e50316 0xce01480010f1a 0x18c01ac2170055 0x6d201cc0290066) (w 0x56c01c807702ee 0x319401b80070052 0xa400080330006 0x32c0f482288003)) (q (w 0x330c11f40038432 0x303410d814308fe 0x66c10c80cb01a2 0x57400183290212) (w 0x19c03180070036 0x86415e81be8007 0xa405282188053 0x400d8003000a))) (q (q (w 0x31ec4d4400380c6 0x48c48b40298686 0x632019c915123e 0x5dc0e882d91d5e) (w 0xcc02086bb0052 0x77c001815d0086 0xa600080070036 0xc605d804f0061)) (q (w 0x58a014c0070052 0xa401bc077089e 0xa600380410d76 0x5a41628d2f0365) (w 0x1ddc08d818d01fa 0x261c35d8029008e 0x57402180330082 0x1c00d81df0006)))) (q (q (q (w 0x24c06140298002 0x1104016817907c6 0xc03380630052 0xe00080070036) (w 0xac08181ef0685 0xaf408880c48037 0xc4031801a8053 0xc02086bb006e)) (q (w 0x6ec7864003800e 0x6e0138ecf1cb2 0xc00d800503b1 0x2041954003800e) (w 0x1cc08e81bd0236 0x7440ad80471ab2 0x4001817702e2 0x1dc0da4001800e))) (q (q (w 0x5dc000803502b6 0x60318003000e 0x9f40c187590525 0x874036809103ca) (w 0x6001800103ca 0x44c003844f0379 0x1dc4d440018002 0x1e3db880e8007)) (q (w 0x2f6c03d8e590005 0x11c03181030436 0x1aec0f080010c9e 0x1a001c1e50082) (w 0xcc4014804f009a 0xc033827d0c9e 0x61c3e5800100be 0x5cc236400780a6)))))) (q (q (q (q (q (w 0x26a403b8093023a 0x32c10d807b1cb2 0x19c0318007000a 0x41d580010006) (w 0x76402880108007 0xc0008193043a 0x85410e81068007 0x400183aa800f)) (q (w 0x1e00381e48007 0x44c000864f0199 0x139463940018006 0xe10681d518e2) (w 0x7ec00181d70159 0x5b413983bb00ea 0x234063400382e6 0xa008c1a9095a))) (q (q (w 0x804037801102f2 0x25a4111805d0b56 0x79c0ef8001044e 0x9f4062800b000a) (w 0x3ac448e40038432 0xebc70e802e800b 0x6c08589248037 0x40bc818d02e6)) (q (w 0x77c0b680108037 0x77c00d8010804f 0xe0008003004e 0xc0fc812f03e1) (w 0x5540bd89168023 0x253c073881e8037 0x256467c8df0804f 0x6e00d802b92a2)))) (q (q (q (w 0x2fec48c4027804e 0x7440c680270fae 0x264402086bb060e 0x6c00240278352) (w 0x4b413e8173023e 0x8240ec81e5060e 0x10435d81f9041e 0x61c3e581a91322)) (q (w 0x7640968026800b 0x4400281f90412 0x582001c0030002 0x172002c11d004a) (w 0x8dc06280830016 0x7e410c81e7051e 0x2005c0030002 0x23400240118216))) (q (q (w 0x166400080110302 0x282008c0410d76 0x15dc241809d013e 0x35c492885d102e) (w 0xafc0bb816902e6 0x47411c823d1ad6 0x5bc3ed80410d92 0x200dc1a9095a)) (q (w 0x119c0ed4025811a 0x9400d81df0b62 0x444a789510c5e 0x4bc000816f0fd6) (w 0x12008c0030016 0x12b402086bb0292 0x6e04680058352 0x9e14082cf0585))))) (q (q (q (q (w 0x1f45ea854b031d 0x7ac0f185371be2 0xadc00280f301f2 0x2644256811d0292) (w 0x27440d580270352 0x4046802d830e 0x7ac0578702805f 0xadc07980f9038a)) (q (w 0x6ac2b2811d0496 0x255c04681a91322 0x17940178895017a 0xb9421c402f8002) (w 0x161c3d087a50ebe 0x35c1ce8451072a 0x68c15f82c11652 0x3e4317816f0fb6))) (q (q (w 0xb4c0e280d68063 0x9c11d823d00f2 0x58407980f90062 0x10435d811d17b6) (w 0x6a4256816f0fb6 0x24c4442818713a2 0x2544046862f1292 0x1794000802f129e)) (q (w 0x170c02b80b4804f 0xadc224836f0032 0xc00880268033 0x1e400c40038016) (w 0x93404682388017 0x412008c1df03f6 0x1e542c1845307a6 0x14e407180ed0d02)))) (q (q (q (w 0x73430882510b92 0x5bc3dd862f152a 0x61c3e5819f13a2 0x22144a58951129e) (w 0x9f400882990036 0x40c10e81ef03c2 0x40d484ad0006 0xab46fb40118b32)) (q (w 0x3200cc19902b2 0x6e091881902f2 0x340b984571085 0xa422780eb01a6) (w 0x77413e80cb0592 0xac073801b03be 0x61c4e881a91322 0x360d580190206))) (q (q (w 0x2f5414480890015 0x2544a9811f005a 0x223449c895d12be 0x6a44c88299001a) (w 0x2e00c81870f96 0x168c1d484d70895 0x13742dd81a915a2 0x252c4a8894901ee)) (q (w 0x872006c16f0fd6 0x2c4a7800d03be 0xc00080110032 0x93413c80708017) (w 0x7840ef80cb0052 0xc000810303b6 0xfc00040038016 0x472001c0030226))))))) (q (q (q (q (q (w 0xc012800b83ea 0x11c0d380008007 0x24000c00302b6 0x261a880008007) (w 0x2006c00f0001 0xd3c000400f8026 0x4e43880008023 0x12a00cc8df0001)) (q (w 0x6e0068003001e 0x400480db11b5 0x241d884da804b 0xeb446a40278022) (w 0x426d81130c9e 0x2a014c0090022 0x11641e0400b811a 0xddc16b81b1035a))) (q (q (w 0xfec09584050802 0x3f41d9816517e2 0x261c35d8061139a 0x6400980410ef6) (w 0x3b3c02780148057 0xac016c0770102 0x55c32788e911aa 0x1d1c01488d70016)) (q (w 0x3400d80030002 0x7c000400b801e 0x27345f88004803f 0x9446b84090082) (w 0x2c472874711b6 0x3c001800d0002 0x560bc8014800b 0x14001800101ce)))) (q (q (q (w 0x2c4728747011a 0x3c001800d0002 0x945f888d6800b 0x9600088db0812) (w 0x446d802313cd 0x57c19e832c8047 0x235c0b3820d0042 0x273401280870046)) (q (w 0x236c20480410d76 0x140ab88e90e8e 0x3400080190026 0x52010c00f0006) (w 0x426d8113008a 0x5600880090006 0x474072820b0075 0x8e000802b11aa))) (q (q (w 0x235420e801702b5 0x6945708041139a 0x40ab88e90766 0xad4178816a802f) (w 0x22c00b80fd06ea 0x55c4748023010e 0x4c00c801511ae 0x1d1c00280210002)) (q (w 0x3c000800b11ca 0x56a002c003001a 0x235402086bb036e 0x2e000801b001e) (w 0x6c001802d0001 0x440a284da8007 0x23400540098012 0x334408981d8801b))))) (q (q (w 0x2fc47280fd0756 0x1aec01388d70766 0x23a4046800d0082 0x400d800f003e) (w 0x34001800a801b 0x23e408980068017 0x741d5835f1e06 0x2fc405f83fd11ca)) (q (w 0x1dec00488d70766 0x2c02086bb139a 0x7c474800d0006 0x801b000a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h15 h27 h31 h39 h55 h59 h61 h80 h95 h96 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2576592 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3895,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1065,(R u39 Z2014 39),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4002,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,(R u27 Z1239 27),Z2223,Z3203⟩,⟨⟨Z542,Z4117,Z542,Z542⟩,(R (R Z1497 u95 95) u125 125),Z2358,Z3521⟩,⟨(R u18 (R u1 Z836 1) 18),Z1782,Z2656,Z3749⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3917,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1108 82),Z2056,Z2948⟩,⟨⟨(R Z374 u16 16),Z4021,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u18 Z1299 18),Z2244,(R u63 Z3272 63)⟩,⟨⟨Z626,Z4133,Z626,Z626⟩,(R u96 Z1529 96),Z2446,Z3575⟩,⟨Z917,(R u98 Z1836 98),(R (R Z2722 u55 55) u61 61),Z3793⟩⟩,⟨⟨⟨Z146,Z3937,Z146,Z146⟩,Z1158,Z2096,Z3010⟩,⟨⟨(R u1 Z426 1),Z4056,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u27 Z1355 27),Z2294,Z3343⟩,⟨⟨(R Z666 u79 79),(R Z4149 u124 124),(R Z666 u79 79),(R Z666 u79 79)⟩,(R u96 (R u80 Z1649 80) 96),Z2537,Z3632⟩,⟨(R u18 Z972 18),(R Z1900 u103 103),Z2761,Z3830⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3957,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1213 96),(R u98 Z2145 98),(R Z3092 u59 59)⟩,⟨⟨(R Z510 u66 66),Z4090,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1444 u91 91) u124 124),Z2331,Z3460⟩,⟨⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R Z4165 u124 124),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,(R u98 Z1737 98),Z2610,Z3703⟩,⟨Z1025,(R u98 Z1942 98),Z2804,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3902,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1074,(R u39 Z2019 39),Z2921⟩,⟨⟨(R u15 Z317 15),Z4007,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u27 Z1251 27),Z2229,Z3223⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4121,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,Z1506,Z2363,Z3536⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1800 34),Z2671,Z3760⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3922,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1120 82),Z2064,Z2958⟩,⟨⟨(R Z379 u16 16),Z4026,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u82 Z1319 82),Z2254,Z3319⟩,⟨⟨(R u15 Z632 15),Z4137,(R u15 Z632 15),(R u15 Z632 15)⟩,Z1535,(R (R Z2460 u16 16) u47 47),Z3589⟩,⟨(R u27 Z934 27),Z1852,Z2733,Z3803⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3942,(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R Z1180 u95 95) u119 119),Z2112,(R Z3017 u124 124)⟩,⟨⟨(R u65 Z443 65),Z4060,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R Z2302 u47 47) u61 61),Z3397⟩,⟨⟨Z678,Z4153,Z678,Z678⟩,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2551 18) 34),Z3639⟩,⟨(R u18 Z986 18),Z1905,Z2768,Z3835⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3981,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1217 96),(R u98 Z2157 98),(R Z3096 u59 59)⟩,⟨⟨(R u27 Z515 27),Z4094,(R u27 Z515 27),(R u27 Z515 27)⟩,Z1455,Z2336,Z3465⟩,⟨(R u96 (R u80 Z815 80) 96),(R u98 (R Z1745 u66 66) 98),(R (R Z2620 u55 55) u59 59),Z3718⟩,⟨Z1038,(R u98 Z1950 98),Z2872,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3908,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1081 18),Z2027,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z332,Z4011,Z332,Z332⟩,Z1280,Z2233,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z615,Z4125,Z615,Z615⟩,Z1510,Z2368,Z3542⟩,⟨(R u82 Z901 82),(R u34 Z1811 34),Z2692,Z3765⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3929,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1130,Z2076,Z2968⟩,⟨⟨(R u1 Z408 1),Z4030,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1328 82),(R Z2270 u124 124),Z3325⟩,⟨⟨Z643,Z4141,Z643,Z643⟩,(R u96 Z1540 96),(R u80 Z2479 80),Z3595⟩,⟨Z940,Z1860,(R (R Z2748 u119 119) u125 125),Z3809⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3948,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1186,(R u34 Z2119 34),(R (R u123 (R Z3068 u91 91) 123) u124 124)⟩,⟨⟨(R u65 Z452 65),Z4064,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u27 Z1402 27),Z2320,Z3417⟩,⟨⟨(R Z694 u16 16),Z4157,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u98 (R u65 Z1694 65) 98),(R u98 (R u82 Z2577 82) 98),Z3670⟩,⟨(R u82 Z1007 82),(R u34 Z1912 34),Z2781,Z3841⟩⟩,⟨⟨⟨Z262,Z3990,Z262,Z262⟩,Z1224,Z2174,Z3194⟩,⟨⟨(R u27 Z522 27),Z4098,(R u27 Z522 27),(R u27 Z522 27)⟩,(R (R Z1471 u31 31) u61 61),Z2342,Z3491⟩,⟨(R u96 (R u80 Z819 80) 96),(R u39 Z1753 39),(R u123 Z2635 123),Z3724⟩,⟨Z1046,(R u39 Z1971 39),(R Z2883 u55 55),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3913,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1089 18),Z2051,(R u123 Z2941 123)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4015,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1288,Z2240,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z621 15),Z4129,(R u15 Z621 15),(R u15 Z621 15)⟩,(R Z1522 u32 32),Z2375,Z3559⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),Z2700,Z3787⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3933,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1153 u31 31) u55 55),Z2086,Z2990⟩,⟨⟨(R u1 Z420 1),Z4051,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1337,Z2276,Z3335⟩,⟨⟨Z654,Z4145,Z654,Z654⟩,Z1546,Z2511,Z3602⟩,⟨(R Z964 u91 91),Z1872,Z2753,Z3823⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3953,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1198,(R u34 Z2128 34),Z3087⟩,⟨⟨Z472,Z4085,Z472,Z472⟩,Z1414,(R Z2327 u125 125),Z3439⟩,⟨⟨(R u15 Z735 15),Z4161,(R u15 Z735 15),(R u15 Z735 15)⟩,(R u98 Z1731 98),Z2594,Z3684⟩,⟨(R u82 Z1011 82),(R u34 Z1922 34),Z2788,Z3854⟩⟩,⟨⟨⟨(R u15 Z302 15),Z3997,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u96 Z1228 96),(R (R Z2195 u47 47) u59 59),(R Z3199 u61 61)⟩,⟨⟨(R u27 (R u15 Z529 15) 27),Z4102,(R u27 (R u15 Z529 15) 27),(R u27 (R u15 Z529 15) 27)⟩,Z1481,Z2348,Z3500⟩,⟨(R u96 (R u80 Z823 80) 96),(R u39 Z1765 39),Z2652,Z3738⟩,⟨Z1057,(R (R (R u39 Z1983 39) u47 47) u55 55),Z2901,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3896,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1069,(R u39 Z2016 39),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u39 Z310 39),Z4003,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1242,Z2224,Z3220⟩,⟨⟨Z547,Z4118,Z547,Z547⟩,(R Z1498 u125 125),Z2359,Z3522⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1794 u103 103),Z2664,Z3756⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3918,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1109 82),Z2057,(R u123 Z2952 123)⟩,⟨⟨(R Z375 u16 16),Z4023,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u18 Z1303 18),Z2245,(R Z3290 u32 32)⟩,⟨⟨Z628,Z4134,Z628,Z628⟩,(R u96 Z1530 96),(R Z2456 u47 47),Z3578⟩,⟨(R u27 Z922 27),(R u98 Z1837 98),(R (R Z2724 u55 55) u61 61),Z3794⟩⟩,⟨⟨⟨Z158,(R Z3938 u124 124),Z158,Z158⟩,(R Z1176 u95 95),Z2102,(R Z3013 u124 124)⟩,⟨⟨Z429,Z4057,Z429,Z429⟩,(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R Z2297 u47 47) u61 61),Z3351⟩,⟨⟨(R Z667 u79 79),(R Z4150 u124 124),(R Z667 u79 79),(R Z667 u79 79)⟩,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2538,Z3633⟩,⟨(R u18 Z981 18),(R Z1901 u103 103),Z2762,Z3831⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3958,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1214,(R u98 Z2148 98),(R Z3093 u59 59)⟩,⟨⟨(R Z511 u66 66),Z4091,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1447,Z2332,Z3462⟩,⟨⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z4166,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,(R u98 Z1739 98),(R (R Z2615 u55 55) u59 59),Z3704⟩,⟨Z1027,(R u98 Z1943 98),Z2805,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3904,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1075,(R u39 Z2020 39),Z2922⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4008,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1260,Z2230,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z565,(R Z4122 u124 124),Z565,Z565⟩,Z1507,Z2364,Z3538⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1801 34),Z2673,Z3762⟩⟩,⟨⟨⟨Z113,Z3924,Z113,Z113⟩,(R u82 Z1121 82),Z2065,(R Z2963 u125 125)⟩,⟨⟨(R u80 Z388 80),Z4027,(R u80 Z388 80),(R u80 Z388 80)⟩,(R u82 Z1322 82),Z2256,Z3321⟩,⟨⟨(R u15 Z633 15),Z4138,(R u15 Z633 15),(R u15 Z633 15)⟩,Z1536,(R Z2461 u16 16),Z3591⟩,⟨(R u27 Z935 27),(R u39 Z1854 39),Z2736,Z3805⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3943,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1181 u95 95) u119 119),Z2114,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u65 Z446 65),Z4061,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1394,Z2307,Z3399⟩,⟨⟨Z690,Z4154,Z690,Z690⟩,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2557 18) 34),Z3641⟩,⟨(R u82 Z997 82),(R u34 Z1906 34),Z2776,Z3837⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3982,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1218,(R u98 Z2160 98),Z3177⟩,⟨⟨(R u27 (R u15 Z518 15) 27),Z4095,(R u27 (R u15 Z518 15) 27),(R u27 (R u15 Z518 15) 27)⟩,Z1464,Z2337,Z3467⟩,⟨(R u80 Z816 80),Z1746,(R u123 Z2622 123),Z3719⟩,⟨Z1039,(R u39 Z1959 39),(R Z2880 u55 55),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3909,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1082 18),Z2028,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4012,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R Z1282 u91 91),Z2235,(R Z3229 u128 128)⟩,⟨⟨Z618,Z4126,Z618,Z618⟩,Z1519,Z2369,Z3543⟩,⟨(R u82 Z906 82),(R u34 Z1812 34),(R Z2695 u124 124),Z3771⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3930,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1135,Z2077,Z2969⟩,⟨⟨(R u1 Z411 1),Z4031,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1329 82),(R Z2272 u124 124),Z3327⟩,⟨⟨Z650,Z4142,Z650,Z650⟩,(R u96 Z1541 96),(R (R Z2482 u111 111) u128 128),Z3596⟩,⟨Z949,(R u39 Z1866 39),(R (R Z2750 u119 119) u125 125),Z3813⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3950,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1188,(R u34 Z2122 34),Z3082⟩,⟨⟨Z455,Z4081,Z455,Z455⟩,(R u27 Z1403 27),(R (R Z2323 u111 111) u125 125),Z3432⟩,⟨⟨(R Z695 u16 16),Z4158,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u98 (R u65 Z1695 65) 98),(R u98 (R u82 Z2583 82) 98),Z3680⟩,⟨(R u82 Z1008 82),(R u34 Z1916 34),Z2782,Z3842⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3992,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u96 Z1225 96),Z2179,Z3196⟩,⟨⟨(R u27 (R u15 Z524 15) 27),(R Z4099 u124 124),(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z524 15) 27)⟩,(R (R Z1473 u31 31) u61 61),Z2343,Z3493⟩,⟨(R u96 (R u80 Z820 80) 96),Z1754,(R u123 Z2640 123),Z3729⟩,⟨Z1048,(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z2884 u55 55),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3914,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1094 18),Z2053,(R u123 Z2942 123)⟩,⟨⟨Z353,Z4016,Z353,Z353⟩,(R u18 Z1290 18),Z2241,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z622 15),Z4130,(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z1526 u32 32),Z2377,Z3560⟩,⟨(R u82 Z912 82),(R u98 Z1827 98),Z2706,Z3789⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3934,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1154 u31 31) u55 55),Z2088,Z2991⟩,⟨⟨(R u1 Z421 1),Z4052,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u27 Z1343 27),Z2281,Z3337⟩,⟨⟨Z663,Z4146,Z663,Z663⟩,Z1551,Z2512,Z3604⟩,⟨(R Z967 u91 91),Z1877,Z2755,Z3826⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3954,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1208 u32 32),(R u34 Z2134 34),Z3089⟩,⟨⟨(R Z484 u2 2),Z4086,(R Z484 u2 2),(R Z484 u2 2)⟩,(R Z1420 u32 32),(R (R Z2328 u111 111) u125 125),Z3445⟩,⟨⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z4162,(R (R (R u15 Z745 15) u16 16) u31 31),(R (R (R u15 Z745 15) u16 16) u31 31)⟩,(R u98 Z1732 98),Z2597,Z3686⟩,⟨(R u82 Z1012 82),(R u98 Z1932 98),Z2793,Z3858⟩⟩,⟨⟨⟨(R u15 Z305 15),Z3998,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1231,(R (R Z2196 u47 47) u59 59),(R Z3200 u61 61)⟩,⟨⟨(R u15 Z530 15),Z4114,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1490,Z2354,Z3503⟩,⟨(R u80 (R Z825 u79 79) 80),Z1766,Z2653,Z3739⟩,⟨Z1058,(R (R (R u39 Z1984 39) u47 47) u55 55),Z2904,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3899,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1070,(R u39 Z2017 39),(R Z2911 u128 128)⟩,⟨⟨(R u15 Z314 15),Z4005,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u27 Z1247 27),Z2226,Z3221⟩,⟨⟨(R (R Z561 u79 79) u91 91),Z4119,(R (R Z561 u79 79) u91 91),(R (R Z561 u79 79) u91 91)⟩,(R (R Z1499 u95 95) u125 125),Z2361,Z3524⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1795 u103 103),Z2665,Z3758⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3920,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1113 82),(R Z2059 u103 103),(R u123 Z2953 123)⟩,⟨⟨(R Z377 u16 16),Z4024,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u18 Z1306 18),Z2250,Z3317⟩,⟨⟨(R u15 Z630 15),Z4135,(R u15 Z630 15),(R u15 Z630 15)⟩,Z1532,(R (R Z2458 u16 16) u47 47),Z3579⟩,⟨Z924,(R u98 Z1839 98),(R (R Z2726 u55 55) u61 61),Z3799⟩⟩,⟨⟨⟨Z159,Z3939,Z159,Z159⟩,(R (R Z1177 u95 95) u119 119),Z2103,(R Z3015 u124 124)⟩,⟨⟨(R u65 Z440 65),Z4058,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R Z2299 u47 47) u61 61),Z3363⟩,⟨⟨(R Z668 u79 79),Z4151,(R Z668 u79 79),(R Z668 u79 79)⟩,(R u34 (R u1 Z1663 1) 34),Z2539,Z3635⟩,⟨(R u18 Z983 18),Z1903,Z2763,Z3832⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3959 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1215,(R u98 Z2151 98),(R Z3094 u59 59)⟩,⟨⟨Z512,Z4092,Z512,Z512⟩,Z1452,Z2333,Z3463⟩,⟨⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R Z4167 u124 124),(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,(R u98 Z1740 98),(R (R Z2616 u55 55) u59 59),Z3706⟩,⟨Z1032,(R u98 Z1944 98),Z2859,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3905,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1076,(R u39 Z2021 39),Z2932⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4009,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1267,Z2231,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z588 u16 16),Z4123,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1508,Z2365,Z3539⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1802 34),Z2679,Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3926,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1126,Z2067,Z2965⟩,⟨⟨Z402,Z4028,Z402,Z402⟩,(R u82 Z1323 82),Z2258,Z3323⟩,⟨⟨(R u15 Z634 15),(R Z4139 u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u96 Z1538 96),(R u80 Z2474 80),Z3593⟩,⟨Z936,(R u39 Z1855 39),Z2745,Z3806⟩⟩,⟨⟨⟨Z194,Z3945,Z194,Z194⟩,Z1182,Z2115,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u65 Z449 65),Z4062,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u27 Z1397 27),Z2309,Z3405⟩,⟨⟨(R Z692 u16 16),Z4155,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2560 18) 34),Z3644⟩,⟨(R u82 Z998 82),(R u34 Z1910 34),Z2778,Z3839⟩⟩,⟨⟨⟨Z249,Z3985,Z249,Z249⟩,(R u96 Z1222 96),Z2166,Z3189⟩,⟨⟨(R u15 Z519 15),Z4096,(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z1469 u31 31) u61 61),Z2339,Z3488⟩,⟨(R u96 (R u80 Z817 80) 96),(R u39 Z1751 39),Z2624,Z3721⟩,⟨Z1043,(R u39 Z1962 39),(R Z2881 u55 55),Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3911,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1083 18),Z2030,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4013 u124 124),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R Z1283 u91 91),Z2236,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u15 Z619 15),Z4127,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1520,Z2371,Z3545⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),(R Z2697 u124 124),Z3773⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3931,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1141,Z2080,Z2977⟩,⟨⟨(R u1 Z414 1),(R Z4032 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1332 82),(R Z2273 u124 124),Z3328⟩,⟨⟨Z651,Z4143,Z651,Z651⟩,(R u96 Z1542 96),Z2488,Z3598⟩,⟨Z950,(R u39 Z1867 39),(R Z2751 u125 125),Z3816⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3951,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1189,(R u34 Z2125 34),Z3084⟩,⟨⟨Z460,Z4082,Z460,Z460⟩,(R u27 Z1404 27),(R (R Z2325 u111 111) u125 125),Z3434⟩,⟨⟨(R u80 Z700 80),Z4159,(R u80 Z700 80),(R u80 Z700 80)⟩,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2586 82) 98),Z3682⟩,⟨(R u82 Z1009 82),(R u34 Z1917 34),Z2783,Z3848⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3995,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u96 Z1226 96),(R (R Z2191 u47 47) u59 59),Z3197⟩,⟨⟨(R u15 Z525 15),(R Z4100 u124 124),(R u15 Z525 15),(R u15 Z525 15)⟩,Z1478,Z2344,Z3495⟩,⟨(R u80 Z821 80),(R u39 Z1763 39),(R Z2643 u119 119),Z3733⟩,⟨Z1051,(R (R u39 Z1980 39) u47 47),Z2897,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3915,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1103 82),Z2054,Z2946⟩,⟨⟨Z369,Z4018,Z369,Z369⟩,(R u18 Z1293 18),Z2242,(R u63 Z3269 63)⟩,⟨⟨Z624,(R Z4131 u124 124),Z624,Z624⟩,(R u96 Z1527 96),Z2381,Z3572⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),Z2707,Z3791⟩⟩,⟨⟨⟨Z139,Z3935,Z139,Z139⟩,(R (R Z1155 u31 31) u55 55),Z2089,Z2997⟩,⟨⟨(R u1 Z423 1),Z4054,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u27 Z1344 27),Z2283,Z3339⟩,⟨⟨Z664,Z4147,Z664,Z664⟩,(R u96 (R u80 Z1644 80) 96),Z2513,Z3613⟩,⟨Z970,Z1886,Z2756,Z3828⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3955,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u96 Z1210 96),(R u34 Z2135 34),Z3090⟩,⟨⟨Z486,Z4088,Z486,Z486⟩,(R u96 Z1432 96),Z2329,Z3452⟩,⟨⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R Z4163 u124 124),(R (R (R u15 Z746 15) u16 16) u47 47),(R (R (R u15 Z746 15) u16 16) u47 47)⟩,(R u98 Z1735 98),Z2598,Z3688⟩,⟨Z1021,(R u98 Z1936 98),Z2794,Z3860⟩⟩,⟨⟨⟨(R u39 Z307 39),Z3999,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1235,(R u123 Z2199 123),(R Z3201 u61 61)⟩,⟨⟨(R u27 (R u15 Z531 15) 27),Z4115,(R u27 (R u15 Z531 15) 27),(R u27 (R u15 Z531 15) 27)⟩,(R (R Z1495 u95 95) u125 125),Z2356,Z3505⟩,⟨Z830,Z1770,Z2654,Z3741⟩,⟨Z1063,Z2011,(R (R Z2906 u119 119) u128 128),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3900,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1072,(R u39 Z2018 39),Z2912⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4006,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,(R u27 Z1248 27),Z2228,Z3222⟩,⟨⟨(R (R Z563 u79 79) u91 91),Z4120,(R (R Z563 u79 79) u91 91),(R (R Z563 u79 79) u91 91)⟩,Z1500,Z2362,Z3525⟩,⟨(R u82 (R u65 Z859 65) 82),Z1799,Z2670,Z3759⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3921,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1115 82),(R Z2060 u103 103),(R u123 Z2954 123)⟩,⟨⟨(R Z378 u16 16),Z4025,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u82 Z1316 82),Z2253,Z3318⟩,⟨⟨(R u15 Z631 15),Z4136,(R u15 Z631 15),(R u15 Z631 15)⟩,Z1533,(R (R Z2459 u16 16) u47 47),Z3586⟩,⟨(R u27 Z926 27),Z1850,Z2732,Z3800⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3941,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1179 u95 95) u119 119),Z2109,Z3016⟩,⟨⟨(R u65 Z441 65),Z4059,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R Z2300 u47 47) u61 61),Z3395⟩,⟨⟨Z671,Z4152,Z671,Z671⟩,(R u34 (R u1 Z1666 1) 34),Z2541,Z3637⟩,⟨(R u18 Z985 18),(R Z1904 u103 103),Z2767,Z3833⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3960,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u96 Z1216 96),(R u98 Z2154 98),(R Z3095 u59 59)⟩,⟨⟨(R u15 Z513 15),Z4093,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1453,Z2335,Z3464⟩,⟨(R u80 Z814 80),(R u98 Z1742 98),(R (R Z2619 u55 55) u59 59),Z3716⟩,⟨Z1037,(R u98 Z1948 98),Z2871,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3907,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1077 18),Z2025,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z329,Z4010,Z329,Z329⟩,Z1268,Z2232,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z590 u16 16),Z4124,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1509,Z2367,Z3540⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1810 34),Z2680,Z3764⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3927,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1129,Z2070,Z2966⟩,⟨⟨Z406,Z4029,Z406,Z406⟩,(R u82 Z1325 82),Z2262,Z3324⟩,⟨⟨Z638,Z4140,Z638,Z638⟩,(R u96 Z1539 96),(R u80 Z2476 80),Z3594⟩,⟨(R u27 Z937 27),(R u39 Z1856 39),(R (R Z2747 u119 119) u125 125),Z3808⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3947,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1185,Z2117,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R u65 Z450 65),(R Z4063 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u27 Z1398 27),Z2311,Z3412⟩,⟨⟨(R Z693 u16 16),(R Z4156 u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2561 18) 34),Z3665⟩,⟨(R u82 Z1000 82),(R u34 Z1911 34),Z2779,Z3840⟩⟩,⟨⟨⟨Z261,Z3986,Z261,Z261⟩,(R u96 Z1223 96),Z2170,Z3190⟩,⟨⟨(R u27 Z520 27),Z4097,(R u27 Z520 27),(R u27 Z520 27)⟩,(R (R Z1470 u31 31) u61 61),Z2341,Z3489⟩,⟨(R u80 Z818 80),(R u39 Z1752 39),(R u123 Z2629 123),Z3722⟩,⟨Z1044,(R u39 Z1965 39),(R Z2882 u55 55),Z3875⟩⟩⟩,⟨⟨⟨⟨Z88,Z3912,Z88,Z88⟩,(R u18 Z1087 18),Z2031,(R u123 Z2940 123)⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4014 u124 124),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,(R Z1285 u91 91),Z2239,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z620 15),Z4128,(R u15 Z620 15),(R u15 Z620 15)⟩,(R Z1521 u32 32),Z2374,Z3553⟩,⟨(R u82 Z909 82),(R u34 Z1815 34),(R Z2699 u124 124),Z3774⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3932,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1151 u31 31) u55 55),Z2083,Z2978⟩,⟨⟨(R u1 Z417 1),Z4033,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1334 82),(R Z2274 u124 124),Z3333⟩,⟨⟨Z652,Z4144,Z652,Z652⟩,Z1545,Z2499,Z3601⟩,⟨Z962,(R u39 Z1868 39),(R (R Z2752 u119 119) u125 125),Z3817⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3952,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1192,(R u34 Z2126 34),Z3085⟩,⟨⟨Z471,Z4084,Z471,Z471⟩,Z1410,(R (R Z2326 u111 111) u125 125),Z3437⟩,⟨⟨(R u80 Z701 80),(R Z4160 u124 124),(R u80 Z701 80),(R u80 Z701 80)⟩,(R u98 Z1730 98),(R u98 (R u82 Z2587 82) 98),Z3683⟩,⟨(R u82 Z1010 82),(R u34 Z1918 34),Z2787,Z3849⟩⟩,⟨⟨⟨Z300,Z3996,Z300,Z300⟩,Z1227,(R (R Z2193 u47 47) u59 59),(R Z3198 u61 61)⟩,⟨⟨(R u27 Z528 27),Z4101,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1479,Z2345,Z3496⟩,⟨(R u96 (R u80 Z822 80) 96),(R u39 Z1764 39),Z2647,Z3735⟩,⟨Z1053,(R (R (R u39 Z1982 39) u47 47) u55 55),Z2898,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3916 u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1107 82),Z2055,Z2947⟩,⟨⟨Z372,Z4020,Z372,Z372⟩,(R u18 Z1297 18),Z2243,(R u63 Z3270 63)⟩,⟨⟨Z625,Z4132,Z625,Z625⟩,(R u96 Z1528 96),Z2435,Z3574⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1829 98),(R (R Z2721 u55 55) u61 61),Z3792⟩⟩,⟨⟨⟨Z141,Z3936,Z141,Z141⟩,Z1156,Z2091,Z2998⟩,⟨⟨(R u1 Z424 1),Z4055,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u27 Z1349 27),Z2285,Z3341⟩,⟨⟨(R Z665 u79 79),Z4148,(R Z665 u79 79),(R Z665 u79 79)⟩,(R u96 (R u80 Z1646 80) 96),Z2525,Z3620⟩,⟨(R u18 Z971 18),Z1898,Z2757,Z3829⟩⟩,⟨⟨⟨Z218,Z3956,Z218,Z218⟩,Z1212,(R u34 Z2137 34),Z3091⟩,⟨⟨(R Z507 u66 66),Z4089,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u96 Z1437 96),Z2330,Z3456⟩,⟨⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z4164,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,(R u98 Z1736 98),Z2604,Z3697⟩,⟨Z1023,(R u98 Z1937 98),Z2802,Z3861⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4000,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u27 Z1236 27),(R Z2218 u111 111),(R Z3202 u61 61)⟩,⟨⟨(R u27 Z532 27),Z4116,(R u27 Z532 27),(R u27 Z532 27)⟩,(R (R Z1496 u95 95) u125 125),Z2357,Z3517⟩,⟨(R u18 (R u1 Z833 1) 18),Z1781,Z2655,Z3745⟩,⟨Z1064,(R u39 Z2013 39),(R (R Z2907 u119 119) u128 128),Z3890⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
