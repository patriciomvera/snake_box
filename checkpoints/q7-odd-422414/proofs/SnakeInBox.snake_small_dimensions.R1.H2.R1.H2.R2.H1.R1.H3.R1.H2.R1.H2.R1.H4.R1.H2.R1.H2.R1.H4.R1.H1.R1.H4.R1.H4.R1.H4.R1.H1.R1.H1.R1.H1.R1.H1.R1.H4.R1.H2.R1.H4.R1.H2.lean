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
private def s2576592 : Store4 := (node (node (node (node (node (lf 155659) (lf 16443187381) (lf 56631493189671) (lf 131951059927056)) (node (lf 12013756563) (lf 11953940565911115726914) (lf 13724936101521842143284) (lf 15369355310)) (node (lf 123155772539024) (lf 6510223433) (lf 3522847) (lf 16107044965)) (node (lf 4094009387) (lf 14564270233) (lf 3490139) (lf 4094009387))) (node (node (lf 4765048839) (lf 1515689) (lf 1630362445917274154) (lf 128653061865496)) (node (lf 188423) (lf 6912925767) (lf 70926889492573) (lf 12483182650)) (node (lf 1876149) (lf 1008921229187940496) (lf 3506479) (lf 1876149)) (node (lf 1360113478899384334) (lf 53332555817037) (lf 3506535) (lf 1360113478899384334))) (node (node (lf 13624369291) (lf 1548349) (lf 132507057873069) (lf 131951865233436)) (node (lf 6107127827) (lf 6107537483) (lf 8658067569) (lf 933955)) (node (lf 7046832169) (lf 5973385299) (lf 3440955) (lf 7046832169)) (node (lf 11879702697) (lf 139103053766869) (lf 3391859) (lf 11879702697))) (node (node (lf 95667176464522) (lf 16980091053) (lf 13577380161131920359472) (lf 835619)) (node (lf 10478164998020038606860) (lf 14832738507) (lf 3457297) (lf 14630568026)) (node (lf 58827831861259) (lf 1540279456911474758) (lf 3359055) (lf 58827831861259)) (node (lf 7718002739) (lf 15101305049) (lf 3506559) (lf 7718002739)))) (node (node (node (lf 1335431) (lf 170428060811302) (lf 1612345298024710182) (lf 10200834072)) (node (lf 29139004497941) (lf 1679561) (lf 1135041811574325428) (lf 11677876270)) (node (lf 417827) (lf 7583965201) (lf 3260709) (lf 16912449637)) (node (lf 11879686315) (lf 1558296054712647754) (lf 3318163) (lf 11879686315))) (node (node (lf 900812294652559497) (lf 33539064422427) (lf 129758144512170) (lf 10469269532)) (node (lf 10201784454) (lf 1646665) (lf 14020102025498824769596) (lf 14630469699)) (node (lf 6912548903) (lf 63227757764691) (lf 3309875) (lf 6912548903)) (node (lf 792729753094504590) (lf 68725718605853) (lf 3342697) (lf 792729753094504590))) (node (node (lf 918820095555379338) (lf 68723570860077) (lf 139104396091565) (lf 11678277678)) (node (lf 85232590957988797898440714) (lf 129207314784459) (lf 3162371) (lf 14630469718)) (node (lf 12416524455) (lf 7852466261) (lf 3350935) (lf 12416524455)) (node (lf 132503030849681) (lf 139103322218701) (lf 3252619) (lf 132503030849681))) (node (node (lf 10035389090457605750796) (lf 1548473) (lf 132506789224625) (lf 16107044899)) (node (lf 1812127759) (lf 15906611405) (lf 3326229) (lf 138553095848026)) (node (lf 102816082665643) (lf 1777753) (lf 3490127) (lf 102816082665643)) (node (lf 102816485367955) (lf 63229100089443) (lf 85771570872336) (lf 102816485367955)))) (node (node (node (lf 1597579) (lf 1515577) (lf 13282160193960214593576) (lf 10201096216)) (node (lf 1677910035) (lf 1876173) (lf 1908953) (lf 12482953274)) (node (lf 1466531) (lf 62128917192777) (lf 3162411) (lf 933990)) (node (lf 15906250925) (lf 121510733373595) (lf 3514795) (lf 15906250925))) (node (node (lf 5033287691) (lf 1414163272302936090) (lf 68727060930667) (lf 13087506460)) (node (lf 10330573028832560988180) (lf 5973352521) (lf 139104664527037) (lf 1597541)) (node (lf 88859811084653856798556166) (lf 50033618214931) (lf 3473719) (lf 88859811084653856798556166)) (node (lf 96218677297294) (lf 53332555702301) (lf 3178861) (lf 96218677297294))) (node (node (lf 3154255887) (lf 12685107373) (lf 9298240007367613317292) (lf 1597603)) (node (lf 837755303000948874) (lf 5436448843) (lf 3326211) (lf 835670)) (node (lf 15637815465) (lf 16443416787) (lf 3227973) (lf 15637815465)) (node (lf 16174686353) (lf 8265136760400524181660) (lf 3375485) (lf 16174686353))) (node (node (lf 14026940559) (lf 581699) (lf 132506722107568) (lf 16912449571)) (node (lf 19193315342) (lf 183623811153990) (lf 3391773) (lf 128657893703776)) (node (lf 129205167055019) (lf 53332287348761) (lf 3359063) (lf 129205167055019)) (node (lf 3825639475) (lf 827491) (lf 9664225296) (lf 3825639475)))) (node (node (node (lf 1105927) (lf 12416622745) (lf 1925227) (lf 123155503644696)) (node (lf 5838675991) (lf 5839069255) (lf 2072701) (lf 15369453626)) (node (lf 1482921) (lf 132505178579089) (lf 3359023) (lf 138554169589866)) (node (lf 26941189316623) (lf 990912328639266970) (lf 3342691) (lf 26941189316623))) (node (node (lf 10403045515) (lf 103366643826858) (lf 68727060930605) (lf 10469810204)) (node (lf 3959660571) (lf 15638077641) (lf 139104597409980) (lf 15704342595)) (node (lf 1384489) (lf 102158438020455122562727954) (lf 3211577) (lf 1384489)) (node (lf 62125695688721) (lf 123709890978005) (lf 3375473) (lf 62125695688721))) (node (node (lf 3154239495) (lf 139100906021037) (lf 62129722695729) (lf 14631067738)) (node (lf 1286173) (lf 7315529805) (lf 3514795) (lf 16912449622)) (node (lf 58827831877675) (lf 14832803989) (lf 3162443) (lf 58827831877675)) (node (lf 7717953587) (lf 1585337444088905816) (lf 3383707) (lf 7717953587))) (node (node (lf 3422773267) (lf 1630403) (lf 1666395641519816754) (lf 11677646894)) (node (lf 1843357) (lf 183623408467982) (lf 3408159) (lf 835685)) (node (lf 8633859947400709554314) (lf 15101272277) (lf 3490135) (lf 8633859947400709554314)) (node (lf 12416622771) (lf 1876195) (lf 123154966773776) (lf 12416622771))))) (node (node (node (node (lf 9518817198302440800262) (lf 12685058197) (lf 1612345848116297798) (lf 9664610320)) (node (lf 14161240211) (lf 1646787) (lf 16980549845) (lf 11677777966)) (node (lf 1335331) (lf 5436416017) (lf 3178789) (lf 16108003440)) (node (lf 7315234859) (lf 1008925627771322520) (lf 3539291) (lf 7315234859))) (node (node (lf 11208351879) (lf 1515673) (lf 1630361895557480490) (lf 131951596797976)) (node (lf 5838659591) (lf 5839052807) (lf 70926889492541) (lf 138550948364346)) (node (lf 1026919682631073954) (lf 1080978823225868432) (lf 3522863) (lf 1026919682631073954)) (node (lf 1360112928808026126) (lf 68725987057755) (lf 3539303) (lf 1360112928808026126))) (node (node (lf 13624500363) (lf 33539064504349) (lf 139104127639757) (lf 10469916700)) (node (lf 3959644171) (lf 7181393995) (lf 8658067553) (lf 1597554)) (node (lf 7046897705) (lf 6241820755) (lf 3473723) (lf 7046897705)) (node (lf 132503030849705) (lf 139103053766861) (lf 3424627) (lf 132503030849705))) (node (node (lf 95667176464518) (lf 16980091037) (lf 132507057856721) (lf 1335398)) (node (lf 10478164998020038557708) (lf 15906480331) (lf 3490065) (lf 128657491050586)) (node (lf 90067113590792198824411146) (lf 1540279456911474710) (lf 3408207) (lf 90067113590792198824411146)) (node (lf 7717937171) (lf 15101305041) (lf 3539327) (lf 7717937171)))) (node (node (node (lf 1597575) (lf 170428060811286) (lf 1908841) (lf 10939990040)) (node (lf 46731190542357) (lf 1745097) (lf 2007273) (lf 138550143057966)) (node (lf 811043) (lf 62128917192781) (lf 3309861) (lf 16913309820)) (node (lf 12684992683) (lf 1558296054712647706) (lf 3375457) (lf 12684992683))) (node (node (lf 2885787659) (lf 32439015923739) (lf 129758144315562) (lf 10940022812)) (node (lf 1253401) (lf 5436416071) (lf 14020102025498287898684) (lf 14631329882)) (node (lf 3154436103) (lf 63228026200147) (lf 3359031) (lf 3154436103)) (node (lf 96768768688294) (lf 68725987057749) (lf 3391851) (lf 96768768688294))) (node (node (lf 1171471) (lf 68723570860061) (lf 139104127393965) (lf 12482723875)) (node (lf 120409073885339) (lf 129207314768011) (lf 3187075) (lf 15033172054)) (node (lf 15637749927) (lf 7852499029) (lf 3547567) (lf 15637749927)) (node (lf 16174686381) (lf 139103322218653) (lf 3449251) (lf 16174686381))) (node (node (lf 10035389090457605750792) (lf 1548465) (lf 132506990739664) (lf 16107462768)) (node (lf 157231907782670) (lf 5436432455) (lf 3424537) (lf 15033213024)) (node (lf 129204361732267) (lf 53332287348821) (lf 3162451) (lf 129204361732267)) (node (lf 102266662445218) (lf 106993846205060452603936802) (lf 10939924496) (lf 102266662445218)))) (node (node (node (lf 1335443) (lf 3825639449) (lf 16175145161) (lf 13087473688)) (node (lf 1677910035) (lf 1876181) (lf 1908921) (lf 119859250413626)) (node (lf 1859747) (lf 62127843385361) (lf 3244331) (lf 16912449638)) (node (lf 15906349229) (lf 120960977617098) (lf 3539297) (lf 15906349229))) (node (node (lf 2885902347) (lf 1414162721943142426) (lf 62129722712141) (lf 10469687324)) (node (lf 1269787) (lf 7047159881) (lf 139104664395965) (lf 1876163)) (node (lf 96218610196615) (lf 63227757748243) (lf 3506487) (lf 96218610196615)) (node (lf 1450033) (lf 68725987057693) (lf 3244397) (lf 1450033))) (node (node (lf 139279) (lf 12685107357) (lf 1974385) (lf 704547)) (node (lf 981870491076804746) (lf 6241755211) (lf 3350935) (lf 15704342614)) (node (lf 1400875) (lf 14832836821) (lf 3260741) (lf 1400875)) (node (lf 8855234388183685070992) (lf 1843297) (lf 3391869) (lf 8855234388183685070992))) (node (node (lf 11879456905) (lf 614467) (lf 64329148555315) (lf 16912769148)) (node (lf 157231907782670) (lf 1504246260973486094) (lf 3440925) (lf 131956428636256)) (node (lf 129204361715851) (lf 48934106505241) (lf 3408215) (lf 129204361715851)) (node (lf 7852171315) (lf 860261) (lf 13087408144) (lf 7852171315)))) (node (node (node (lf 1543626759) (lf 1515701) (lf 58830516477995) (lf 10201374744)) (node (lf 188435) (lf 6912811079) (lf 70926889558125) (lf 12483084346)) (node (lf 1876137) (lf 132506252353737) (lf 3408175) (lf 16107061360)) (node (lf 25841409253391) (lf 120410617757850) (lf 3408231) (lf 25841409253391))) (node (node (lf 11476787339) (lf 103366643826842) (lf 110016824881924623227781164) (lf 15369207836)) (node (lf 6107144219) (lf 15638143177) (lf 139104597278908) (lf 15705071722)) (node (lf 3825541159) (lf 120410819158163) (lf 3277113) (lf 3825541159)) (node (lf 11216124826914660876304) (lf 123709890977997) (lf 3457393) (lf 11216124826914660876304))) (node (node (lf 122887) (lf 139100906021021) (lf 13577380161132188991568) (lf 15033172003)) (node (lf 33537051025429) (lf 7315628109) (lf 3547567) (lf 123159932829786)) (node (lf 32438747488267) (lf 9003002018649834406036) (lf 3244363) (lf 32438747488267)) (node (lf 63225878454323) (lf 1585337444088905808) (lf 3408255) (lf 63225878454323))) (node (node (lf 5570256915) (lf 1663171) (lf 1666395641519685682) (lf 119858445107246)) (node (lf 1253521) (lf 1712209) (lf 3440927) (lf 1876070)) (node (lf 8633913990596238000266) (lf 14564368537) (lf 3539287) (lf 8633913990596238000266)) (node (lf 12685058227) (lf 1908965) (lf 15369109520) (lf 12685058227))))) (node (node (node (node (lf 1138823) (lf 16443220149) (lf 1612345848116297766) (lf 138548129792016)) (node (lf 14161436819) (lf 1679555) (lf 16980549813) (lf 128654538260526)) (node (lf 319523) (lf 7584096337) (lf 3195173) (lf 933989)) (node (lf 4094042157) (lf 1794139) (lf 3244381) (lf 4094042157))) (node (node (lf 7305658333200028598407) (lf 12416524441) (lf 130307900137643) (lf 10201481240)) (node (lf 712727) (lf 6912794631) (lf 68726792364093) (lf 704579)) (node (lf 1368103) (lf 1728595) (lf 3178801) (lf 1368103)) (node (lf 97318524510351) (lf 53332555816989) (lf 3211625) (lf 97318524510351))) (node (node (lf 15944059559947) (lf 68723570860085) (lf 139104127639725) (lf 138548935098396)) (node (lf 6107127819) (lf 6107521035) (lf 8657969249) (lf 16912449603)) (node (lf 7046766601) (lf 7852433491) (lf 3506491) (lf 7046766601)) (node (lf 11879702673) (lf 139103053766813) (lf 3309941) (lf 11879702673))) (node (node (lf 1187857) (lf 9298010295745849426076) (lf 132507057856689) (lf 15704342563)) (node (lf 14832345243) (lf 14832771277) (lf 3424531) (lf 131956025983066)) (node (lf 90068884478223274941366282) (lf 1540279456911376406) (lf 3440975) (lf 90068884478223274941366282)) (node (lf 63225878437907) (lf 15101272273) (lf 3309953) (lf 63225878437907)))) (node (node (node (lf 1204363) (lf 170428060712982) (lf 62129454243913) (lf 95667712540696)) (node (lf 10182981059645284720658) (lf 1876169) (lf 2007257) (lf 12482797626)) (node (lf 1368227) (lf 53331750395921) (lf 3326245) (lf 15704342630)) (node (lf 15906218155) (lf 1558296054712582170) (lf 3408225) (lf 15906218155))) (node (node (lf 1812062219) (lf 1414163272303001642) (lf 129207784521898) (lf 95667980976156)) (node (lf 48932092846101) (lf 5973286983) (lf 14020088509751603462204) (lf 15033172035)) (node (lf 6912598055) (lf 63227623530515) (lf 3408183) (lf 6912598055)) (node (lf 96768768688270) (lf 53332555767837) (lf 3457387) (lf 96768768688270))) (node (node (lf 1140973579) (lf 68723570745373) (lf 8855504637150434525356) (lf 12483584058)) (node (lf 120409073868947) (lf 981896882577490058) (lf 3227907) (lf 827478)) (node (lf 12416589993) (lf 14564368595) (lf 3178821) (lf 12416589993)) (node (lf 11879653521) (lf 139103053717661) (lf 3187075) (lf 11879653521))) (node (node (lf 9731956877) (lf 1515697) (lf 132506990739632) (lf 933923)) (node (lf 19193348118) (lf 5436432399) (lf 3490073) (lf 15369764960)) (node (lf 129205167038635) (lf 48934106603545) (lf 3277139) (lf 129205167038635)) (node (lf 98968060313746) (lf 106994141370980030466244642) (lf 95667175669776) (lf 98968060313746)))) (node (node (node (lf 1597587) (lf 3825541145) (lf 16175145129) (lf 10201251864)) (node (lf 204823) (lf 1026937276964864194) (lf 16443580633) (lf 123157785346106)) (node (lf 10773348927599370633250) (lf 62128917192721) (lf 3309867) (lf 131957099724906)) (node (lf 8707709976289488486540) (lf 120960977617050) (lf 3162467) (lf 8707709976289488486540))) (node (node (lf 5033385995) (lf 103916399583387) (lf 62129722712109) (lf 119857237147676)) (node (lf 1946378259) (lf 7047028745) (lf 139104127525053) (lf 835651)) (node (lf 95668787273890) (lf 63228026183699) (lf 3522871) (lf 95668787273890)) (node (lf 26941189365777) (lf 68725718556701) (lf 3342701) (lf 26941189365777))) (node (node (lf 3154255887) (lf 16980091067) (lf 70926084186217) (lf 1335382)) (node (lf 981886983818403986) (lf 7315497035) (lf 3449251) (lf 16107044950)) (node (lf 32438747504683) (lf 14564368533) (lf 3293509) (lf 32438747504683)) (node (lf 1466419) (lf 53332555800657) (lf 3416479) (lf 1466419))) (node (node (lf 1204243) (lf 680003) (lf 63228563054643) (lf 11677491246)) (node (lf 1286297) (lf 183623811153934) (lf 3522845) (lf 15033319520)) (node (lf 129205167022219) (lf 53332287332377) (lf 3424599) (lf 129205167022219)) (node (lf 4094107701) (lf 893029) (lf 9664380944) (lf 4094107701)))) (node (node (node (lf 2617368583) (lf 12416622745) (lf 1630362445917470794) (lf 15369175064)) (node (lf 5838659603) (lf 4899528711) (lf 70926889558109) (lf 128655343566906)) (node (lf 1482925) (lf 132505178546321) (lf 3440943) (lf 138554572243056)) (node (lf 1360113478899417126) (lf 1810525) (lf 3424615) (lf 1360113478899417126))) (node (node (lf 13624270987) (lf 103366643761306) (lf 139104396091627) (lf 10469818396)) (node (lf 50031738724379) (lf 8560262142083443769480) (lf 139104060407996) (lf 16107044931)) (node (lf 7046766631) (lf 116562394103954) (lf 3326265) (lf 7046766631)) (node (lf 11879702701) (lf 139103322218715) (lf 3482023) (lf 11879702701))) (node (node (lf 385039) (lf 12685058205) (lf 13577312604388730732592) (lf 15033720928)) (node (lf 10478164980977407000588) (lf 7315496973) (lf 3383707) (lf 14630559834)) (node (lf 58827831894059) (lf 48934106488855) (lf 3293515) (lf 58827831894059)) (node (lf 63225475784723) (lf 1585337444088873040) (lf 3441023) (lf 63225475784723))) (node (node (lf 82814444134824463330082835) (lf 1728707) (lf 1666395090623021106) (lf 123156980039726)) (node (lf 1843353) (lf 6510223437) (lf 3473695) (lf 15704342629)) (node (lf 1417261) (lf 15101272265) (lf 3277145) (lf 1417261)) (node (lf 16443154611) (lf 1941733) (lf 9664512016) (lf 16443154611))))) (node (node (node (node (lf 1204359) (lf 9002857885867424759956) (lf 1612345848116068390) (lf 85772107743256)) (node (lf 15944596496403) (lf 1745091) (lf 16443416757) (lf 131953073193006)) (node (lf 352291) (lf 6510223377) (lf 3227941) (lf 1876082)) (node (lf 7315267629) (lf 51133398212635) (lf 3342685) (lf 7315267629))) (node (node (lf 9740205152083657170950) (lf 1531963) (lf 129758144512202) (lf 138548666662936)) (node (lf 10201784466) (lf 13423403202) (lf 14020102025498824900668) (lf 1597526)) (node (lf 3154452519) (lf 50033618231379) (lf 3244337) (lf 3154452519)) (node (lf 96218744414351) (lf 51133398229021) (lf 3309929) (lf 96218744414351))) (node (node (lf 24740957921293) (lf 33539064438813) (lf 139104396091597) (lf 11677319203)) (node (lf 6107389979) (lf 99740291233316286277107722) (lf 1729453183732678752) (lf 16913031292)) (node (lf 11879653543) (lf 6241853525) (lf 3522875) (lf 11879653543)) (node (lf 16174686383) (lf 139103322218709) (lf 3342709) (lf 16174686383))) (node (node (lf 44531361882121) (lf 12685090993) (lf 132507057660081) (lf 15704809578)) (node (lf 14832345229) (lf 15906513101) (lf 3178773) (lf 14630666330)) (node (lf 90068884532266470469812234) (lf 1540278906820018198) (lf 3457359) (lf 90068884532266470469812234)) (node (lf 92487031319405306755432466) (lf 123709823844560) (lf 83572547584016) (lf 92487031319405306755432466)))) (node (node (node (lf 1335435) (lf 170427658059798) (lf 62129454243881) (lf 102264782405656)) (node (lf 954848893111279762) (lf 1745101) (lf 2007225) (lf 13087752250)) (node (lf 1400995) (lf 62127843418129) (lf 3309863) (lf 16107044966)) (node (lf 12685025453) (lf 1558295504352788506) (lf 3490145) (lf 12685025453))) (node (node (lf 2885804043) (lf 1414163272303001626) (lf 1941613) (lf 102265050841116)) (node (lf 10330573011789929414664) (lf 7047028807) (lf 139104664527069) (lf 15033983072)) (node (lf 6912532487) (lf 63228026216531) (lf 3424567) (lf 6912532487)) (node (lf 96768768655502) (lf 68725987057741) (lf 3506539) (lf 96768768655502))) (node (node (lf 1140973575) (lf 12685107381) (lf 9298226494919463764140) (lf 1597475)) (node (lf 120409073868939) (lf 1053954476615417994) (lf 3293443) (lf 1876054)) (node (lf 11879653513) (lf 14832804051) (lf 3195205) (lf 11879653513)) (node (lf 16174686377) (lf 139103053652125) (lf 3219847) (lf 16174686377))) (node (node (lf 11879456911) (lf 12617973936) (lf 132506990543024) (lf 1335410)) (node (lf 19193348110) (lf 5436399631) (lf 3244315) (lf 15033221216)) (node (lf 102816082649227) (lf 53332287348809) (lf 3342675) (lf 102816082649227)) (node (lf 1482805) (lf 125359560868002) (lf 102264245534736) (lf 1482805)))) (node (node (node (lf 873787397950750854) (lf 1405154423310975000) (lf 1080992018976014504) (lf 119856968712216)) (node (lf 5838675991) (lf 1630279) (lf 134155989614776) (lf 12483076154)) (node (lf 1417385) (lf 132506252353741) (lf 3326251) (lf 15704408170)) (node (lf 1433647) (lf 120960977551514) (lf 3309923) (lf 1433647))) (node (node (lf 5033517067) (lf 102816351084699) (lf 68726792478765) (lf 123155772080156)) (node (lf 1946378251) (lf 14564335817) (lf 139104597410012) (lf 1597542)) (node (lf 92370185240710) (lf 102157552558725185994768402) (lf 3178809) (lf 92370185240710)) (node (lf 26941189333009) (lf 105181121517887267174711324) (lf 3285391) (lf 26941189333009))) (node (node (lf 122891) (lf 139100906021045) (lf 62129722695761) (lf 14630469667)) (node (lf 981886983818403978) (lf 6241787981) (lf 3482023) (lf 933974)) (node (lf 58827026571307) (lf 16443482325) (lf 3342661) (lf 58827026571307)) (node (lf 3959857203) (lf 1585320401323098192) (lf 3359103) (lf 3959857203))) (node (node (lf 5570224147) (lf 811075) (lf 1666395641519816786) (lf 13087653934)) (node (lf 1286289) (lf 183623811121166) (lf 3359007) (lf 138553498501216)) (node (lf 6862972516324592599178) (lf 12691792317210438565960) (lf 3473751) (lf 6862972516324592599178)) (node (lf 7852204085) (lf 958565) (lf 119856431841296) (lf 7852204085)))) (node (node (node (lf 4764852231) (lf 12416524441) (lf 1630362445917470762) (lf 10201382936)) (node (lf 5838659603) (lf 56630687899719) (lf 70926889558077) (lf 131953878499386)) (node (lf 1876141) (lf 132506252353681) (lf 3457327) (lf 16912449650)) (node (lf 1360113478899417102) (lf 53332555817045) (lf 3457383) (lf 1360113478899417102))) (node (node (lf 11476885643) (lf 102816283967642) (lf 132507057873101) (lf 128653330300956)) (node (lf 3959644179) (lf 1663051) (lf 3129472) (lf 16107724912)) (node (lf 3825606697) (lf 1744981) (lf 3391803) (lf 3825606697)) (node (lf 132503030849709) (lf 123709890977949) (lf 3539313) (lf 132503030849709))) (node (node (lf 79174434898054) (lf 16980091061) (lf 13577380161132188794928) (lf 1335397)) (node (lf 10478164998020038606868) (lf 14027432139) (lf 3178761) (lf 15369715802)) (node (lf 58827026554891) (lf 47834326425623) (lf 3342667) (lf 58827026554891)) (node (lf 3959840787) (lf 123709890961617) (lf 3473791) (lf 3959840787))) (node (node (lf 10403094675) (lf 1859779) (lf 2007157) (lf 11677769774)) (node (lf 1843345) (lf 5436448785) (lf 3490079) (lf 15705350250)) (node (lf 3288703019) (lf 15101272217) (lf 3391835) (lf 3288703019)) (node (lf 12685090997) (lf 2007269) (lf 128652524994576) (lf 12685090997))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c862fc81b90cf9 0xa52391c30505e1 0x176427b4725856e 0x1c9e2e5851c89ef) (w 0x31c07647298b3a 0x1cb606386948e57 0x1a6a28cc5d90a31 0x162a397c6e1018e)) (q (w 0x1cce078873189ee 0x137626e85d7097d 0x12fc2c585d90bad 0x17f239bc3dd0e6b) (w 0x167a39cc70f062a 0x1cee204859f89ae 0x16e239ec0510bf9 0x14022ebc5d70bb2))) (q (q (w 0x1644271450189b6 0x1cfe0b881b089c7 0x12fa3a0c12d0339 0x13fc26c87438bc2) (w 0x12fc26d85e28e8b 0x147c2de84fc8e8f 0x9ec13f84268e93 0x1d3618a83dc8e97)) (q (w 0x67a3a7c0c701dd 0xf4215475182ba 0x1d240774753835a 0x1d5e04a80f08eab) (w 0x1d660c5818d0971 0x48a3adc43d08d5 0x96c11d42198432 0x1a9c32a80168ebb)))) (q (q (q (w 0x163e2c8858e8ebf 0x15a23b0c5bd0acd 0x1d8e29085698b22 0xf6a26ac4d50a5d) (w 0x175429f47658e62 0x5a3b4c4f90ecf 0x5a32cc6ab0cb2 0x5a3b5c6730d8e)) (q (w 0x5a32ec65d0d5e 0x155a326c68f0c9a 0x1db6286828109a6 0x14d22eec5dd097d) (w 0xf1c14a47478e8e 0x87c10c476f8792 0x1dc626b851e8433 0x35606b800d01a9))) (q (q (w 0x35e008801501a1 0x1dce13d827d0725 0x14ca295c5d90a55 0x13fc106877589b2) (w 0xff41ff84b68eef 0x15d62e585748ef3 0x1df61b2877b89f6 0x13ea2b8c5d90ae1)) (q (w 0x136c2df477f89aa 0x1dd410745bf88c2 0x1e060f0877589fe 0x12fc28f85bd0bbd) (w 0x148a3c1c1a10a3f 0xf0c14a478589b6 0x1e1e2b8858a8787 0x17542e9478986ca))))) (q (q (q (q (w 0x1e2e26c84fe8ba7 0x45429c85cf0a09 0x93c0e081228a73 0x1a4436786550cf2) (w 0x1364290478d831e 0x48a26cc4ff0342 0xa0232ac6cf0caa 0x44411c478f8a9a)) (q (w 0xffc25c4791821e 0x1e4410c879387fa 0x1c2c33981228433 0x454269850c8ce7) (w 0x9bc0c4823889a7 0x95411d450d84a2 0x68428c858a8e17 0x1e460e3826e8a33))) (q (q (w 0x8bc3cac7670a59 0x17642b04797841e 0x17542bf45618b16 0x1c722b9c5730bb3) (w 0x13f23ccc68b038e 0x1e7617b879b8ec2 0x188a297c7270a5d 0x3c2393c6270982)) (q (w 0x1df4078479f8f3a 0x5a3d1c6790f43 0x1bc2324c6490cee 0x2ec36d47a587d2) (w 0x1d2407847a78c6e 0x18f23d5c1a10f53 0x17823d6c69b0172 0x13fe27f85e18b22)))) (q (q (q (w 0x11c23d7c74501e1 0x16ea3d8c2b70576 0x57411844d789ae 0xc941cd45bb8496) (w 0x172c2e147b3857e 0x11b23dac5410b87 0x52409a47b7885e 0x1ee609686e08293)) (q (w 0x113a3ddc1d50471 0x14bc0d147bd87fa 0x1f062e684c88f7f 0x1f0e08a80030a06) (w 0x17020afc15702be 0x132400147c58baa 0x78436b44c98996 0x1e5410744cb841e))) (q (q (w 0x5ea3cac1e1045a 0x175428d47c78312 0x6c43e381ae8f93 0x43408781b08f8f) (w 0x43409a47c78f8e 0x73c132826e826b 0x151a3e5c1170232 0x4b420444db89b6)) (q (w 0x44c1fc83ee8a8f 0xfc020842c87df 0xec01e842c8f9b 0x1f3e21e8428807b) (w 0x7540f0870b0d25 0x1f4e0b881ac8fa3 0x1f5623f82410975 0x11f23ebc43d096d)))))) (q (q (q (q (q (w 0xf041e147d983c2 0xf0e3e485c08783 0x12da2d6c5bd0b59 0x6b22e0c4bd040a) (w 0x6b23e4c18d0322 0x12f43edc18b031e 0x51c0d647c98f92 0x1f7612f84ba828f)) (q (w 0x16aa3efc1e1045d 0x1f8629685ab8baa 0x1b5a3f1c4670899 0x8b23f2c6d107d2) (w 0x95411e47e789b6 0x9ec13e839a8fd3 0x15342e6856a8fd7 0x15662e685588ad7))) (q (q (w 0x117a3f6c2550975 0x10c425547ef8366 0x1fce218845e8fe3 0xa522cec5cb0b39) (w 0x14bc0ce47f58776 0xdf61be82948a5f 0x1fde11f80850729 0x8fa3fac3b90fe9)) (q (w 0x17542b147f983aa 0x16b421045638a7e 0x148e2df85228ff7 0x16fe309860b002d) (w 0xa0400187c10a99 0x75c0ef87c28a9b 0xc6e18d829483bf 0x452305c2510479)))) (q (q (q (w 0x5440e946138eda 0x14be297820e8edb 0xe523e0c3bd0975 0x3b23fec39b05c2) (w 0x175427c47ff812e 0x200e39a83d89003 0xe24402c5d90bb5 0xb142a64807897e)) (q (w 0x1da411848098582 0xb3a405c0b90ffe 0x20361ca83930082 0x203e105877f01e1) (w 0x11b2227c2e9089d 0x10c420e4811839e 0xd943c383dc9027 0x15fe400857e8f0f))) (q (q (w 0x2006063838d0e56 0xc9e19883270a99 0xdf2198c40b08e1 0xc5c18d437d86f2) (w 0xb0c05d838c8637 0x11ac0c8844e902b 0x2e4076444f88e2 0x25c1b8877c902f)) (q (w 0x51c0d848198ffe 0x12fc27f80ee828f 0x110c21344ff80ba 0x1034188845a9037) (w 0x207618283da881b 0x12fa40fc7470415 0x159c2de85df8bbe 0x20863a280ec8acf))))) (q (q (q (q (w 0x3b43bfc77f0415 0xd8c3bd80f09047 0x1df63be80ec904b 0xd9425f85e10af1) (w 0x176e2ed84be8bc3 0x15e22abc5570501 0x2943cf45798b22 0x136c2f1482780a6)) (q (w 0x14d2414c4bf0466 0x17542ed45358a96 0x20b60e7826e9057 0x3b2417c2a106c1) (w 0x175c25f4831814a 0x20ce15f842c8baf 0x14fa2a8c5510501 0x20ae118853f9056))) (q (q (w 0xd9a41ac0c70465 0x1554140409f813e 0x102409e84108aab 0x15841ed413d8806) (w 0xa022b0c05305ea 0x16022b5c3390ad6 0x29410545818b22 0x14fe29f822e906f)) (q (w 0x9ba39ac73507b5 0x20141c548398482 0x94c11d4805897e 0x20f6205846c9077) (w 0x1c8a41fc2a105e1 0x3fc2f647238542 0x14c077484180a6 0x14c3ce80ee9087)))) (q (q (q (w 0xfbe13f83ee908b 0xa9a244c3ff0911 0x4440f6427984f2 0x5de087817683db) (w 0x5e20bdc10f02f5 0x9ec1664179821e 0xb3613e833c854f 0x7aa09bc10d026d)) (q (w 0xff422641eb8222 0xb3e13d82ce867b 0x114220bc3fb082d 0x4340a4444d87fa) (w 0x59608381648293 0x59a163c273058d 0xfcc2084167820e 0x10461fb848087e7))) (q (q (w 0x10ea0f3c10903cd 0x9d419c443b87ea 0xcde13a83368673 0x4c20b1c10702c5) (w 0x42c1f54131820a 0xfb608583ec87d7 0x1d32228c3fd0fc5 0x41c0af4481898a)) (q (w 0x1d36139880882bf 0xa193c275064d 0x134400144cf899e 0xe266800289a3) (w 0x45203ec4e500f9 0x141408a44cd8a06 0x140e283811489cb 0x452282c5090229))))))) (q (q (q (q (q (q (w 0x153c14041158a16 0xa062a982808a0f 0x131a25fc5e3097d 0x175427844c78bca) (w 0x13ae2e584ea89e3 0x138203ec5cb00f9 0x164427644e18b7a 0x13d62a584f489db)) (q (w 0x1442284c5cd0b29 0x173c272450b8b9a 0x141e2e7850689cb 0x140a001c5c90005) (w 0x17242a845038b92 0x14162db85048a23 0x1572140c5b70501 0x1624267454b8b12))) (q (q (w 0x153e2c48554899f 0x145a274c54909d1 0x152429e45178a92 0x13462a484d08a7b) (w 0x5a086c10d002d 0x40c00b41138226 0x43e08780168207 0x5a088c111002d)) (q (w 0x198c00b45498cbe 0x154e33780168aa3 0x5a2aac66b002d 0x199c00b455d8c56) (w 0x5e2f580168b13 0x48a004c0090245 0x4c091400f801e 0x48e32881228027)))) (q (q (q (w 0xfb21f5c27707d5 0xfc41f543ed84ee 0xfb61f883ec87d7 0x40a089c27f0225) (w 0x1ac42a441038c9e 0x48e35981228a93 0x1542228c2e708a1 0x1b0c2a945518d6e)) (q (w 0x155635f85548aa7 0x16222aec6310ab9 0x17cc00b45898d76 0x86612a8218802f) (w 0x4422c8c2c3107d 0x201a2cac00f0012 0xfc0bc45b78586 0x16f62eb845e807f))) (q (q (w 0x3c2294c4cf0a51 0x2ec41845c980a6 0x17363cd80ee8b97 0x1ef22e7c573071d) (w 0x175623584710322 0xcf22f1c5ad0bbd 0x13422f2c4bb0326 0x17ae07880a3013a)) (q (w 0x205222dc5d708b5 0x13442b745d78752 0x4c00486488be7 0x173417a462b801e) (w 0x1ffa2e6c0530612 0x183431686318176 0x12f2324c0fd01f2 0x84441c464f84aa))))) (q (q (q (q (w 0x16f621885bc8ca3 0xe2c1c683350e99 0x198e04a88208cbf 0x1a0410d82210c55) (w 0x19ae2bf838a8ccf 0x3f430680bb0ffe 0x9b4220846e8cdf 0x10bc3f746b18cce)) (q (w 0x1f8e0f088228d67 0x9ba3f7c18d0899 0x8c08648078422 0x208e23f84769013) (w 0x11da41cc54f0b4d 0x16b42bb483f8f8a 0xa841f48361083a 0x1a0c423c32f0586))) (q (q (w 0x212e3a288429093 0x120c2f2c5e5096d 0x213e0598394909b 0xe2a428c44108d9) (w 0x8ea429c0bb0752 0x18aa42ac0b303aa 0x16c2a6462b8d02 0xb0c1f4841c90af)) (q (w 0x2166217843d0d0a 0xf361e683cf0529 0x11b21e7c4d30b69 0x11c22dac46f0572) (w 0x6c17c485b83a2 0xbc2151c2a306ca 0x134242ec2d705a6 0xbdc17880310036)))) (q (q (q (w 0x2186182873690bf 0x16162888585076d 0x218e21f82c9084d 0xbdc1788031058d) (w 0xb6c169841c90cb 0x33c165839690cf 0x21a602b854c8597 0x8fc11e81fb03d9)) (q (w 0x21b63b280ec90d7 0x21be1cb80830599 0x21c611d8189007d 0x10b4213816d0899) (w 0x21ce192847a82db 0xe5a43ac0950f5d 0xb3c1cb4877857e 0xb34006808310f3))) (q (q (w 0x1e6c17a487b901a 0x10b417487ee90fb 0x144c0b247ef884e 0x15643c7487f8a06) (w 0xccc04f486590ca 0xc0417e8868813f 0xd8417882f90652 0xa8e15082a3013e)) (q (w 0xd861c0837b0529 0xd9c192884f1061 0x15d433d82a1014a 0x19e43a1878b0bba) (w 0x15c42b437b8d06 0x27c15182f906d6 0xa8e17e83010542 0x1c961a982e50e49)))))) (q (q (q (q (q (w 0x29415182ed0f5d 0x191c33a867f0cf2 0x1d842ee85750d12 0xe741ed86830bbe) (w 0x11aa151c7430b1e 0xa8c33e484f887e 0x21bc1c942a386f6 0x215e13184bc86f7)) (q (w 0x12ea40dc2c91035 0x7b2434c48504ae 0x21be11c823d0102 0x19e405288410f5d) (w 0x81424442a38546 0x2206242862a9083 0x1d0c2bc80a506cd 0xa8c19786830542))) (q (q (w 0x19e2151c6790d12 0xcbc41748838542 0x213e18d884e905f 0xa52442c09501d9) (w 0x944137488785ca 0x222e24182949113 0x125a426c84d0529 0x208c24b488d88fe)) (q (w 0x98412f862a9047 0x224614583d0911f 0x12ea449c0a501e1 0x2943954895911e) (w 0x22661978362912f 0x209604b832f1049 0x15ce1c4857306cd 0x1e8a44dc09701e1)))) (q (q (q (w 0x223c25c489d812e 0x1d6c21e8415092a 0x105424a88948eb7 0x223c24284ba912b) (w 0x11c422481cf0c56 0x12e244ac89508d6 0x125414a888f05d2 0x1a0433b82bb082a)) (q (w 0x212433c449586a6 0x225424a846b085e 0x1a1c1b4875b0d0a 0x1d6e261868b098a) (w 0x12f425d84471115 0x19dc2098415111e 0x121424b48498d02 0x11240e786670c56))) (q (q (w 0x2202445c46b08e2 0x223c23784b90396 0x1194333826e9103 0x105444788810892) (w 0x1d6c34448819116 0x1a2c26286871102 0x254400475b8986 0x12f4408888e9117)) (q (w 0x1a0c4238688913f 0x10bc21e86850cf2 0xda43928849113e 0x131434386810cee) (w 0x22863ad84c30d16 0xb9425c83570529 0x118c20a8849111e 0x212634086770572))))) (q (q (q (q (w 0x223c31584850971 0x228e23688110396 0x199c24b84b104dd 0x212445184670892) (w 0x1314343875b1142 0x19ec33e84c30d16 0x15ec280864888cf 0x1a0c1b48679105e)) (q (w 0xcbc33746498d12 0x3e41ce862d0cf2 0x19ec344864907ce 0x197a324c2a308ce) (w 0x13e4152829b0bb2 0xea405d8843108a 0x191c33f80f90c5a 0xcfc2f686890d06))) (q (q (w 0x192417d831b063e 0x19dc34584c10d0e 0xa8c233867b0d02 0x211444186828753) (w 0x18b42f680bb0612 0x119c33d80f901fe 0x254407465f8546 0x12bc33384968cdf)) (q (w 0x197e32f86868eb7 0x1a142c885690b5d 0x12dc3eb867910b2 0xf1c17d84830d06) (w 0x1a2434086770636 0x19ec1d4865f0c92 0x223a1d4c2a308ce 0x212425d84970442)))) (q (q (q (w 0xa8404c8788878f 0x17b4183868307ae 0x183433c836910b6 0x125426286870702) (w 0x19dc44a839d0782 0x1a2c26286870d02 0xd3440643818986 0x228c223843d052a)) (q (w 0xe0415b87251092 0x131426186870d16 0xea415186810cee 0x1e8c15086828703) (w 0x18342f68053012e 0xda41bf80ff0cf2 0x19e4029889c88cf 0x16be04282cc892b))) (q (q (w 0xe061c084670cf9 0x1a2a233c2df06f5 0x131426186871102 0x11d410a880e8c93) (w 0x1694126813d09a6 0x141c2ab84ad06ce 0xbfc2e985750b3a 0x13ec1b6847f03de)) (q (w 0x125c315879f09f2 0x73c04b889b092a 0xa843588441085e 0x113c23584710cf2) (w 0x19fc34086890d06 0xaa41ce86470cea 0x183426086870826 0x3fc2f6805301fa)))))))) (q (q (q (q (q (q (q (w 0xa8c324867d0d16 0xefc1dd82950c5a 0x19f41f383bd0772 0xa8c34086770c92) (w 0x1e7a1dfc3810752 0x1a0c04b844f8542 0x183424ac0530cf2 0x1a1c18f85ed01fa)) (q (w 0x1a2c26184c10cfa 0x18b61df82fb0546 0x227c223843d10f5 0x212433b83c70906) (w 0x228c224875a878f 0x13143438849078e 0xefc1c082a30cfa 0x17b2151c3a90c5a))) (q (q (w 0x3f407f860d092a 0xa8e15183bf05f6 0x9ba1c0c1910971 0xc1423043a98366) (w 0xf1e05e838a877f 0x13421c6c2c30719 0x8fa24ac0bf0186 0x8f22f6c23d03f6)) (q (w 0x71c0d5460d8196 0x191e0b8823c8c5b 0xe4a324c1fb0975 0x6aa041c3970106) (w 0x25c3d0465f82f6 0xde4427837c8cf7 0x19fe161842286f3 0x173e19785cf105d)))) (q (q (q (w 0x10b421482e3054d 0x1a0e0a581368d03 0x1a1611e80810471 0x3ba345c1b9033d) (w 0x1f8410646b18176 0x1d6e0fe81ec8e4b 0x221a291c5230341 0x1e261cd8397069e)) (q (w 0x21aa3cfc1810f85 0x4340d847a182de 0x57437847a3821e 0xc542fa48498d2a) (w 0x21660dc85ee909f 0x1fe2440c1e108f5 0x11ea3fcc20f02a6 0x1e140ce447b8f8a))) (q (q (w 0x221e0f082089107 0x223e13b83f10f85 0x68244ac1cb1111 0x12cc420489b80aa) (w 0x108c3d9847c8967 0x1c6a3d9c5ab0f8a 0xd3c1664841862a 0x227e09686ee913b)) (q (w 0x8b2198c2fb0661 0x1f0a122c1d7048a 0x10b23e1c045008e 0x2112450c42905c6) (w 0xa8417b48a38612 0x147e28f81a2914b 0x1e0a453c05d0f5d 0xc242fc4783825a))))) (q (q (q (q (w 0x22ae05283629153 0x22b634f80b90c81 0x203a457c4410851 0xc1417a48b1814a) (w 0x1c3c15082f89167 0x1f9e3f384be916b 0x22de0b184cf0a29 0x154a45cc1c50c05)) (q (w 0x22ee383800f0012 0x22f6217839d0c9d 0x22fe0e081bd0011 0x3c004810f0355) (w 0x3c004810d0246 0x3c004864c9183 0x48c46048c38d32 0x6ac01c88089183))) (q (q (w 0x4c4614039835a 0x230e34280389013 0x8f2460c0131181 0xb9c3de48c39186) (w 0xe6a173c46d08e2 0x96443747bd810a 0xe6c3fe82ce84b3 0x5a43ed823c859f)) (q (w 0x231614783208ffb 0x11b2463c31b08e1 0xb0c17848c9887a 0x86c11080089197) (w 0x233e174833c919b 0x10b2340c1710d01 0x233c25d48d182e2 0x5c417348cf8972)))) (q (q (q (w 0xf041e848d38356 0xd5c1e682e50ede 0xf3614588c485cb 0x9ba1e8c2a10279) (w 0xb9425e48c584aa 0x12c0d642e58972 0x235e02080d091ab 0xf9a46cc2211189)) (q (w 0xa7c30948db8636 0x1f7624287dc853f 0x116a18ec31d0529 0x107a22dc4c10862) (w 0x1d8c0d048dd82ba 0x18c439883d68ec7 0x177a398c371074a 0x15ca39dc3e90e76))) (q (q (w 0xa842034573865e 0x2386161871891bf 0x238e37883710c41 0x239631283710de9) (w 0x239e0de826104dd 0x1d4a01dc03b0355 0xec0d7417382e6 0x1d4e20a82e68077)) (q (w 0x216c1eb83070bfd 0x1c5c41785710b16 0xaee15d83690e1a 0x3c21ebc05d01e5) (w 0x174077482f80ba 0x11460c8845091d3 0x1fca1abc3570965 0x4c2ca44b38982)))))) (q (q (q (q (q (w 0x1fc626087f08b2b 0x20723f9c10b111d 0x1dcc406481d898a 0x1e263f58788901b) (w 0x1d4a447c107116d 0x1dcc43d4753822e 0x184002806290f7 0x29c00380a880c3)) (q (w 0x10a402182a680c7 0x48c2ca40a7884e 0x1036262840c8153 0xcf22cac00d0f41) (w 0x1a6440447a1831a 0x22de1ce83949013 0x5ea475c3e90809 0x23b60d5803b031a))) (q (q (w 0x23be0258125035d 0x23c61fd83fd08d9 0x6ba479c2a10e25 0x17a47ac03b00be) (w 0xafc45948f7807a 0x109c021817691f3 0x99c25c40438852 0x10a4450844c82ef)) (q (w 0x113600987a284cf 0x70409188bf001e 0x226436548bf837a 0x1c4247dc6f50db6) (w 0x93c46048fd8542 0xcbc23b48ff84a2 0x93612681149203 0x44a481c1710851)))) (q (q (q (w 0xfe4004800f0026 0x24160a982388227 0x180a483c1bd1111 0x102c24b49098612) (w 0x8840e0826e9217 0x8f402080d2921b 0x1ef411d40418d0a 0x5c446147bd819a)) (q (w 0x9ec142816c921f 0x2243e1416d84fe 0x22607080df010e 0x37e05b80b509a1) (w 0x10a2070c3910081 0xe6a142c2670322 0xc9445b4911857e 0x244e0668038916f))) (q (q (w 0x125a48ac2a10811 0x82a1abc35707c2 0x95c11d491783c2 0x3c00985be84af) (w 0x246630e80090c3a 0x4c00780090b11 0x1d143a746ff8dfe 0x24087474f80a6)) (q (w 0x4cc0d5491b8026 0x111c190491d839e 0x68248fc46d08e2 0xa8402a84090e52) (w 0x154c3af812d07d2 0x6cc21e86bb0aa2 0x19dc00a80110016 0x4400a80170972))))) (q (q (q (q (w 0x2e431a45538016 0x107c05287e48cef 0x14842d5878b01e2 0x1b4a394c19f0a36) (w 0xaee37886e30576 0x1a4c34888250c1d 0x54c0ae823d0d42 0xa8c02e82bb0e52)) (q (w 0xa5408083c501ca 0xdf425d839d06a6 0x119424b836906c2 0x10bc21e844708a2) (w 0x1e442a984b907fa 0xaee13781d10366 0x4b423c83c30339 0x5742a881e107d2))) (q (q (w 0x1f3c37f82390c9a 0x2431588bb021e 0x2a40918013001e 0x11fc1ff84850226) (w 0x6cc41687910576 0x11f215dc26f0396 0xd4e204820f06be 0x15042cf84d50b86)) (q (w 0x574096822d0a86 0x1bfc1f4862d0c56 0x43408785510f9e 0x78409181130482) (w 0x97c12a82611012 0x7441ef83208227 0x23c43bc849708d6 0xffc14883fb07fa)))) (q (q (q (w 0x97c004828d851a 0x3a148c2bb04c2 0x195445d8113051a 0xa4415d826104be) (w 0x4c13588f0851b 0xaec12f8261051a 0xa462e184fa851b 0x247a190c4b11021)) (q (w 0x1b6a1e1c4970f62 0xc841e143df8586 0xa3420a81cf0576 0x105419082ba8787) (w 0xa8440c4321851a 0x188405c870d0da6 0x954378869d0c7e 0xf0c07d88c904c6))) (q (q (w 0xaec14681cf082a 0xb0c1d2888a88a3 0x154e40c85418d92 0x189430a82c30b9d) (w 0x154c31945cf8c2e 0x211c36d45539032 0x18ca315c6f50d96 0x18ac2a982a10a82)) (q (w 0x1cc437045418b9e 0x18f436886ef0c3e 0x31c33b45418a82 0x1a422a0c5410aa7) (w 0x1a8434d8693108e 0xe0c1a6880d0a82 0x10bc22384b505f6 0xda423684710f62))))))) (q (q (q (q (q (q (w 0x23241318255092e 0x73c20a83c301f6 0xc8422882bb051a 0x12c41f284968643) (w 0x1054190846d08e2 0xa3615d828d039e 0x202446e812d0e49 0x18b41f482390cce)) (q (w 0x154408781130132 0x48c45d8655021a 0x4c00486ff1232 0x10f4224800f0152) (w 0x86c10883fd085e 0x43614682210446 0x123c086817708d9 0x822086c28d0926))) (q (q (w 0xfa409688dd0fc2 0x95411c411383c2 0xb541a2883882ef 0x11e4157814107e6) (w 0x1014204842308fa 0xfa40ae8113033a 0x14c42d6859f0ee2 0x784104852d0f8a)) (q (w 0x95425c428d825a 0x29404a86148577 0x4c004865c8643 0x5ec0d6434d801e) (w 0x18ba002c0050046 0x25c34843838176 0x1bb41a643c38c1e 0x111e26a8564869b)))) (q (q (q (w 0x3c00980090aa1 0x4c45d44498df6 0x14c609687aa88a3 0x17bc34d809500a2) (w 0xafc21045418c1e 0x220c25f4421885e 0x207402e87328acb 0x18ae26085de8b9f)) (q (w 0x83232ec05d05f1 0xbc3cf4667814a 0x221233bc1a1033a 0xcc0b247258172) (w 0x452394c22d045e 0x1cc61fb813b03ee 0x214a399c05d0f55 0x15e447d479f8afe))) (q (q (w 0x1f8619788808f63 0x3ba3f1c3210fc5 0xeac2a7481980a2 0x20e61858556905b) (w 0x155a423c1931185 0x20b2440c3af0756 0xc9423b482d875e 0x117c25283da9107)) (q (w 0x22ee2d6841e9117 0x18ca46ec0f50c65 0x90412987f10766 0x247e06184c891f7) (w 0x248621888bb0c55 0x1cd23dbc40b0f6d 0x3e43194923860e 0xc82493c0b9124b))))) (q (q (q (q (w 0x145c0b2492981fa 0xebc15984390aae 0x118422f822d068e 0x136c39b87350966) (w 0x12fc18a80c309ae 0x1a94365853f0c56 0x14fa28bc4c10d9a 0x17d42608517124e)) (q (w 0x6cc0e381c50daa 0x1a4436b81e1032e 0x12c09281a88a2f 0x18541908757041e) (w 0x18cc11680f502a6 0x2e4280853509b6 0x1b2c261853f097e 0x3b20d4c6d703c2))) (q (q (w 0x8bc2a2878b1252 0x78428b81a9124e 0x222a0d4c6910dae 0x1d0c18a84d70b1e) (w 0x145e26086cb0c56 0x130428b89271041 0x71c0e286d50bea 0x130c40f45178366)) (q (w 0x9bc07c82110d96 0x18cc07a83210a2e 0x7840d482410496 0x3ca0d4c6910dae) (w 0x1cd2079c2310ed2 0x1b2c18a82318766 0x28426445178982 0x222e02985f48c57)))) (q (q (q (w 0xf022bfc57f1029 0x8c34148158b6a 0x10461a284108d07 0x1b5a463c413118d) (w 0x1cac364492b8fbe 0x24b607a83c50642 0x24b431980b91085 0x24b61ed85930a02)) (q (w 0x7040de87dd0ca9 0x1b2c262884a8fbb 0x43436a80fb0bea 0x1a4413186330172) (w 0x13e43b3892a925f 0x90449786150e4a 0x1b6413186330172 0x207a497c6910352))) (q (q (w 0x88c36b832103c2 0x1f74497826f0422 0x1b5436584c50d22 0x24c60d486d9021a) (w 0x24ae120892b0d21 0x24ac2a2878b0e49 0x185407c86330172 0x24ae348893101fa)) (q (w 0x3f410887e30dad 0x18cc05c892b04de 0x1b643ee893101f2 0x24b23eec6910352) (w 0xe740e285f5062a 0x1b2c08686d5098a 0x31c18a886c8fc7 0xf1407b86c90bea)))))) (q (q (q (q (q (w 0x21b2495c4c5073a 0x24ac31980b9060a 0x24bc13782230642 0x1a4436584c50fc6) (w 0x1f741ce810d0daa 0x1d323f1c1a90db2 0x132c1958335025e 0x194c36686d70da2)) (q (w 0x1b3c353876f0552 0x13541e383bd0d92 0x200427c84fb0bb2 0x3f430a83210e4a) (w 0xf2c1de86330d92 0x6a436c86910fc6 0xfca0d4c7dd073a 0xf1e2028409055e))) (q (q (w 0xf2e0d180e9041d 0x23a21f9c0bf123d 0xfcc26644cb8452 0xf2c124812b024e) (w 0x1e14414822d048a 0x91625f84db0a6a 0x136c3ef80b911b9 0x1743ab8615097e)) (q (w 0x132c26187430f16 0x7843a1878b048a 0x1a9436584c30dae 0x6a433c86530d9a) (w 0x2492124c6910db2 0x26c31544cb8496 0x4ac09381de8c57 0x8ba0adc15502b6)))) (q (q (q (w 0x3bc27c87670996 0x1b5c0f086d9124e 0x1a44124867900ba 0x5743f342498352) (w 0x11e4208847c8997 0x14242e383eb0823 0xf5a3a6c4cd09a6 0x17433c47dd8f16)) (q (w 0x54c47c842c8fc7 0x8b410780e90da6 0xfbc0f087df0996 0x15a43b385350dae) (w 0x4b43a185db097e 0x1b4408686d5098a 0x9240d486790d22 0x5540ce47e78d96))) (q (q (w 0x13141df419d830a 0x14ec0498216877f 0xefc20785050cee 0x7d409681a10036) (w 0x221c10782110752 0x1e1429a85b9033a 0x1b5426284bf09ba 0x4b436b81e1021a)) (q (w 0x1a4432986cd0d4a 0x1b2c12481a90cf2 0x24e36887e70482 0xf5a0cec43d08dd) (w 0x15143c580fd0642 0x14ca1d4c9270fbe 0x1d443a643bf8fba 0x6e412387c50ee2))))) (q (q (q (q (w 0x18cc27c84fd00a2 0x3fc07c80ed0bea 0x85409686530d9a 0xefc48b820f03ea) (w 0xea407e86150642 0x43436a8499124e 0x19e434886d703c2 0x24e04982490352)) (q (w 0x8b20d4c3190639 0xc04178424982ba 0x157c2ab82c70536 0xc661f4847c8537) (w 0xa9a18ec03b0cbd 0x1542fa43a982e6 0xf3e1e7843a877f 0x108a1ebc39d1039))) (q (q (w 0x79a282c5db0b56 0x5a417341e78a52 0xc27780c88a53 0x3c43a481a28007) (w 0x9c413a83668193 0x14ee0d782a289df 0x6cc02581250332 0x42403c81e68333)) (q (w 0x79e0b8875280f3 0x157e052877f1061 0xa2a3c2a10a8d 0x1e1a32fc05700b6) (w 0xa6614c836f0602 0x180233bc8ff0f21 0x48a3a4c307060a 0x13043794751849e)))) (q (q (q (w 0x48c007891a8eff 0x4c00780d28f0f 0x180421e85fe8fbb 0x4b4150873a8fcf) (w 0x114638384509003 0x1b92436c0550c05 0x8fa474c6410176 0x161247cc0a90f0e)) (q (w 0xeb42ab45858dba 0x140435843ad8762 0x246e06388208763 0x1d8e09687631149) (w 0x247e3ef87b50fc1 0x83a492c0a50d91 0x4b446f47bf8f7e 0x4400a855091bf))) (q (q (w 0x24009855c924f 0x4c2aa455d801e 0x184a2aac00f0012 0x184e36e86570d52) (w 0x24ae236819305cd 0x224a29cc539042d 0x754107492d8f36 0x1ed4119492f8472)) (q (w 0x57441a47b588fa 0x24c609688ea906b 0x160a499c0b901dd 0x43438a43b18762) (w 0x2ec2e645838e32 0x1d9435849358586 0x130c38e4937874a 0x57438a4939898a))))))))) (q (q (q (q (q (q (q (q (w 0x4740e9493b8d3e 0x216434f493d8232 0x24fe1fe804290b3 0x19623dac3e90f69) (w 0x2506009800f0012 0x1c3a2aac7030aa9 0x1b7c4a049438542 0x25063c381768dbf)) (q (w 0x17d2381c3050e05 0x17435848199032 0xdc430f49458c8a 0x252621e8042928f) (w 0x252e35180c70dd1 0x180a4a6c3050e35 0x57438c494f860e 0xe0446749518d46))) (q (q (w 0x254e07d85fe8703 0x1a4a0c8c19103a5 0x18d20e9c62f0176 0x67a4aac8170e56) (w 0x18ec2ae47558eaa 0x18ee127826e8abb 0xa3c16487ef06f5 0x255e02e87548593)) (q (w 0x1b4a345c0550d15 0xdc434848e391c6 0x41439846918c1e 0x231e14588c68e63) (w 0x16120adc10902b5 0xfd41e745858d52 0x77e08481de879f 0x231a070c0e10479)))) (q (q (q (w 0x13042de42838506 0xb2643182c887eb 0xb341a7828f10f1 0x6343c3434f859e) (w 0x2a605489408b7b 0x18da354c18902f1 0x32c41d486381ea 0x21e604b88169077)) (q (w 0x57449d81b90bfd 0x9441278450918f 0x1836129860c9283 0x229206bc0d70fd5) (w 0x13bc35243098612 0x25660c9826689df 0x230a4adc1c10545 0xa8a0b6c17102da))) (q (q (w 0x21e431e495d8f22 0x257e368869b0c3e 0x17f2189c3130a9d 0xc4a4b0c70f0372) (w 0x14c3024313861e 0x92c05c822e92c7 0x1f1e09287c692cb 0x11f24b3c3c50729)) (q (w 0xc62084c1090216 0xb841534319865e 0x1f3c0c58948854f 0x23c425a881492d3) (w 0x19260fe8648902b 0xfe61fc811f127d 0xdea49fc1250075 0x11aa4b5c28f05c6))))) (q (q (q (q (w 0x10b24b6c3fb07fa 0x23b4237496f8082 0x1ebc02985f692e3 0x4b428f491b9236) (w 0x173e04a85ce8a3f 0x16d24b9c77701d9 0xa2444845b5887a 0x22463b482328513)) (q (w 0x25124bac0c7045d 0x15fe32287190afe 0x22121d8c3b110a5 0x214c31f49458176) (w 0x17ba4bbc3890586 0x4b42fe4935926a 0xc1e183856092f3 0x1bda2b0c12d0e1d))) (q (q (w 0x20ba3bfc9390efe 0x43438f47778eee 0x24e626284c30e36 0x1c423bec0970ef9) (w 0x114c2eb83ed027a 0x25ee2ce871f0e0a 0xb1c20984190ba9 0xe4c00087f50776)) (q (w 0x15644bd86e70672 0x1e3c2d2856d0a12 0xc9417f85070502 0xbe41b382f7057e) (w 0x1c1c1b9836d11fa 0x14c36087050d86 0x189404b80ff0c06 0xbfe2ba810d01fa)))) (q (q (q (w 0x1d8417f88fd0cf5 0x13e427d84fd0bb2 0x3f4312809701e2 0x1b5c07f860300a6) (w 0xbfc07c864285ff 0xdce49688a485ff 0x1c421ddc1ad0545 0xbfc17d86d706e6)) (q (w 0xbfc18f860300a6 0x142609687be85ff 0x12c02e81250a75 0x1d842cf88a5080e) (w 0xd9a29dc2a105f6 0x92c34d45598ef6 0x21f4078456d8c7a 0x11243b186548bab))) (q (q (w 0xf9c243805d05f6 0x73c0d9877311b6 0x24142b6477b8396 0x174c3b884ad033e) (w 0x1c4c07884f909fa 0x7f4217805d0a62 0xee41f1848908d6 0x125c23f877b073a)) (q (w 0x9bc0d980f9021a 0x3f419087910546 0x249c02e85308773 0x11a41f387f50016) (w 0xa8c19083b90826 0x3f413787910366 0x35c0c987508773 0xf8c3fa841508de)))))) (q (q (q (q (q (w 0x9ac14180f906ae 0xe4c15f85d481af 0xc8420a849706a2 0x2cc422435180ba) (w 0x3c00b886b0542 0x4c22486550f0e 0xd4644a83510012 0x14ec150857706cd)) (q (w 0x1c340ae880a8913 0x122430f863d0d36 0x20342058325095b 0x62c0c988af08da) (w 0x4341a8809304ca 0xc84135824107de 0x236c1f382fb051e 0x3f407f80d70ee6))) (q (q (w 0x12b21a8c3b901f2 0x102c23183250086 0x93c24b835b0126 0xd4408e84870406) (w 0x3e412083ef032e 0x236c07e832104d6 0xee406b83e70ee6 0x1f7c11a869a86a3)) (q (w 0x20c3c480b30072 0x1d9c3b082f5057e 0x14c07884f909fa 0xbec3b982410bfa) (w 0x102c19284888073 0x121c101849706b6 0x12c0d687db0f0e 0x43404987cb089e)))) (q (q (q (w 0xbec3b988db01f2 0xf9c1a882a30072 0x3f4190828301ae 0xbfc1dc80ff04d6) (w 0xb2c099805e8073 0x10543a988d30fa6 0xe4086890711fe 0x9ac07f83510546)) (q (w 0xdf201cc3b901ae 0xf84235877312d6 0xe601c849107ca 0x844224812d0eed) (w 0x88c190821b0442 0x1a6c2dd870c81af 0x2294479863d0f5a 0x1d9c2ba876106ce))) (q (q (w 0x3c427c84fb09fa 0x35c220880d064a 0xc8407c810d00ba 0xc5c17d846d0446) (w 0x124c136847107c6 0x8c09b41338126 0xb2e31681ad0407 0x1a1411c80cf0221)) (q (w 0x35c09980250c16 0xb2c15180610292 0xf8c2de82790ee6 0xa0c238846d0052) (w 0x3fc134826d00c6 0x124c10d82230442 0x1543b140298072 0x71c17d85fb0546))))) (q (q (q (q (w 0x25b436781b303a2 0xa601486fb11e2 0x18f201cc13711e9 0x11b2030c69b1016) (w 0x4ce13780d78926 0x19da0a4c18b031a 0x6b40a48005119a 0x1d4c47881370046)) (q (w 0x86c33b4005821a 0x6ac0a488c102f6 0x4343a980050076 0x118c053400591e2) (w 0x18430f403b862e 0x3ce2a980f280c3 0x172c19780bb0cd5 0xe7407986930c5e))) (q (q (w 0x24c190803b07ce 0xee0a982ff0922 0x1a4a079c379092d 0xcbc31a861710f2) (w 0x1684280857906ce 0x6bc09284070b46 0xa84205803b0096 0x18401c800b01e6)) (q (w 0x99410280930642 0x3e407e80ff0f96 0x23c408687910482 0x140b8815307de) (w 0x230201dc2ff0052 0x1a02079c2210436 0x8c09b87cb007a 0xec07c81ab035a)))) (q (q (q (w 0xfbc478810d01e6 0x6b201dc029000a 0x11b401ec1ab0d06 0x1401d844102d6) (w 0x1b8446f86c8800b 0x18cc2eb86d28077 0x5262bf8977065e 0x92c27c87670fbd)) (q (w 0x18d4374861710f2 0x3f417f8553021a 0xe0a0bdc02901f2 0x18f2141c0ed0e56) (w 0xcbc47982a110a6 0x17642ba83670597 0xcbc14184f909f6 0xc5e07c82ff021a))) (q (q (w 0x5ee014817b0d25 0x3f40bd8321062d 0x1d8417b417b8126 0x16740a4803a862f) (w 0x3c427c84fb0bb2 0x52629886d08077 0x13ec2ba88990f71 0xd460a480f10f56)) (q (w 0xd6e2e5832f0f3d 0x1b821bcc7dd11f1 0x1d8418b88a50596 0x3c427c84fd0bb2) (w 0x1054238805d05f6 0x9ac12788f106f2 0xc84014810d01f2 0xb2e07e82ff02f6))))))) (q (q (q (q (q (q (w 0x11a41f3839d0075 0xd441b484970816 0x1040fe842d00ba 0x43407c823910de) (w 0x3f417f83210052 0xee0bd826f0366 0x174020c7a9033d 0x6cc01d8153062f)) (q (w 0x3f419082cb04de 0xee1f7817b112a 0x83c2d28475078d 0x167410984e510a6) (w 0x5fc0db85d909aa 0x13e427d89730192 0x2ec358812d0292 0x17d430a86d1077e))) (q (q (w 0x194c36686c90c66 0x3fc07c803b0db2 0xc84014810d08a6 0xa615180fd05fe) (w 0x21bc47885bd08d9 0x9b4134803b8926 0x5ec01482210436 0xa40e380048053)) (q (w 0x15542608672800b 0x5ee110821b0053 0x80e0d682030355 0x190436a832f0761) (w 0x208a165c4c10dca 0xfa427c83690f8a 0x1c6419786b1104a 0x191431386d90e26)))) (q (q (q (w 0x52c1f782670dd2 0xb2c0d5817b0406 0x21ba165c1ad0096 0x231412a83518436) (w 0x244c3fb886a8707 0x80c0a583570ee6 0x3e40bd82cb04de 0xe0c0d5800501fa)) (q (w 0x474128886e8597 0xd6c36a42cb8596 0xd6e26086e50c82 0xd2c21a81f3053d) (w 0x11dc23e8367074e 0x15d41f4838b083e 0x1c4c2ec85ab0f8a 0x18c409c84f909f6))) (q (q (w 0x1c64339832f0176 0x191431386d90e3a 0x19c436287090dd2 0xd2e0bd826f049e) (w 0x231412a879301e5 0xc841ad834a8717 0x7cc1a4829e8697 0xd9c1b18433086a)) (q (w 0x15d420f847708fa 0x13e427d85ab0f8a 0x244421141f387d2 0x13e40f985ab064a) (w 0x4e41f4805301e2 0x1c7438c86730e26 0x1b1438486050db2 0x220c1cd41f38ce2))))) (q (q (q (q (w 0x108c20f82bf0936 0xf1a14fc5ab0f8a 0x37c0d785a9024a 0x3c43ff804b009e) (w 0xfa414f84f90b36 0x180436a870f0272 0x1af42aa87150c46 0x7cc26086690c82)) (q (w 0x9bc12782350696 0x5c40b4838b02f6 0x3fc07c82cb02a6 0x5ee07e8321000a) (w 0x7ce1c181690715 0x5ec38d84c10e3e 0x14c227417b800a 0x1b5c38d87111212))) (q (q (w 0x5a432a42358c06 0x231446c83830436 0xd6c38d429f8db2 0x20fc27c42cb8982) (w 0x1c643ff832f07d2 0x189c36c86e90e26 0x81c23f84850e3e 0x5c40b780d300fe)) (q (w 0x34e11d82390166 0x11f4107840106cd 0x13ec3e284d50aea 0x1c4c197863109f2) (w 0x191431386d90dd2 0x25ba1a4c3210e3e 0x12141bc434b82e2 0x34a1adc793119e)))) (q (q (q (w 0xd6c339834903aa 0x1a2069c3ef0696 0x13443e18313009a 0xca419985c50b8e) (w 0x1f14270847d0822 0x85427c84fd0032 0x33c2af87ff0ed6 0x1c2436286710166)) (q (w 0x1ecc27c85c8809b 0x13411e81530627 0x1c7c0d981d503d2 0x23cc201404d83de) (w 0x16ac2ce841f08aa 0x54c3ff84f909f6 0x13411d82390166 0x136389871f07d2))) (q (q (w 0x13438c81710509 0x191431386050db2 0x3fc07c86730f32 0x9ac07e8321032e) (w 0x21ba026c1c1037a 0x1e4c3e084850f0e 0x3f407c80d3009a 0x6f4135826d000a)) (q (w 0x1361f7817b0382 0x11e424f849d0111 0x13e400c84f10f8a 0x1ffc08883e9042a) (w 0x2cc06787150abe 0x1a1411e828503aa 0x1af433484990472 0x33e26086bf0e02)))))) (q (q (q (q (q (w 0x54c0ea82370625 0x4a410a897281a7 0x107c25084a30112 0x13e400c84f10b56) (w 0x2cc06687ff0f46 0x1c541f480d30476 0x54c0d2817102de 0x180436a870f019e)) (q (w 0x1af438086bf0c46 0xb2c38d86690c82 0x3e41f7804d0982 0x3f4190800501fe) (w 0x173a026c17b04d6 0xb6c22f40898766 0xc2c2c585b907b6 0xbf41d083da819b))) (q (q (w 0x1ae18a806a819f 0x102032c065129d 0x1ec2a640d380a2 0x56c0d041118686) (w 0x5ee0a9882a82df 0x20a20a3c171028d 0x61426941a582ba 0xb2e3cd8308830b)) (q (w 0x3aa16dc32f1009 0x2e42af430b8ab2 0x7fc25d431383c2 0xca6029860083ff) (w 0x2600780090899 0xd26029879d0b91 0x876112821d0f0d 0x83a0d8c1b10545)))) (q (q (q (w 0x25c1a4422583c2 0xd2e1f784268693 0x5e0088015002d 0x12ea1a4c2a10691) (w 0xcbc1b3435b8782 0x2554141869286f3 0x10f43a582e48717 0x109c16f80a685cb)) (q (w 0xe9e2bc836685bf 0x176a1d8c0a51041 0x1fec2ef43b988f6 0x9440de88c28783) (w 0x94432a43e582d2 0x86c1374423849e 0x10f618283f48867 0x52407780b70c55))) (q (q (w 0x1b62220c6a50ca6 0x5240d988c50112 0x3ec31986150642 0x24c07f86cb01ee) (w 0x9a044c7e30cf2 0x1ac2918145056a 0x68429084e3062a 0x3f436540278372)) (q (w 0x1ac262802680d7 0x14843c5844109be 0x284190812d0342 0x6e43f18149012a) (w 0x237433c80890bea 0x17d40dc81490642 0x1b443f186790112 0x16406f8838804f))))) (q (q (q (q (w 0x7b2035c2b106ea 0xc541ed4089810a 0x6e41df8148828b 0x200a0a4c6790bea) (w 0x1ebc410873500d6 0xe7431986cb098a 0x16f432780f701fe 0xc840a482210436)) (q (w 0x1a9432986cd0c2a 0x9c1a886790d9e 0x9c111809304aa 0x5263a3820880d7) (w 0x8342fa80fb0641 0x12fc2b285350372 0x130401382110cf2 0x1b4215ac06b0db2))) (q (q (w 0xad41bac679025a 0x8e40ea8148856b 0x1b6426080270422 0x54c1ba809300d6) (w 0x9e0138269056a 0x17d2035c0f50641 0x117a0a4c51701f6 0x17d418a8145117a)) (q (w 0x86446281b3038a 0x52436c817702d2 0x18cc19080fd0d96 0x82410681d500d6) (w 0x177426a80270126 0x1d0c2c785df09ae 0x704242865480d7 0x114c12a88c5119e)))) (q (q (q (w 0x12ca0a4c211120e 0x9bc0d981c5109e 0x1b4c0a486d911f6 0x215410741498422) (w 0x3f430a8321110a 0x24c0cb82270f1a 0x11cc43b8812856b 0x10c43f884a7073a)) (q (w 0x83c36480b3053e 0xc843198945110a 0x3f407c82410c2a 0x52436582b504de) (w 0x1e2c2e8806b0422 0x137426a84d70b5a 0x9c2ee85df0e86 0x1b2a035c6d30126))) (q (q (w 0x24c01384c5009a 0x1ae36b806b0293 0x954133c3ef04cd 0xa7e35383e502e2) (w 0x5c435383e504cd 0x24c229802700d6 0xa9e1c882a684cf 0x19241f787cd085a)) (q (w 0x191c11c886f04ce 0x114c0358171053e 0x212a035c093004e 0x191c2fa80b30292) (w 0x5c40d5878d038a 0x24c0138197044e 0x222a133c06b024a 0x1e2c19080ef01f6)))))))) (q (q (q (q (q (q (q (w 0x2cc0a487431042 0x7f44868786853f 0x1b420fec169119e 0x1b64218841f07d2) (w 0x5242ef85ad03fa 0x8ec11e81530dae 0x9c22986cf053e 0x52613386d30126)) (q (w 0x95436c84c10bc5 0x107a0fec0930292 0x10c40d581530fca 0x99c36982550db2) (w 0x1e340fe806b024a 0x89c01381970292 0x121446740278126 0x43436a406b823a))) (q (q (w 0x211c1734149804e 0x108c13741fd88da 0x5c40b4875301e6 0x23da11ec1c70d9e) (w 0x1d4c48e847100e2 0x8f4101803d035a 0x9c36a8093038e 0x20620a4c3ef0292)) (q (w 0x3dc319423d8166 0x1cd408686d90766 0x9c36a831f0d96 0x16bc1cc426785f6) (w 0x18cc12980cb0476 0xe741d183b30d92 0xbec36583cd0e6a 0x8f611e839684a7)))) (q (q (q (w 0xb04140857d06ed 0xf8c19f823d0d92 0x1b6412983d30636 0x1b3c35286a70d9a) (w 0xafc25f85010daa 0x15417b82ad05ea 0xbec3a185690bea 0x1b42129c6d5021a)) (q (w 0x1b4c21681530a3e 0xf8c11e86c90586 0x8f615f85f500aa 0x8f436582530e6d) (w 0x99c2fa805505ea 0x12fc3a185010ad2 0x52433c80270126 0x10ca11ec2fb07de))) (q (q (w 0x119420a86550846 0x1543c186d084a7 0x1b540d981d10bea 0x1560a48679004e) (w 0x4740c9818d10dd 0x154238846f04a6 0x24c11e80270daa 0x130c00286ca80ab)) (q (w 0x52408686d88293 0x9e01386d500aa 0x8e202ac2c30781 0xa8a01fc23b007e) (w 0xe8c39a4149838e 0x7f629481fc8473 0x8f61b5836f0aad 0x8c2129c5670b21))))) (q (q (q (q (w 0xf8415e42318986 0x1782133c3e30ede 0x3fc19442818542 0xe4c46b8394853f) (w 0x2b605688b0856b 0x1b5404b836d015d 0xed404580dd00ce 0x1d8445a86d480cf)) (q (w 0x1bcc14f80ef09fa 0x32426a87f8815f 0x1a1c449812d09f6 0x13436a83210e1e) (w 0x3e445680b301fa 0x1bcc14f80af057b 0x1bcc14f82bc815f 0xc2c1b6856a857b))) (q (q (w 0x4f2160c0970efa 0x141c16385a507d2 0x1df4185836d065e 0xbac38d86d5012e) (w 0x180438086bd0606 0xb4407e862301fe 0x3bc27d859d015e 0x1c3c379829f057a)) (q (w 0xc0c0338510858f 0x13c432087010d7a 0x3bc27d84eb09f2 0x156c2a584c7053e) (w 0x188c07c80ff0c02 0xaf405782d101fa 0x11d405640678de6 0xe742d280dd027a)))) (q (q (q (w 0xda41b683e70a0e 0x25c160877d0616 0x13e427887010d7a 0x407784fb0b3a) (w 0xb1417586d5008a 0x188c17d870f0606 0xa7c15e82d101fa 0x190403382c7015e)) (q (w 0x1bcc07f860101f2 0x1b94063869e8003 0x19e08e886e808b 0x1f1426a859d06a5) (w 0x1d04096851b0a3a 0x57437786cb03c2 0x6cc37880670d2a 0x19e37a8189031e))) (q (q (w 0x19c37a83e90ddd 0x19e0de86f10cfa 0x1ab449088070519 0x25e0ae83e90dd6) (w 0x1bca056c48f04dd 0x80c0a989210266 0x12e437b80970546 0x44a04bc6ef07d2)) (q (w 0x634101867d100e 0x1bbc0568097085e 0x25e3788067022e 0x167c3bf883d1261) (w 0x132c124854304c2 0x80c37781e10cfa 0x25c12081930316 0x25e03386f1022e)))))) (q (q (q (q (q (w 0x123c0c684b90efd 0x944444886f0076 0x19f201dc117023a 0x44e0b480af9002) (w 0xec0898203015d 0x1a5408b86ef0d96 0x1bd403386f1012e 0x19e0f088288077)) (q (w 0x784392876912c9 0x9dc20e86b8812f 0xbfc38d40af84e6 0x180a099c4c10227) (w 0x1443aa418f81fe 0x9261f784288327 0xa8a146c0510f55 0x1e94377429f80ba))) (q (q (w 0x200c45b8362857b 0xde2160c5dd0aea 0xa3c42642c58542 0x1d2445486f2851f) (w 0xb9e06985fc858f 0xbae02587451265 0xa362fc87210519 0x38214bc2970ae5)) (q (w 0x5dc3f4864901ca 0x90c4ba40e184aa 0xc0e3e287670822 0x64a099c1330e3d) (w 0x54c4ab41938172 0x47608e82588617 0xd6a12cc46710f5 0x11c218dc28b0906)))) (q (q (q (w 0x1054238431f8392 0x51626281448653 0x25aa149c2930635 0x89c46342e985d2) (w 0x33626280cc8637 0x22164c81b0591 0x41c43f40098246 0x44613a81108247)) (q (w 0x2182143c2870525 0x13640754293898a 0x9543c980a8867f 0xd4e0a988328153) (w 0xd6e32284c10c81 0xcfa165c2cb0b91 0x185a19fc05d0172 0x1dd4417436d812a))) (q (q (w 0xdde0b5820286eb 0x4b402e80950191 0x17a1bcc5510b7e 0x1ba202fc007001a) (w 0x198c30c439391c2 0x12f4359826e8733 0xefe02e866e876b 0xf0617a88b31151)) (q (w 0xe6a1e6c5c90bf1 0x9321f1c397113a 0xc1434f424d83ea 0xca60e1832887cb) (w 0x108e169827310c9 0x2202219c0a5102d 0xf761ec83dd0602 0x18ba220c2c305e9))))) (q (q (q (q (w 0x74a226c0bb018e 0x19ac07641d38aa6 0x245c32887de889f 0x13ec26a84f90ece) (w 0x1f7c3ea87e088ab 0x205a231c7c50ece 0x21541dc44678f02 0xd6a16dc32f05b6)) (q (w 0x8040ff4469800a 0x9fc13d842c83ff 0xab42ab420182e2 0x208442a881e88e7) (w 0xb4416c841c88ef 0x50c09d840485a3 0x1a741f4869a880b 0xcc152854c88f7))) (q (q (w 0xaac19a832b0cfe 0xfa41c682f905a2 0x1d8416184410b6e 0x1d0c2c085df0b5a) (w 0x1c1448086cc85a3 0xcae1fb83f10dba 0x1ec21c6c0510c01 0x160a243c7430e6e)) (q (w 0x7d40c244898986 0x10a20c2c4a708be 0x254395449192b2 0x12764a386ee8937) (w 0xf2250c26b11fd 0x5a410144a38316 0x130c11c44ad822e 0x1244142816c8473)))) (q (q (q (w 0xa161f7816d82e2 0x4ac3e184e100d1 0x1eac10a821309fa 0x189404a866f105e) (w 0x19b407c80fd0c86 0x1a602887050d82 0xe6c1ce82bf060d 0x190c49b86e7072a)) (q (w 0x229c04a862501ea 0x1a437a893900a2 0x75434481b91212 0x180c042808100ea) (w 0x1d649c88a680d3 0x20603a80a50dad 0x204183c2ff0de9 0x1a634480690e36))) (q (q (w 0x1354107812d0e21 0x229c344408189f6 0x131e3128491812a 0x3ec07f86f51272) (w 0x204344406980d2 0x1440c786f48997 0x132c24880f11272 0x63e0ea8689012a)) (q (w 0x67c09381b50999 0x21ac31581530346 0x1e1428080ef016e 0x1b043368075097e) (w 0x14432189390e0a 0x1bd407d80f50c06 0x1a240c7862501fa 0x1a603481ed03de))))))) (q (q (q (q (q (q (w 0x1a2449c80b309fd 0x132c076407580d2 0x1bd407e8625012a 0x1a405981d500ea) (w 0x254040888480d3 0x6e428c814480eb 0x224c17d87648103 0x1c6c20a86d708e2)) (q (w 0xecc388812d0102 0x9544a0826b0e3e 0x1c42040c93900a2 0x6cc49c80510f06) (w 0x3f437a808104de 0x3d432180fb0c06 0x1892040c2230d12 0x34a076c08110ea))) (q (q (w 0x124604a818f8372 0x5dc0a980ff0c06 0x24e426086f50e3e 0x204312806901da) (w 0x1a2402e86890e36 0x20604084c680d3 0x4ca076c8e50dad 0x20449c86f5021a)) (q (w 0x25419f406980d2 0x20607f86030372 0xcfe02e893910e9 0x1e2c49980f50c85) (w 0x17419f86250e86 0x1a2403486a11272 0x1a2c0ad8074867f 0x180c38286c10102)))) (q (q (q (w 0x24cc27e87710172 0x3fc43680f90c86 0x1dc40b7819280eb 0x44a040c93309fa) (w 0x1bd407e862500ea 0x1a43508689067e 0x208403b838e80d3 0x1d63a185810182)) (q (w 0x1de49c81330de9 0x92c034817b0359 0x1c7c03b86430172 0x212c45c41138d42) (w 0x1dc08980b900d2 0x1dc17586a10c86 0x8c203bc6a10c86 0xe0c1424113860a))) (q (q (w 0xb92099c06902e2 0x52c18e416f8b6a 0x26411a417b822e 0x5a408e41938dae) (w 0x22e40e38840846b 0x1d426842e580d2 0xb0c220805700b6 0x232c23985df0ec2)) (q (w 0x190a175c5df0ec2 0x24e439a83a501ee 0x96e12d890e863b 0x1a82076c3d301d9) (w 0x1a4361825b0e9e 0xe9432183a30e3e 0xbaa12dc9390e6a 0xd1c38286c10cda))))) (q (q (q (q (w 0x24e439a83a10e6e 0xc74301825b0e2e 0x1e8408b820284b7 0xa2c14742eb867a) (w 0x1b5c39182bf06f6 0x1d8436187070e22 0x24e439a839d0bbe 0x96e12d86e708a6)) (q (w 0x834108888d0309 0x1b5c44980a50332 0x177426a87050cda 0x1e2c26e85d10b72) (w 0x24e439b83690e86 0xacc440840b0862 0x50436087350e6e 0x13742dc84b308b6))) (q (q (w 0x24e438b825b0e3e 0x103c38841858e0a 0x1a8439481d709a6 0x117c2528439050a) (w 0x1a40cb87050cda 0x176c3b384dd0b72 0x66638f841908a6 0x1a8407a84330c85)) (q (w 0x61407686d70266 0x1cdc3a1878b08a6 0x122c3eb40ed9272 0xf4438841339192) (w 0x20b42cb85a707da 0x1b041b781330e3e 0x1cdc2ee859d0e0a 0x1c6c49c8735073a)))) (q (q (q (w 0x4ce36b841901da 0xdec20384831215 0x1f2415f821d024a 0x1b9c17881ad035e) (w 0x229412982a10096 0x1c1c36b871111ca 0x1d842ee859d07a6 0xe7439b83690bbe)) (q (w 0x1c5c03489390e6a 0xfcc03c41858266 0x199c107801903e2 0xb40d78125026e) (w 0x224c05288310096 0x19b436b836f0f1e 0x1d4c03487050d82 0x1d0c3c585dd09aa))) (q (q (w 0x3b438d8737068e 0x61438f83af0266 0x1c5a00cc9390e6a 0x142c38f81990966) (w 0x10bc3c785570b82 0x118422f80cd0566 0x6f40e0871b08a2 0x1a438286c1038e)) (q (w 0xd1c1ce84dd0b72 0x6cc49c87370e6a 0x128403b40198032 0x634079879101ee) (w 0x11c4194846f007a 0x180c4a680690e0e 0x126400c82e505f6 0x2532032c01900ca)))))) (q (q (q (q (w 0x64032871f021a 0x1960b7819c8033 0x1892034c019060d 0x1a407e80ff0326) (w 0xf200cc0190dea 0xcb423e406988ca 0x16cc264851103ba 0x116421d83cf0b62)) (q (w 0xc400f81870282 0x23ac0d18565055e 0x177c2cf84bf0f0a 0x141416a85db0f8a) (w 0x159c465403187d2 0xe7c1d0878e80ef 0x3360ae824480f3 0x189c262810d0c45))) (q (q (w 0xa9c46840ed8986 0x1fb412a86470f9a 0x71c12a88cf07de 0x7cc0e080a9090a) (w 0x227c1464133846a 0x1efa0b7c2a3098a 0xa8c0b7838d0ac2 0x3b6076861882df)) (q (w 0x1d6412a81890159 0x63c2fb40ad823a 0x5bc16d411d8dca 0xf14385811d03aa) (w 0x6412a810101ca 0x4720c2c2a3073a 0x6141de8267052e 0x9c213874b057e)))) (q (q (w 0xfbc1ce8019021a 0x11fc09982a30642 0x54c0a78151095e 0x2b405488d9039a) (w 0x121412a879310de 0x5e400681ec823b 0x1214437811d007e 0xfe056813304aa)) (q (w 0x1ef40b782c7090d 0x73424b836907c2 0x5340a88153084a 0x2a443781ed11b2) (w 0x233c15d83210266 0x43412a80ad007e 0x11d83aa 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1080934836585889873),(1,1825580289944514897476308764278790),(2,1974497),(4,8412526041763293757582),(7,1026919682631073931),(9,1026919682631073939),(11,107212048482320),(12,114),(19,86),(20,9298239976027773534337),(24,11693395901397533929811390012770551132068507861026),(28,792729752960106630),(29,128657894252640),(30,128104917229738),(31,1139545410731729048),(32,216198623455789070),(33,8707921672960638042284),(34,1080983769819512859),(38,123707608916097),(42,576520133112717354),(47,9866182799),(48,56220806680834478296236074),(49,1245335),(50,9335137998015148032176),(51,576523978181787674),(52,1085497817961980074),(53,1139542662825083061),(58,70374851690515),(59,576519582283071558),(60,117269494288334069109948482),(62,127242468005662085500534803),(64,2028404386283890336000933097512974),(65,120960977551507),(68,14161445043),(73,1523798),(75,563013179299569689),(79,1540294300318351379),(83,1062978719844090060),(84,1139513522142937256),(86,16980074669),(87,199027308986435),(100,211692274780913678),(102,2596457946619690480110059634679842),(103,1585337444088897613),(105,216198623455789073),(106,119859250954395),(107,132506990354608),(111,15089733908563463725062),(112,1139522318705795242),(118,123155503915032),(121,1026922431678636204),(129,80273610948643),(132,203417369329699),(134,2072817),(135,873792345753075846),(136,2028471242300489109506482273075206),(137,68727060832285),(138,14905419600110310195234),(142,9335047899631100256408),(145,262473513392659557448776220682),(152,10847144907794660253702),(153,16980074671),(154,11678318759),(155,11275657350),(158,891425031278863905493223014470),(162,1585329197751697425),(163,1058448728514699406),(164,16174686254),(173,30225580726323877744304167),(175,2170465435547780508135207559380998),(177,10994520702001000833034),(178,10994736874783114616842),(179,10994736881380184383498),(182,9298240006267967332527),(185,1062978716488294539),(187,139100771729578),(189,8634125667475641458857),(200,8855504605810728960144),(210,4722848400468722704410),(212,8892357580805304238225),(216,93469629595694),(233,119859250954267),(239,247607957310045204831870730246),(243,76171218808635065097347241),(245,12483723443),(246,12081062034),(249,139100771713199),(254,623994626214584608231733461167),(255,139102986379445),(256,129205704024239),(257,96768768688296),(268,1139513522478481561),(274,1396179110363185174),(280,68725986951197),(284,68725987041360),(286,123314123386405015691821122),(290,2596457944502815885657300934148130),(292,15839617194),(294,1000293334364073784938147889181),(297,4722848424660730306640),(299,1139513522210095258),(300,1053963273782329553),(316,1638599),(320,576517383058546710),(321,1288131758479073302),(323,139102919499964),(324,1008927827197239452),(328,3039519),(329,7584096344),(332,576514084456439830),(333,555396320233986056471815510634630354583562),(335,1425423),(337,1425454),(346,8117553796211801292946),(349,139104597409979),(350,1053965465825337440),(352,66194370797589734380724246),(354,12618090917005437362198),(355,131956428898385),(356,129207784661197),(357,4169428079250210168846),(358,14228807826),(359,1053962723422060682),(360,21269980674613375845249318367881609230),(367,1062978719844090065),(371,5313121686781776183318),(372,15906595021),(373,8855504637148823683247),(383,16175079538),(385,8458685869592918490303781568659485),(388,12322934004626560786446),(389,94011465785370),(393,517961789863297053),(395,26391433527318),(396,111829881547431942942285874),(397,72544182901655031775617067),(399,1085495067505189009),(400,1245207),(403,2028466291749516060052333485178886),(405,24832065637),(408,132502963167313),(411,12470404365078758055954),(412,12470512453668838203410),(420,463918595743883281),(421,15839617226),(422,1008905284121591904),(423,1053962719663898762),(424,103366643884202),(425,129207783481387),(427,1044958823440687288),(429,1135039057962737692),(432,1026940025743884441),(438,119856968712215),(441,56630687957006),(442,27490945122326),(443,1058442681200779432),(444,5608467799828595073066),(446,1026944424662892738),(448,9335151511563211866289),(453,1288149352678916118),(454,1080943082922696719),(457,1135035763588563019),(460,1008889888005423130),(467,1932092074401251350),(468,71335294308874647374266543),(470,123314123386407213708361757),(472,8590647322),(474,911200341589544677946864574544),(476,576524531696025650),(477,96768432914478),(479,30789681405977),(480,12323433926726932578318),(481,102264782405655),(483,108816532138533191453835302),(485,93702893078760104319565851),(486,1288152648394735638),(491,193528878473313),(494,1010265462251925879490217705538),(495,1008926170479853643),(497,120410080493714),(498,1080966171660525626),(501,194620672491619),(502,194621209395299),(503,227),(505,14351864159359312551942),(506,563012083009585200),(508,129207985717422),(514,1612345298024603689),(518,13577312604388663763017),(520,112443752373284640605503538),(523,131957033337000),(528,1630433370859986986),(529,55497419007054343473973257905394745414),(542,563012083009724464),(544,1504261105521393678),(547,2744631),(548,98967590600806),(550,102265051111451),(551,414381199000289302),(554,10589223795069578067990),(561,1032518465439183130984138104858),(563,517946395291000854),(564,1135030811625529372),(571,846779542873243670),(573,1053944575104409658),(576,1585329197751664657),(579,8265123200115296305174),(580,1053913238821748833),(584,508932599234895889),(586,15089733922307694616582),(589,157236270161945),(590,1008889886260535383),(592,1026924631440089256),(593,1049442628838744237),(598,102816149790893),(607,3539072),(612,14351864145614343323654),(614,14315123789751604543522),(615,14942159955973048975366),(616,15089733908562725388294),(617,15089887040847405711394),(618,3449143),(619,3481969),(621,3547451),(622,3383424),(626,14499591230488700059682),(628,3350805),(630,3514649),(631,22951780374),(632,3416349),(634,3547421),(635,3383583),(639,8590319642),(640,3547423),(641,14647165183078376472610),(642,576519582752784426),(644,3800254485006878162958),(645,3186987),(646,102816686686381),(655,576517380306714638),(661,3383607),(663,1844890605994411081750),(664,463897153052524558),(666,3547447),(668,30225248653401504820248600),(670,3350841),(671,576493741612089370),(672,6862873421732043423791),(675,1612345298024849455),(676,80273610948709),(679,14942313105852063088706),(680,80273610948710),(681,119857236893723),(682,1080962878159519856),(686,810742502202245148),(687,47832514314266),(688,131948911910951),(689,2744635),(691,2744448),(692,3514703),(696,3383639),(698,3449175),(700,3514711),(704,3514715),(706,539779337260333621221463228444),(708,1053922586415644778),(714,102816082509963),(718,3449191),(719,3481959),(725,3416427),(726,3481963),(737,3449203),(740,19193315345),(742,62127373238289),(745,3416445),(749,3408000),(750,3440768),(751,3473536),(752,576509136654090262),(754,9335151511563212128460),(757,123623216985055448723996682),(758,102816485294234),(761,12507189738243388162054),(774,120409073991837),(777,539769061058762446553242501160),(789,1751936541212729354),(797,102816686710960),(804,139102986346675),(806,837749804301860922),(810,98967590600790),(812,981864992377716826),(814,183623408468015),(815,222849156487367541195838472207),(819,170430141235238),(823,30789681225742),(825,1135006073687965820),(829,396364600662237198),(831,1630361895557619754),(832,8670987648018593210506),(840,837753100084912186),(852,1053939631262097546),(879,981883686357368922),(895,1053941280395296874),(897,131956764057681),(913,12322934004627232448586),(914,157234122432537),(915,1135039057694302232),(918,1008908577555570715),(919,119859250511899),(920,1819518574713471015),(921,26391433494550),(922,70375254491216),(923,70375254458448),(924,1080943082252017745),(925,4722884455657577693222),(926,79171682689039),(927,1058448728514674830),(928,1360143715536330794),(929,3506304),(932,131951059804241),(934,503638508409663170661393010583121042931746),(937,1135039612953428137),(939,19193339918),(941,16443138194),(942,1139513522008596634),(943,80273610948694),(944,3481935),(945,3800421136335435587598),(947,3416379),(950,8855486591412219510928),(952,3481903),(956,16980418780),(959,138554573062273),(961,576517380373864462),(962,3547439),(965,3514655),(967,14315123807345938333762),(968,132503769120943),(969,16980418748),(970,4243021385369251004438),(971,2213875028713502097430),(972,1135004421198839854),(979,1008926173768187931),(981,216198623187353614),(982,102265051201563),(983,8590114830),(986,284758551601710761349782781978),(987,132502963200105),(988,119852807610407),(989,103366643761203),(992,1139544861244612796),(994,3416435),(995,8633913992243559088167),(998,129207784136843),(999,1139543212648317098),(1000,9335034370685913481267),(1004,1666395090623021115),(1007,1414193508939948058),(1011,9335119933581074186256),(1012,139100771664026),(1013,14698438810),(1015,9298240006267967611082),(1017,29922832695026112912244742),(1022,842269349196808334),(1025,70375254491224),(1028,837768498281513018),(1029,3210003717241516040217),(1031,30789681201166),(1032,132506990739625),(1034,76473450416684750496833712),(1035,157234122432534),(1038,193521630584924),(1039,70372502683670),(1040,8590147606),(1043,47834125090833),(1044,576493191252230170),(1046,122408351372412926619615298),(1047,19193520150),(1048,19193847834),(1050,11585037213481465954351),(1051,170430141235250),(1053,120409074057373),(1057,19193348113),(1060,8634085135073625366571),(1061,8590147601),(1064,1085496718383251629),(1067,139104060407965),(1068,8855274904080005603375),(1069,132506722107537),(1070,183624683593798),(1071,1012735900393173226457181380626),(1073,123155570753564),(1075,1630361895557636173),(1076,139102986395829),(1077,102815746965650),(1079,103366643843242),(1080,70729097265498520244568235),(1081,1666447868389384242),(1084,1288077326143430681),(1085,1053963273782329548),(1088,123315045737123898500644930),(1090,19193348121),(1091,1396179110363332646),(1095,163425616307353245215308726278),(1096,1292565532004139034),(1097,19193847822),(1098,132503702012077),(1099,157236270391355),(1100,12618090910408166268950),(1101,1360113478899384337),(1103,123151745146919),(1104,129207784546474),(1105,62127104802833),(1106,1504258906229702670),(1107,8590319638),(1108,1008885488952279121),(1109,188022394642514),(1110,1080966175620202523),(1111,1085496717980573866),(1112,47832514314254),(1113,1504264404458881038),(1117,1914089222441812010),(1119,1026919682966675598),(1120,8412526042313250930856),(1122,139100771778736),(1127,9335151511563211866284),(1130,96768768688143),(1132,139100771713193),(1135,1612345848116207663),(1137,1053965468308422745),(1139,139100570378413),(1140,1080983767806246939),(1141,13208386729564038815782),(1142,8744810635517526139046),(1143,96768767614991),(1147,1058470166910853254),(1151,8412566580757278351528),(1153,1062978719843836079),(1158,12617900201),(1160,120410617364555),(1161,66195846802871445708161179),(1162,1612345298024849446),(1163,1396179110363332630),(1164,810742502202212376),(1165,981863892194385942),(1167,35063091929836598136889370),(1168,563012083009732650),(1169,70375254491153),(1170,14630469655),(1172,1843223),(1173,9298244509318241558704),(1175,11437828105245613670422),(1176,13208386729564038815791),(1177,157234122432526),(1178,56220363783339072847036445),(1181,8855491099955487432747),(1182,1080963428250927248),(1183,96768768434215),(1185,131948912238663),(1188,76473450479738993033724076),(1189,1135026965348057115),(1192,9298212957725321977899),(1193,128653128974352),(1197,11879653422),(1198,132503769120814),(1199,1288131758479573094),(1200,1080943082251624495),(1201,138548129792015),(1203,1139531116342124698),(1204,76473450479738993235148974),(1206,16175112400),(1208,72846414644858892733243558),(1212,79167991635984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576592,get4 s2576592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2413c802506f1 0x10940ba823707c6 0x10b2012c06302a6 0x1cc09a802501c2) (w 0x64407f80f700de 0x4640fc81e9118a 0x4cc15183ef023a 0x2b401f88cf0576)) (q (w 0x23a012c10d04aa 0x81a031c35900fe 0xf84080406f8436 0x5340a881cd092e) (w 0x18c03780a911b2 0xfc012823b01ca 0x1b6a012c0ad04aa 0xc5a01fc6e5098a))) (q (q (w 0x54c0d982a30642 0x21a4054886f11b2 0x2b40998255004a 0x54c26a892e804b) (w 0x4b407880c909f6 0x1ce1ce844e80c7 0x6cc151830b10dd 0x3ec462893d0166)) (q (w 0x4cc12a80ad0432 0xc5a03fc10d004a 0x1fa40a982a3014a 0x864462807f0366) (w 0x9c09980ad004a 0x24ec2628848804b 0x6203fc2a3021a 0x13e43e2812d0e9a)))) (q (q (q (w 0x13341f9819b01d6 0x4ac0838155024e 0x57435c86fd02b6 0x11e417f408f8546) (w 0x130424f86f11276 0x1f14117808f0986 0xfac07584f90ece 0x134c266859907e6)) (q (w 0x49c0cd8155020e 0x1bf40ad812d0256 0xa8c113815d0d72 0x2b62628488811f) (w 0x1c5405680050de1 0x19bc109808e81c3 0x17404a80810f56 0x188431f85ff0636))) (q (q (w 0x65c07e80f901fe 0x9434e86b90dfa 0x38422984c10e32 0x2542047c0ad0de2) (w 0x65c03f86950986 0x180203fc08f02ba 0x57a070c6050982 0x49c09581e303b2)) (q (w 0x19ca072c20d0416 0x1dfa080c34d0986 0x1304384411d804a 0x6e4298412b8e02) (w 0x4ce028871d0e26 0x188c00083490e1d 0x3841e981330982 0x3f407f8321004e))))) (q (q (q (q (w 0x150209ac11d004a 0x3f407f814d90b2 0x23c0ae813500fe 0x4d4002807e826b) (w 0x1bbc261871280ff 0x1ab20a8c12d029f 0x43400286c50986 0x9c4139865c82b7)) (q (w 0x1baa0b7c4fd0ec2 0x8320bac7090986 0x7c42724179913e 0xf1c10781858b4a) (w 0x1bbc15e889f080a 0x55c08381790032 0x167426a8453011e 0x4d4086800502ea))) (q (q (w 0x50c0c283c682f3 0x4b449883e9041e 0x41c00c80e50e26 0x5d4229808f02ae) (w 0x39609a810d000a 0x167426a81790986 0x14407884fb02de 0x5be26185f88287)) (q (w 0x93c13780e503a2 0x167426a813502b6 0x149c0dd873281cb 0x39408081390a06) (w 0x544106820f03e2 0x23c0ab8107112a 0x50c086817508a6 0x23e26a813500fe)))) (q (q (q (w 0x84413487bb0415 0x54c03f84d5011e 0x23e0b7860480ff 0x20ba072c24f0201) (w 0x4d4002807f09f6 0x4d6052802680ff 0x944072407f80fe 0x2b605686f081cb)) (q (w 0x11f4204835f004d 0x167428d87c507d2 0x1d0428e84d5041e 0x53c00c8143825a) (w 0x2b408681b303aa 0xc84020415180fe 0x1fc02e80fd0366 0x20dc013415182a2))) (q (q (w 0x1440cf851d09aa 0x38419080d282b7 0x1fc3bf80fd01fe 0x1aa20b7c1510366) (w 0x1ac437875b001a 0x1ac0f5400d8702 0x5bc0a88197001a 0x7e401281ea801b)) (q (w 0x188a0a8c00d04de 0x56c02881b90cde 0x3f407f800501c2 0x88c1df80ec82b7) (w 0x34137821102b6 0x3603f81d502a2 0x7ec0a8c25503d5 0x34c284896082b7)))))) (q (q (q (q (q (w 0x3fc19080e100a2 0x56e0ad81d501fa 0x5be38984c10e1d 0x14006807f02b5) (w 0x5d61de839482b7 0x1a8a0bcc50900c1 0x14220c2c6950986 0x75403f814f026a)) (q (w 0x61e02e810d02b6 0x61c0fd81510efd 0x23a006c00d02b6 0x224c013415180a2) (w 0x68c290878b02b7 0x53c0c3c12d00ba 0x63e086800500fe 0x5da0c8c3210191))) (q (q (w 0x131434a419390e2 0x131431b41998d3e 0x1d5c303419b8c82 0x3f41e1419d81fa) (w 0x64603f8190839b 0xd320ebc4750031 0x15820eec555098a 0x68c0cf89790372)) (q (w 0x3820f4c18f00fe 0x97c03541eb80a2 0x17e4262838c83f3 0x7840a141fb80a2) (w 0x1bbc262870e8287 0x1fc0cc8143040f 0x64c0c780190366 0x1cf2109c197001a)))) (q (q (q (w 0x6cc03f85410286 0x3f400681930032 0x67210cc1970426 0x1e2c07c85411266) (w 0x1fc10c819f0a42 0x65c00681930366 0x84c07f821301fa 0x2e42af8026801b)) (q (w 0x17a40dc81428327 0x7840c986410c7a 0x9bc108818f00fe 0x50e00680f901fe) (w 0x17bc42c81cd01a5 0x50c069c18f00fe 0x50e012801901fe 0x25406384550935))) (q (q (w 0x2c41b8803a8327 0x1d9c116823301b6 0x245c299852d09da 0x7ea01dc09903c2) (w 0x203c058c19b01ee 0x26400c81e10076 0x3b40128199004e 0x86c111814303ba)) (q (w 0x3413782110442 0x2242006c18f00fe 0x12442ff403b8172 0x63c38a807f01fe) (w 0x3405680fd0c42 0x150c3b881e8801b 0x1fc00c81e1045a 0x2b6006824100ba))))) (q (q (q (q (w 0x2b4006825501a5 0x63c0fd81e8815b 0x78411685430ee2 0x1fc00c80ad0332) (w 0x3412a8241031e 0x1c9407d80ec815b 0x78411685450f16 0x1fc0cc819b0032)) (q (w 0x98c12a8241031e 0x2b2006c0ad001a 0x5ba006c00d01fe 0x3fc0f58191025a) (w 0x63c006877f01fa 0x46c08f8028801b 0x1304351407f8242 0x75c1b340ad8d3e))) (q (q (w 0xef425b40d38a8e 0x1fe1ff83fd00fe 0x8bc00c81f50e99 0x2e404081550416) (w 0x183c3b387c509aa 0x49c09684f909f6 0x1eac44984c1004a 0xc8402881b90082)) (q (w 0x181c3118727004e 0x184430d86090bce 0x3e407f800d0832 0xa443924041800a) (w 0x7841fb83f108f2 0x59c01b82f480a3 0x16a41e383ed03c2 0x140c26985130b32)))) (q (q (q (w 0x1d84107820d03e2 0x6dc0da84d50b3a 0x13ec27e86690002 0x3c426087ab0192) (w 0x5bc04a8133025a 0x106409580e103d6 0x8444584001801a 0x17f43d685cc8103)) (q (w 0xae419140c98e1e 0x9ec1be83e7092e 0x110c25a84b1085a 0x9a40bc804302a6) (w 0xfe407c824104c2 0xfbc1908027032e 0x53400c81e1001a 0xf4c0208001004a))) (q (q (w 0x36e07f805d000a 0x1d8c17383530191 0x9bc1f381b305f6 0x3e425d848f091a) (w 0x1400083ef004e 0x3fc02e800d07a6 0x125c3b6826e8193 0x29c22284af0102)) (q (w 0x3241e483bd07c2 0x9c0cb805d01b6 0x78400683ef0642 0x4012814d0032) (w 0x3fc00283d30082 0x21c19a807c8003 0x10605c809103ca 0x1f612181db045d))))))) (q (q (q (q (q (q (w 0x229446f81b30661 0x1e143b0859f0342 0x206096857b0aee 0xd92000c0fd0001) (w 0x34a040c2a10102 0x83c0a780270542 0x43426a85750b3a 0x147444d40878002)) (q (w 0x130c3634087810e 0x72c42840918d5e 0xbec02e8372814f 0x4086814f004e) (w 0x88410d81008193 0x23c0d9808681a7 0x294000810d03a2 0x53c096802704de))) (q (q (w 0x3424580a701a6 0x11c2043c001021a 0x81408081cf0192 0x424580a7010e) (w 0x11aa043c10d001a 0x23e21f82c905be 0xd5429781d500dd 0x3940908295014a)) (q (w 0x4040d982b702a6 0x11b423582490086 0x53c09681971022 0xfbc0478027092e) (w 0x434048808701a6 0x202021c00d0002 0x2641b4814f00ba 0x10c1fe836101da)))) (q (q (q (w 0x125c00683ef011e 0x21c06980270122 0x1152021c001021a 0x7841ba406f8172) (w 0x40a7812d030a 0x18c0e881508103 0x53c04080e50c76 0x9c05280010202)) (q (w 0x34c02184150032 0x22ba021c001021a 0x72c006826f0316 0x29c24983ef0086) (w 0x118a006c00d0086 0x31c052832f00e6 0x2c2021c89709f2 0x940cc8893102e))) (q (q (w 0x400680a50efe 0x83c299878b004e 0x640f08027014a 0x343bf80250332) (w 0x34103812d0002 0x8417c40018002 0xc0c20d87f3003a 0x14402084d30b8e)) (q (w 0x91c03e84fd0ec2 0x8cc0b081070fbe 0x4ec05d84f90ece 0x13ec26a820f122e) (w 0x3641c282270716 0x186c29c400d83c2 0x91c083813b001a 0x8cc03e8917041e))))) (q (q (q (q (w 0x13ec3b384d50fbe 0x2ec1c2838b09f2 0x360f0822701b2 0x2022010c10d00d5) (w 0x126400680210152 0xc8400c81bd121a 0x3600082a301fa 0x243401080f90ab9)) (q (w 0x6f400680010546 0x1bfa006c0010546 0x6f4486800d00d6 0x3608680010546) (w 0x6f4486806b03b9 0x43400680010546 0x64c0f98198801b 0x6408680010546))) (q (q (w 0x34137822301da 0x18bc49a869e8043 0xc8414184550d3a 0x6407f8223021a) (w 0x3e413781f3089a 0x4151800d0042 0xe0422582ea801b 0xa8c24784b9119e)) (q (w 0x1c92010c10d0002 0x1a4c30b81d308aa 0x21ca020c63506da 0x13e40ba81e10f8a) (w 0x1c9423f80d10032 0x233c00780130dbe 0x2a448c855d1012 0x7e407c802111ce)))) (q (q (q (w 0x34086890d0f26 0x3e00082a301fa 0x1c9405c84550031 0x3b404a81bd0332) (w 0x7e40ee88e70446 0x3c00082a3121a 0x23543374021821a 0x12f400c818d03c2)) (q (w 0x664010819b078a 0x84411180ed023a 0x7e40ee81bd11ce 0x2434006800f007e) (w 0x3608680010546 0x4151826d01e5 0x10c013400f8f26 0x2a436f88090043))) (q (q (w 0x41518019121a 0xcbc0e9844e8087 0xac04580dc80a3 0x60418781230c26) (w 0x135c11987df08ba 0x13f410a84f10ece 0x154c43c831309f2 0x17dc30b86350fa2)) (q (w 0x14434986dd0dca 0x640e281b30832 0x43400082a304de 0x105c15480d5001a) (w 0x9419084970816 0x3f407c83e1004e 0x43400082a3121a 0x12ec1ce84b9085e)))))) (q (q (q (q (q (w 0xfc01080188057 0xac0128199021a 0x43402181ef090a 0x13142fc4021801e) (w 0x209c013402b8fce 0x71426289430e92 0xfe01380010546 0x1bcc45482a1104d)) (q (w 0x9c103802b007e 0x106424287c10972 0x4151826f038a 0x84006810d001e) (w 0xef416682b4801f 0x774054801301f2 0x24340108287001e 0x1e4c00082a3021a))) (q (q (w 0x1b41708048801f 0x5cc21584bd01ce 0x5ac22281ad032a 0xa8c006800f037a) (w 0xb841a5400d8002 0xd2a007c00d096a 0xea2010c00d096a 0x4151800d096a)) (q (w 0x158c178400f801e 0x9c0f082a1045a 0x640cc82c7040e 0x8415f800f077a) (w 0x3412a8241021a 0x12d4124400f82a6 0x202c0134021801a 0x3b408681990336)))) (q (q (q (w 0x54c00780ff01f6 0x95413182410042 0x1e2c449400f801a 0x6ac0a9822d0a8a) (w 0xa8c00c81e10482 0x9c025800d0002 0x83c22382f48043 0xd840768099058e)) (q (w 0xafc13d849706fa 0x924450842d0962 0x8409281a70296 0x97c460810d03c2) (w 0x984007877901e6 0xfbc00082a3001a 0x3e0258019004e 0x1a6c07e83c30595))) (q (q (w 0x3c0cc869f0bde 0x9c006810d04aa 0x1bc392400f8096 0x6640cd80ed0642) (w 0x95413180ff01f6 0x14c1844021801a 0x172427e87610057 0x9c13180fd00c2)) (q (w 0x4d43ca85ef0d3e 0x6bc09281ad02a6 0x8412a8241001e 0x3400082a30032) (w 0x4d43ca8199021a 0x6bc09282550482 0x8400781ad02a6 0xa8c086800d0032))))) (q (q (q (q (w 0x3e006826b0002 0x1ed2010c26b0019 0x11240a9832f017a 0x1fc10180270dbe) (w 0x1bfc131855d021a 0x97c13088c1001e 0x41518019001a 0xfe010801903c2)) (q (w 0xba409285530f2d 0xa8c2f284b711da 0x95413182410002 0x784010800f001a) (w 0x247c02040438032 0x95413182410aa6 0xf9c12c8021001a 0x10c23f8483091a))) (q (q (w 0x641ab8135004e 0x3c006825502f6 0xfc11080fd021a 0x3e00082a30042) (w 0x1e2c010c831004d 0x90401fc7df0a8a 0x66c05c800d0032 0x34007810d04c6)) (q (w 0x1a7c015869a801f 0x4340cc80ff0bde 0x1d840068255001e 0x3fc2f785c909fa) (w 0x4340cc80fd0642 0x9c0068255001e 0x1c41f788f6801b 0xf410184710ea6)))) (q (q (q (w 0x6b40d58023001a 0x3e00082a3038e 0x415182210405 0x45c02682648047) (w 0x8c13782030232 0x1dfc07c80010546 0x1dfa011c00d001e 0xae007800d01f2)) (q (w 0x171c20884011145 0x1f143ef824709a6 0x41409487990ece 0x2e4233809709f2) (w 0x38409581e1102e 0xd6c01481ef038a 0x70400c816f0056 0x41518023037a))) (q (q (w 0x3400783210e4e 0xa602680ac8047 0x343bf80fd0046 0x3e00780010546) (w 0x54c0f0803b102d 0x11a400c8029001e 0x1dfc07e832101f2 0x8e00680010546)) (q (w 0xa6094812f03bd 0x1e440e3818d01ad 0x4151800f0316 0x23bc3ca402b8046) (w 0x8b42a2878b1126 0x71c007815303c2 0xee05280010546 0xec0c281e701c9)))))))) (q (q (q (q (q (q (q (w 0x9bc1208019004e 0x3c006802b01a6 0x1400082a3038e 0x1614080018046) (w 0x13fa006c0011095 0x43a1400f8002 0xae00083d88047 0x129a01dc0010955)) (q (w 0x41ed403d8002 0x10e00084a88083 0x200a024c0010f5d 0x440f404d8002) (w 0x18600084dc80a3 0x1772031c001097d 0x42ed406b8002 0x1be00085de80db))) (q (q (w 0x2082039c0011051 0x439b407d8002 0x206000873a80ff 0x14fa043c0010e69) (w 0x4122408b8002 0x2460008782811f 0xa6204bc001114d 0x428f40a78002)) (q (w 0x2b6000891a8153 0x19a058c001019d 0x428240678002 0x1560008054817b) (w 0xb02064c00104a5 0x42f040cf8002 0x34e00083b881a3 0x11da06ac0010761)))) (q (q (q (w 0x40d240d78002 0x36e00083dc81b3 0xed206ec0010731 0x416840e18002) (w 0x39e000892281cb 0x1d2076c001090d 0x401840758002 0x1de00080768063)) (q (w 0x332080c0010acd 0x135403540018002 0x78402840cd841e 0x1bc1f488ba8233) (w 0x1a74040869a823b 0x1a74498869a8247 0x1a7c1498694824f 0x3660f080d88253))) (q (q (w 0x4ae44c857500d5 0xfa099c59f00dd 0xe7407041438172 0x386037808709ae) (w 0x1a620a5c5c300d5 0x264134811901ae 0x84406bc2230c3a 0x641ff83fb092e)) (q (w 0x84406b80268233 0x641ff83fb092e 0x187404c800481af 0x9c06b836906fe) (w 0x47c08d81210892 0x35e218811c8133 0x1bb403f83690231 0x48408f86550132))))) (q (q (q (q (w 0x1c0c37641198236 0x46417d896d0132 0x4661d380228133 0x4a08dc0990529) (w 0x26445f40138132 0x48604c88fe823f 0x220a6c0990351 0x26407940098132)) (q (w 0x53e04c84a081e7 0x832032c09900c9 0xb1c1fa40298052 0x135406180288133) (w 0x1a54035805100fa 0x1bac35686ef095a 0x88c30c809502fa 0xa60e3821101e6))) (q (q (w 0x97400c81430c6d 0x53c2518695069a 0xa43c882411256 0xa60e3810d0ea6) (w 0x9b4256826d01e5 0x54c06b801880a3 0x1e2c0ad804b035a 0x1bcc46286f70046)) (q (w 0x14437786f10052 0x1bcc04c86f680a3 0x6cc0e280250de2 0xf02014c02900a2) (w 0xf32028c5f900a6 0x1e2c05c863701ee 0x9c052802300fa 0xce2014c0290d2a)))) (q (q (q (w 0x4641a0807b0be6 0xb402d82a1000a 0x1f6203dc04900fa 0x197204cc27504ee) (w 0x19d413982710202 0x2660a580988287 0xbec205831f0be1 0xbe4178840300a6)) (q (w 0x13bc2bb87610b3e 0x9dc1398271014a 0x10220a5c6b50d4a 0x52c33a812d0266) (w 0x4ce35a827704e2 0x26634680990031 0x12c22b873f015d 0x102417c82f1024a))) (q (q (w 0x16743b085ad0806 0x9cc138806b00de 0x1af435a814304ee 0xbe204cc0990266) (w 0x31407740af8202 0x534237410180ae 0x1cfc0a381368267 0x52e32481ec8287)) (q (w 0x51c3fe85ed0011 0x45c1bb400982e2 0x4460888362822f 0x26400780330c55) (w 0x42c48a8660828f 0x1274368414d820a 0x4043158078829f 0x1fc026878b0602)))))) (q (q (q (q (q (w 0x1da0a8c0990046 0x2641ea8079055a 0x1ce0a9807282b7 0x58606882ef00fd) (w 0x83c398812f099d 0x59e04c80a5106e 0x5ae1518153030d 0x18020b7c3e90e29)) (q (w 0x2640af417381f6 0x5e604c84ce82bf 0x17aa0bdc09909a1 0x2642a7417d8132) (w 0x61e04c878e830b 0x217a0c5c0990991 0x26424a418d8132 0x64604c888e831f))) (q (q (w 0x20b206fc09901bd 0x26444041938132 0x66604c829a832b 0x18aa047c099011d) (w 0x2641f9419b8132 0x67e04c83ac833b 0x197a001c0990005 0x26411e41a18132)) (q (w 0x36e04c80da834b 0xc2072c09901c9 0x26403c40318132 0x604c800080f3) (w 0xa8a03dc09900f5 0x60c0c84099812e 0xb0c33f841d0307 0x69e42e81a48323)))) (q (q (q (w 0x6820d4c1610091 0x27e16282a1013e 0x1542018c0310239 0xdc433d416b82d6) (w 0x2943af41a18542 0xac419381188367 0x324150800505b2 0x8042c4875f00aa)) (q (w 0x54c07480c70d1e 0x5ac08785490206 0x1602b805b0aa2 0x196400281b300f9) (w 0x1fac0598830800b 0x8c3c5810f000a 0x2cc07740058ebe 0x8c3c587eb00ab))) (q (q (w 0x2ba064c10f000a 0xb0c3af80af8542 0x8042c480050aa2 0x32432c816b021e) (w 0x31c0d980ea8207 0x8c3c581030c9a 0x1600280c90cb2 0x6ac10881250411)) (q (w 0x8cc120815304de 0x78429985450fbe 0xbd416980868193 0x3ae011856905fa) (w 0x7c156818b00f1 0x3041c382f105ea 0x227c06640798202 0x40e07a863e819b))))) (q (q (q (q (w 0x40a087c0d50da5 0x46634e810f0172 0x254a021c1f70085 0x1354279416b861a) (w 0x11c09780e30cce 0x85c269870d0bfe 0x93c37f813901f6 0x143411d808d0482)) (q (w 0x1bf433281d503b2 0x18fc29e84e90156 0x74107404781ea 0x29427b852b1126) (w 0x85c1268042825f 0x29441b820f0276 0x13e02789528087 0x5ac26a81850085))) (q (q (w 0x162c449804109f6 0x11c09785d1009e 0x3d431f80b501be 0x1bf4332836b06de) (w 0x9438c86d30156 0x14f408780b30232 0xccc00f817a808f 0x224c4558365005a)) (q (w 0x164c2c585010ae2 0x11a015c0a50056 0x1b4c332802b0446 0xb7401d402b821e) (w 0x8ec046824101c6 0x14dc02181d503b2 0x13c0c5817909ce 0x13d429a85d31126)))) (q (q (q (w 0x1042c9858d0a02 0x1341b581a502d6 0x3d431f80b7016a 0x2ac37e86650056) (w 0x46401287190da6 0x40a015c10f0166 0x9438c802b0766 0x33a015c0190232)) (q (w 0x16c0c7403b8166 0x12c3e3820e8087 0x11e03180490a6a 0x13e01583d311c5) (w 0x1b4c38681610341 0x13c0158621012a 0x7400f80808057 0xcc01a80bc809f))) (q (q (w 0x2741ae818c8067 0x2360b482a28103 0xa8a04ec3c50c6d 0xb5c08840098012) (w 0x15e4155801f005a 0x34403e8049009a 0x1b7407686db0046 0x45a00fc12b0cae)) (q (w 0x5e428740ab837a 0x1cb436d40b58262 0x33e0528224816f 0xc141b5836f0845) (w 0x4a439182a1103a 0x34634f869b0d2e 0x5413d80050859 0x3b60df84ac81c7))))))) (q (q (q (q (q (q (w 0x2072081c2930e1d 0x68a040c081034e 0x4ca087c107020a 0x7dc01e41118392) (w 0xbf41d78040807b 0x5940bc85148083 0xc0414e82f2822f 0x165c0bc819300b6)) (q (w 0xc9415f847d07d6 0x10641ce8395072e 0x63c02081a48233 0x18403e805b0b16) (w 0x36a095c0490352 0x28407840db834a 0xee01d807c81e3 0x10e024804300f9))) (q (q (w 0x10c050809b02f5 0x56421b841e8087 0xc1403c881c825f 0x4c6052807a80f3) (w 0x4ce0ba89670c6d 0xa8a04ec3bd0139 0x3ac1db41118222 0x16c07841398b0e)) (q (w 0x1d4080818a81e3 0xb0c3c5815b054a 0x8c03f8077010e 0x192c34d83e50d3a) (w 0x1fbc1cb40778d2e 0x28c0c780da82b7 0x1c0438e812b0082 0x62403240a38cd2)))) (q (q (q (w 0x1964b487cf1292 0xa8403d80810525 0x1a5c34d869f07ca 0x8c2b480610b16) (w 0x206035859d029a 0x19c206dc3470271 0x41c08586651242 0x2b607f80ac8217)) (q (w 0x2d609d81050169 0x1822095c0290545 0x83a09cc62901ea 0x78448b80bf016a) (w 0x53623f80d2816b 0x1c4a015c02b0de1 0x41409686f90002 0x5740f080d90796))) (q (q (w 0x18c3c2806b09aa 0x5961e2885682c3 0x40c40e805d01b5 0x227c2b0812d0086) (w 0xf2c05c80c3020a 0x162c0ae81e101b2 0x1e1403584d500c2 0xac0b0849900c6)) (q (w 0x1ee41e54043870a 0x10c0f080d9106a 0x18c26a878509b6 0x10e015815d00d6) (w 0xf140b28421072d 0xa8c021801881b7 0x11e41a283368087 0x1b441f4810388fa))))) (q (q (q (q (w 0x294050818f0ade 0x2fc063806b0b86 0x4720b0c10b03c2 0x11e4398843502b2) (w 0x740bc80b507d2 0x5840248917041e 0x170c26a81970216 0x78405f80c300d6)) (q (w 0x11e40b38092816b 0x19a438e83e9025e 0x13540f080b50e1e 0x1b42d5806b0b86) (w 0xac00c80bf0186 0x65440e40b58086 0x2d4010410b82f6 0x6205ac0230f16))) (q (q (w 0xc9425d847f01a6 0x259c13183c50456 0x16ac3d6812f81b6 0xe520acc0b300da) (w 0xfa423e832507ae 0x170c030858b03c2 0x31c03d416180d6 0x41c06d862882cb)) (q (w 0x9c052816482cf 0x2cc05c816702c2 0x22b20b0c06d0b56 0x16ac0ac8161025e) (w 0x62097c0b300da 0x10342c2886707d2 0xe741a384bd085e 0x3dc2fb81450902)))) (q (q (q (w 0x1cbc02281d304c6 0x162c05c80c7025e 0x1b42d580610b72 0x1e2c05a80210932) (w 0x10c014802b0046 0x78408c881c8043 0x1be405f80c30166 0x1842c5870f0cc2)) (q (w 0x1ac2e180230ad2 0xc940a640438e26 0xf144b380b58976 0x640f0804304c6) (w 0x1bbc39787ad0166 0x1c8c01340438042 0xafc01185690086 0x841f780b302b6))) (q (q (w 0x46405180268233 0x42a051c0610b16 0x224c067836f003a 0x1b740138925003e) (w 0x28c022894b0cae 0x162c05f80c3018e 0x1354011878b00c2 0x85a00fc01900d6)) (q (w 0x67408f853703de 0x7409d8371035e 0xec0258125020a 0x29444980cf106e) (w 0x8c3c581e1004e 0xdb200ec06b09aa 0x7fc48b86df043e 0x514070839d0422)))))) (q (q (q (q (q (w 0x98c07b85f7062a 0x2ac00e804503a6 0x1354030858b018e 0x64010801f00d6) (w 0xafc07b8050803b 0x18dc37980b302b6 0x98c05a401f8172 0x78400f809d0266)) (q (w 0x2e431b80b307de 0x9a00fc0230ad2 0x196c05b801f0262 0x10c0638021003a) (w 0xbc0c08116803b 0xfc033809b020e 0x1f43c580ef0036 0x840cb84190046))) (q (q (w 0x25a00ec019003a 0x74151801f826a 0x1eb407a861e803b 0x63c2b7810307d2) (w 0x29405080950272 0x2fc06380b903c2 0x11c49f820e8043 0x1ac26a85c30042)) (q (w 0x7401581e1038e 0x12c03981ac8043 0x84064878b01de 0x6400e81c703c2) (w 0xee3db811c8043 0x1eb400080db0e25 0x4143dc812d0df2 0x78405980c70796)))) (q (q (q (w 0x1ac26a815d01b2 0x1b42d580630f0a 0x8415180190003 0x23bc10740218056) (w 0xfe03584d50092 0x740e381e1026a 0x132022c0190087 0x34c19b83410686)) (q (w 0x55409f811503ee 0x4b40548091110e 0x15bc08183f107d6 0x43c0c781790b32) (w 0x31c0f080a101d2 0x170c26a80bf0186 0x294031878500d6 0x3c15184190132))) (q (q (w 0x6401080450546 0xa400082a28043 0x25401f40018056 0xa60e380f50c32) (w 0x10a4266842f0079 0x8a40aa8887027e 0x174426a809102a6 0x1ac02e819b011e)) (q (w 0x33444f86f700c2 0x18dc01482a300ca 0x196c37580b90186 0x40f083ef0dde) (w 0x218a014c01d0042 0x1bdc04580dd0496 0x4014804300ca 0x8400e83ef03c2))))) (q (q (q (q (w 0xab40cf40018032 0x4a440e800305ee 0x1a5434b807707ca 0x8c2b480610b16) (w 0x2840bd80e90d3e 0x1a7423d80330136 0x78c0c1401d8c96 0xafc23e80bd083a)) (q (w 0xe741ca8397064a 0x1a5403b881d0d26 0x1ac2e180610b16 0x11ec34f806d0b56) (w 0x1a6c34e8049009e 0x11ec019801d0002 0x2cc0cb80010d3a 0x1e40408026803b))) (q (q (w 0x162c32586970526 0x8c2b4878b00c2 0x434a801d0d3e 0x3407d85ee803b) (w 0x1f404a860f001b 0xc200ec001003a 0x7640af402181ae 0x124107805903c6)) (q (w 0x24a014c06b09aa 0x840148031814a 0x1a5c0938123081e 0x1ac2ce869d0c96) (w 0xa8c00c869b025a 0x76000869f003a 0x54407283d50881 0x1a54325869700ba)))) (q (q (q (w 0x1a6c01185690d3a 0x39a010c0010032 0x5ec29281bb033e 0x55c0a381410006) (w 0x3c05480910066 0x48c157802100ba 0x192c34b812d024e 0x167434e86950d36)) (q (w 0x11ec00e845300d6 0x404d80a10032 0x43411886a28007 0x5ea007c97105f6) (w 0x47420e819f006e 0x11b417d842f010e 0x23ac157840b08e2 0x18bc00781250246))) (q (q (w 0xc15181c701ea 0x28404a809b0c1e 0x1a5434d864b0d2e 0x16ac035859d0d3a) (w 0x6423d801d00da 0xec47540038002 0x6bc0d6812502a6 0x12c02e82a3038e)) (q (w 0x1a6c00c80030092 0x4035859d0d3a 0x5ec0cc4003803a 0x3ac03c8347006a) (w 0x3a4094881d1166 0x1a5434d864b0d2e 0x162c34f80030832 0x8c2b4878b00c2))))))))) (q (q (q (q (q (q (w 0x34000809b0142 0x3600080950c1e 0x15c07780351165 0x1e40688026801f) (w 0x1a5c006807d0252 0xc20c86950c96 0x1e2c030858b0d3e 0xe00080230ad2)) (q (w 0x75c01386911155 0x169c3078215078e 0x3c42f7817901f6 0x78c092820d0b92) (w 0x192c0e3803f035e 0x114c00c86950d36 0x8c2bc878b0006 0x12c035859d09aa))) (q (q (w 0x4d403e8049005a 0x4d4024829f0002 0x17ba001c1cd0003 0x1e2c00185c901fe) (w 0x17a2001c0010046 0xfc0e280f90b92 0x2e4011878b03c2 0x404b82a300fa)) (q (w 0x76314807a801b 0x257a010c0fd0001 0x9c01080f9003a 0x8c03e878b0172) (w 0x360068001070a 0xc400680ad0001 0x4407140018006 0x1fa001c27f0016)))) (q (q (q (w 0x2f2006c14f0e72 0x170c23e83251222 0x714151401d80d6 0xa60b882a28043) (w 0xa8a016c1c30545 0x1a0415140318b2a 0xd609082a28067 0xa8a01bc9130545)) (q (w 0x3cc15140398072 0xf648182a28077 0xa8a01fc1fd0545 0x1a4151404382da) (w 0x11e07682a2808b 0x1c3a026c1430545 0x89c000404f82de 0x12c057802680a3))) (q (q (w 0xfbc21682bf009a 0x5da026c0010052 0x1c43583910296 0xa42168043009a) (w 0x382026c00107de 0x1bbc12a830506a2 0xfbc021804d0e1e 0x2026c0010052)) (q (w 0x18340004025804a 0x341f4801c80af 0x3d441d80f703aa 0x4ac01580010196) (w 0x3ec313400d82a6 0x3bc442801d92c6 0x2f415f83970166 0x1c4c40e83e9073a))))) (q (q (q (q (w 0x18c28080610b16 0x18f202ec15300b3 0x174032c0d70226 0x1d5c311405d82a6) (w 0x8c416382ed01f6 0x1c740278641017a 0x54c012800d00ba 0x4ac01580630a02)) (q (w 0x19402c400d809a 0xc404482ce809f 0x16600085ed047e 0x42a00ec0950039) (w 0x44c00d86390136 0xc44118863c8037 0xbc218801b081a 0x16e42c5804f020e))) (q (q (w 0x5cc311401b80c2 0x7400d80951086 0x16405980ef00fa 0x4ac0068057004a) (w 0x13403185010056 0x6e0148000801b 0x58a00ec23b0001 0x234000402980a2)) (q (w 0xbe01880008057 0x2018c0330001 0x95c0004033806a 0xde01b8000806b) (w 0x201ec03d0001 0x21ac000403f807e 0x10e0218000809b 0x2023c0470001)))) (q (q (q (w 0x1440c840098012 0x63ae8000809f 0x62028c051013d 0x354013400d801a) (w 0x17c038885a80af 0xda004c009009a 0x6c00440378292 0x6c1248045006e)) (q (w 0xb8c43d4037801a 0x105440a846d0106 0x7401a8013005a 0x444174811a8027) (w 0x1d4c01f80390826 0x21419d8013000e 0x11c017834f059e 0x3601b800d0292))) (q (q (w 0x3600680b300ad 0xc2009c7cd0061 0x4e1f78013005e 0x3c0788075009d) (w 0x1c4c38c839307d2 0xfbc021871d0dd2 0x8c2b480630a02 0xa200ec06f0b5a)) (q (w 0x10340bf81870a16 0x35c218843d0756 0x1b8c020881d001e 0x140436e86e50dc2) (w 0x1842dc858b00c6 0xe22007c0230ad2 0x9c197889305da 0x7400782390746)))))) (q (q (q (q (w 0x18c01185010b02 0x9400c83ef0086 0x34009400f801a 0x1e9c0ea80008027) (w 0x9c41883190166 0x62000c6db0032 0x3c403a804f057a 0x14042d683df0202)) (q (w 0x4c378806300de 0x3e006800f0db6 0x7601283ef0085 0x1d4c01d803312b9) (w 0x37c2d440298292 0xfa40538051027a 0x249444980f10542 0x15e432b86e10dc6))) (q (q (w 0x170c195806f0b3e 0x1404013883100d6 0x5f2016c02300c6 0x4240d2817b00b6) (w 0x30406280b11156 0x1842c5802d065e 0x1ac2e1832b0af2 0x18c28080271062)) (q (w 0x4378402d8046 0x1404229802d0dde 0x6403585c300c6 0x3c00680470052) (w 0xc8402440018026 0x1b8a006c0fd0096 0x1b9437086e901ae 0x256c09b81b0801f)))) (q (q (q (w 0x132006c00d0776 0x17f2003c00d000e 0x258c30085ff01ae 0x4494807c801b) (w 0x11400440138166 0xfbc00d801d007a 0x1242e4800c8013 0x9401480ff1252)) (q (w 0x54c01580230f16 0x2402c80090002 0x18f406b863e801b 0x1f447480bb0c8a) (w 0x3e4014800f1252 0x40a9802b004a 0x4004800d000e 0x600f80130032))) (q (q (w 0x9f400040078016 0x2e00880008013 0x2006c0150001 0x34002400f84f6) (w 0x5a002c00b000e 0x12c02983bb0042 0xe00180008017 0x14003800b0001)) (q (w 0x3c02a839a800b 0x2bc35b40078012 0x1e2c00386ab0586 0x7c00280270046) (w 0x80030d76 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have good : Claims4 f s2576592 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z1329 82),Z2610,Z3914⟩,⟨(R u65 Z449 65),(R u34 (R Z1729 u2 2) 34),(R Z2991 u60 60),Z4027⟩,⟨(R u80 (R Z825 u79 79) 80),(R u39 Z2016 39),Z3467,Z4145⟩,⟨(R u18 Z1081 18),(R u124 Z2269 124),Z3739,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z104 1),(R u124 (R u96 Z1438 96) 124),(R (R Z2724 u55 55) u61 61),Z3935⟩,⟨(R u27 (R u15 Z529 15) 27),(R u39 Z1763 39),Z3191,(R Z4062 u121 121)⟩,⟨(R u82 Z914 82),(R Z2059 u103 103),Z3542,(R u82 Z914 82)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2331,Z3791,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),Z1500,Z2783,Z3957⟩,⟨(R u15 Z631 15),(R u39 Z1854 39),(R u63 Z3266 63),(R Z4097 u121 121)⟩,⟨(R u18 Z983 18),(R u34 Z2119 34),Z3593,(R u18 Z983 18)⟩,⟨(R u96 Z1213 96),Z2361,Z3835,(R u96 Z1213 96)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u96 Z1541 96),(R Z2884 u55 55),(R Z4005 u115 115)⟩,⟨(R Z695 u16 16),(R u98 Z1936 98),Z3395,(R Z4127 u115 115)⟩,⟨Z1043,(R (R Z2191 u47 47) u59 59),Z3680,Z1043⟩,⟨(R u27 Z1248 27),(R u80 Z2474 80),Z3885,(R u27 Z1248 27)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z3920⟩,⟨Z471,(R u98 Z1735 98),(R Z3016 u121 121),(R Z4031 u121 121)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z2021 39),Z3493,Z4151⟩,⟨(R u82 Z1103 82),(R (R Z2297 u47 47) u61 61),Z3756,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z193 u66 66),Z1455,(R (R Z2748 u119 119) u125 125),Z3941⟩,⟨(R (R (R Z563 u79 79) u91 91) u107 107),Z1799,(R Z3200 u61 61),Z4083⟩,⟨(R u27 Z926 27),Z2067,Z3560,(R u27 Z926 27)⟩,⟨(R Z1176 u95 95),Z2339,Z3800,(R Z1176 u95 95)⟩⟩,⟨⟨(R Z295 u66 66),Z1509,Z2794,Z3982⟩,⟨Z643,Z1886,Z3317,(R Z4114 u107 107)⟩,⟨(R u82 Z998 82),(R u34 Z2131 34),Z3613,(R u82 Z998 82)⟩,⟨Z1218,Z2369,Z3854,Z1218⟩⟩,⟨⟨(R Z377 u16 16),(R u96 (R u80 Z1644 80) 96),Z2904,Z4009⟩,⟨(R u15 Z735 15),(R u98 Z1948 98),Z3420,Z4132⟩,⟨Z1051,Z2223,Z3686,Z1051⟩,⟨Z1267,Z2499,Z3896,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1394,(R Z2673 u60 60),Z3926⟩,⟨(R u15 Z513 15),(R u98 Z1740 98),(R u124 (R u123 Z3105 123) 124),(R Z4054 u107 107)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2028,Z3517,(R (R Z4155 u115 115) u121 121)⟩,⟨(R u82 Z1115 82),Z2311,Z3763,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1471 u31 31) u61 61),Z2755,Z3948⟩,⟨(R Z588 u16 16),(R u34 Z1810 34),Z3221,Z4089⟩,⟨Z940,Z2077,Z3577,Z940⟩,⟨(R (R Z1181 u95 95) u119 119),Z2344,Z3810,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z308 15),(R u96 Z1528 96),Z2805,Z3992⟩,⟨(R Z665 u79 79),(R u34 Z1906 34),Z3327,(R (R Z4118 u107 107) u115 115)⟩,⟨(R u82 Z1009 82),(R u98 Z2151 98),Z3635,(R u82 Z1009 82)⟩,⟨(R u96 Z1228 96),Z2377,Z3873,(R u96 Z1228 96)⟩⟩,⟨⟨(R u80 Z388 80),(R u34 (R u1 Z1663 1) 34),(R (R Z2910 u119 119) u128 128),Z4015⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3452,Z4136⟩,⟨Z1064,Z2230,Z3716,Z1064⟩,⟨(R u18 Z1290 18),(R u34 (R u18 Z2551 18) 34),Z3904,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1432 96),Z2700,Z3931⟩,⟨(R u27 Z522 27),(R u39 Z1751 39),Z3177,Z4058⟩,⟨(R u82 Z907 82),Z2053,Z3536,Z4161⟩,⟨Z1135,(R Z2327 u125 125),Z3774,Z1135⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1495 u95 95) u125 125),Z2768,Z3953⟩,⟨(R u15 Z621 15),(R u98 Z1837 98),(R (R Z3225 u125 125) u128 128),Z4093⟩,⟨Z970,Z2089,Z3582,Z970⟩,⟨Z1192,Z2356,Z3826,Z1192⟩⟩,⟨⟨(R u15 Z317 15),Z1535,Z2872,Z3998⟩,⟨Z671,(R u34 Z1917 34),Z3337,(R Z4123 u107 107)⟩,⟨Z1032,(R u98 Z2161 98),Z3661,Z1032⟩,⟨(R u27 Z1239 27),(R (R Z2458 u16 16) u47 47),Z3881,(R u27 Z1239 27)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 (R u65 Z1689 65) 98),(R (R Z2934 u59 59) u61 61),(R Z4023 u107 107)⟩,⟨(R u96 (R u80 Z819 80) 96),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3462,(R Z4141 u115 115)⟩,⟨Z1072,(R u124 Z2261 124),Z3722,Z1072⟩,⟨(R u82 Z1316 82),(R u98 (R u82 Z2577 82) 98),Z3909,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1331 82),(R (R Z2615 u55 55) u59 59),(R Z3915 u121 121)⟩,⟨(R u65 Z450 65),(R u98 Z1730 98),(R u124 Z3003 124),(R Z4028 u115 115)⟩,⟨Z830,(R u39 Z2018 39),Z3488,Z4146⟩,⟨(R u18 Z1083 18),(R Z2271 u107 107),Z3741,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z126 65),(R u124 (R u96 Z1439 96) 124),(R (R Z2726 u55 55) u61 61),Z3936⟩,⟨(R u15 Z530 15),(R u39 Z1764 39),Z3192,Z4064⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2060 u103 103),Z3543,(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2332,Z3792,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),Z1506,Z2787,(R Z3958 u121 121)⟩,⟨(R u15 Z632 15),(R u39 Z1866 39),(R u63 Z3267 63),(R Z4098 u121 121)⟩,⟨(R u18 Z985 18),(R u34 Z2122 34),Z3594,(R u18 Z985 18)⟩,⟨Z1215,Z2363,Z3837,Z1215⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u96 Z1542 96),Z2897,(R Z4006 u115 115)⟩,⟨(R Z697 u16 16),(R u98 Z1937 98),Z3397,Z4128⟩,⟨Z1044,(R (R Z2193 u47 47) u59 59),Z3682,Z1044⟩,⟨(R u27 Z1251 27),(R u80 Z2476 80),Z3886,(R u27 Z1251 27)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R u27 Z1364 27) u31 31) u59 59),Z2647,Z3921⟩,⟨Z472,(R u98 Z1736 98),(R u124 (R u123 Z3099 123) 124),Z4033⟩,⟨(R u18 (R u1 Z840 1) 18),Z2025,Z3495,Z4152⟩,⟨(R u82 Z1107 82),(R (R Z2299 u47 47) u61 61),Z3758,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z200 1),Z1464,(R (R Z2750 u119 119) u125 125),Z3942⟩,⟨Z565,(R u34 Z1800 34),(R Z3201 u61 61),Z4084⟩,⟨(R u27 Z934 27),Z2070,Z3572,(R u27 Z934 27)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2341,Z3803,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z300,Z1510,Z2799,Z3985⟩,⟨Z654,Z1898,Z3318,(R Z4115 u107 107)⟩,⟨(R u82 Z1000 82),(R u34 Z2134 34),Z3620,(R u82 Z1000 82)⟩,⟨(R u96 Z1223 96),Z2371,Z3861,(R u96 Z1223 96)⟩⟩,⟨⟨(R Z378 u16 16),(R u96 (R u80 Z1646 80) 96),(R (R Z2906 u119 119) u128 128),Z4010⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u39 Z1959 39),Z3434,Z4133⟩,⟨Z1053,Z2224,Z3697,Z1053⟩,⟨(R (R Z1283 u91 91) u121 121),Z2511,Z3899,(R (R Z1283 u91 91) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u27 Z1397 27),(R u124 Z2690 124),Z3927⟩,⟨(R u27 Z515 27),(R u98 Z1742 98),(R u124 (R u123 Z3106 123) 124),Z4055⟩,⟨(R u82 (R u65 Z866 65) 82),Z2030,Z3521,(R Z4157 u115 115)⟩,⟨(R u82 Z1120 82),(R (R Z2323 u111 111) u125 125),Z3764,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1473 u31 31) u61 61),Z2756,(R Z3950 u107 107)⟩,⟨Z618,(R u34 Z1813 34),Z3222,Z4090⟩,⟨Z949,Z2080,Z3578,Z949⟩,⟨Z1182,Z2345,Z3813,Z1182⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u96 Z1529 96),Z2859,(R Z3995 u107 107)⟩,⟨(R Z666 u79 79),(R u34 Z1910 34),Z3328,(R Z4119 u107 107)⟩,⟨Z1023,(R u98 Z2154 98),Z3637,Z1023⟩,⟨Z1231,Z2435,Z3874,Z1231⟩⟩,⟨⟨(R u80 Z396 80),(R u34 (R u1 Z1666 1) 34),Z2921,Z4016⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R u39 Z1980 39) u47 47),Z3454,Z4137⟩,⟨Z1065,Z2232,Z3718,Z1065⟩,⟨(R u18 Z1297 18),(R u34 (R u18 Z2557 18) 34),Z3905,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u124 (R u96 Z1433 96) 124),Z2719,Z3932⟩,⟨(R u27 (R u15 Z524 15) 27),(R u39 Z1752 39),Z3188,(R Z4059 u115 115)⟩,⟨(R u82 Z909 82),Z2054,Z3538,(R Z4162 u121 121)⟩,⟨Z1141,(R (R Z2328 u111 111) u125 125),Z3786,Z1141⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1496 u95 95) u125 125),Z2779,Z3954⟩,⟨(R u15 Z622 15),(R u98 Z1839 98),(R (R Z3226 u125 125) u128 128),Z4094⟩,⟨(R u18 Z972 18),Z2097,Z3585,(R u18 Z972 18)⟩,⟨(R Z1208 u32 32),Z2357,Z3829,(R Z1208 u32 32)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1536,(R Z2880 u55 55),Z3999⟩,⟨Z677,(R u34 Z1922 34),Z3339,Z4124⟩,⟨Z1037,Z2166,Z3665,Z1037⟩,⟨Z1242,(R (R Z2459 u16 16) u47 47),Z3882,Z1242⟩⟩,⟨⟨(R u1 Z424 1),(R u98 (R u65 Z1692 65) 98),(R (R Z2935 u59 59) u61 61),Z4024⟩,⟨(R u96 (R u80 Z820 80) 96),Z2011,Z3463,(R Z4142 u115 115)⟩,⟨Z1074,(R u124 Z2265 124),Z3724,Z1074⟩,⟨(R u82 Z1319 82),(R u98 (R u82 Z2583 82) 98),Z3911,(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1332 82),(R (R Z2616 u55 55) u59 59),Z3917⟩,⟨(R u65 Z452 65),(R u98 Z1731 98),(R u124 Z3004 124),Z4029⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z2019 39),Z3489,(R Z4147 u121 121)⟩,⟨(R u18 Z1087 18),Z2276,Z3745,(R u18 Z1087 18)⟩⟩,⟨⟨Z139,(R u124 Z1440 124),Z2736,(R Z3937 u121 121)⟩,⟨(R u27 (R u15 Z531 15) 27),(R u39 Z1765 39),Z3197,(R Z4081 u107 107)⟩,⟨Z917,Z2064,Z3545,Z917⟩,⟨Z1158,Z2333,Z3794,Z1158⟩⟩,⟨⟨Z249,Z1507,Z2788,Z3960⟩,⟨(R u15 Z633 15),(R u39 Z1867 39),(R u63 Z3272 63),Z4101⟩,⟨(R u18 Z986 18),(R u34 Z2125 34),Z3595,(R u18 Z986 18)⟩,⟨(R u96 Z1216 96),Z2365,Z3848,(R u96 Z1216 96)⟩⟩,⟨⟨Z353,Z1551,Z2898,Z4007⟩,⟨(R u80 Z701 80),(R u98 Z1942 98),Z3405,Z4129⟩,⟨Z1046,(R (R Z2195 u47 47) u59 59),Z3683,Z1046⟩,⟨Z1254,(R u80 Z2479 80),Z3891,Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R u27 Z1366 27) u31 31) u59 59),Z2653,Z3922⟩,⟨(R Z483 u2 2),(R u98 Z1737 98),(R u124 (R u123 Z3100 123) 124),Z4051⟩,⟨(R u82 (R u65 Z859 65) 82),Z2026,Z3496,(R Z4153 u115 115)⟩,⟨(R u82 Z1109 82),(R (R Z2300 u47 47) u61 61),Z3759,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1469 u31 31) u61 61),(R (R Z2752 u119 119) u125 125),Z3943⟩,⟨Z581,(R u34 Z1801 34),(R Z3202 u61 61),Z4085⟩,⟨(R u27 Z935 27),Z2074,Z3574,(R u27 Z935 27)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2342,Z3806,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z302 15),Z1520,Z2802,Z3986⟩,⟨Z663,(R Z1900 u103 103),Z3321,(R Z4116 u107 107)⟩,⟨(R u82 Z1007 82),(R u98 Z2145 98),Z3632,(R u82 Z1007 82)⟩,⟨(R u96 Z1225 96),Z2374,Z3866,(R u96 Z1225 96)⟩⟩,⟨⟨(R u80 Z381 80),(R u96 (R u80 Z1649 80) 96),(R (R Z2907 u119 119) u128 128),(R Z4011 u121 121)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u39 Z1962 39),Z3437,Z4134⟩,⟨Z1058,Z2227,Z3703,Z1058⟩,⟨(R (R Z1285 u91 91) u121 121),Z2513,Z3900,(R (R Z1285 u91 91) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u27 Z1402 27),(R u124 Z2691 124),(R Z3929 u107 107)⟩,⟨(R u27 (R u15 Z518 15) 27),(R u98 (R Z1745 u66 66) 98),(R u124 Z3111 124),Z4056⟩,⟨(R u18 (R Z900 u2 2) 18),Z2031,Z3524,Z4158⟩,⟨Z1126,(R (R Z2325 u111 111) u125 125),Z3765,Z1126⟩⟩,⟨⟨(R u1 Z212 1),Z1481,Z2757,Z3951⟩,⟨(R u15 Z619 15),(R u34 Z1815 34),Z3223,(R Z4091 u115 115)⟩,⟨(R (R Z965 u91 91) u115 115),Z2083,Z3579,(R (R Z965 u91 91) u115 115)⟩,⟨Z1185,Z2348,Z3817,Z1185⟩⟩,⟨⟨(R u39 Z310 39),(R u96 Z1530 96),Z2870,(R Z3996 u107 107)⟩,⟨(R Z667 u79 79),(R u34 Z1911 34),Z3333,(R Z4120 u107 107)⟩,⟨Z1025,(R u98 Z2158 98),Z3639,Z1025⟩,⟨Z1235,Z2446,Z3875,Z1235⟩⟩,⟨⟨Z406,(R u34 (R u1 Z1668 1) 34),Z2932,Z4020⟩,⟨(R u96 (R u80 Z815 80) 96),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3458,(R Z4138 u121 121)⟩,⟨Z1069,Z2236,Z3719,Z1069⟩,⟨(R u18 Z1299 18),(R u34 (R u18 Z2560 18) 34),(R Z3907 u107 107),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u124 Z1436 124),(R (R Z2721 u55 55) u61 61),Z3933⟩,⟨(R u15 Z525 15),(R u39 Z1753 39),Z3189,Z4060⟩,⟨(R u82 Z910 82),Z2056,Z3539,Z4164⟩,⟨(R (R Z1151 u31 31) u55 55),Z2329,Z3787,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1497 u95 95) u125 125),Z2781,(R Z3955 u115 115)⟩,⟨Z628,Z1850,(R (R Z3227 u125 125) u128 128),Z4095⟩,⟨(R u18 Z974 18),(R (R Z2114 u107 107) u121 121),Z3587,(R u18 Z974 18)⟩,⟨(R u96 Z1210 96),Z2358,Z3830,(R u96 Z1210 96)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u96 Z1538 96),(R Z2882 u55 55),Z4000⟩,⟨(R Z693 u16 16),(R u34 Z1924 34),Z3341,Z4125⟩,⟨Z1038,Z2179,Z3668,Z1038⟩,⟨Z1245,(R (R Z2460 u16 16) u47 47),Z3883,Z1245⟩⟩,⟨⟨Z429,(R u98 (R u65 Z1694 65) 98),(R (R Z2938 u59 59) u61 61),Z4025⟩,⟨(R u96 (R u80 Z822 80) 96),(R u39 Z2013 39),Z3464,Z4143⟩,⟨Z1076,(R u124 Z2266 124),Z3729,Z1076⟩,⟨(R u82 Z1323 82),(R u98 (R u82 Z2586 82) 98),(R Z3912 u115 115),(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1337,(R (R Z2619 u55 55) u59 59),Z3918⟩,⟨Z460,(R u98 Z1732 98),(R u124 Z3007 124),Z4030⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z2020 39),Z3491,(R Z4148 u121 121)⟩,⟨(R u18 Z1089 18),Z2285,Z3749,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z165 u2 2),Z1447,(R (R Z2747 u119 119) u125 125),Z3939⟩,⟨(R (R (R Z561 u79 79) u91 91) u107 107),(R (R (R Z1793 u103 103) u107 107) u115 115),(R Z3199 u61 61),(R Z4082 u107 107)⟩,⟨(R u27 Z922 27),Z2065,Z3547,(R u27 Z922 27)⟩,⟨Z1167,Z2338,Z3799,Z1167⟩⟩,⟨⟨Z261,Z1508,Z2793,Z3981⟩,⟨(R u15 Z634 15),Z1877,(R (R Z3290 u32 32) u60 60),Z4102⟩,⟨(R u82 Z997 82),(R u34 Z2128 34),Z3596,(R u82 Z997 82)⟩,⟨(R u96 Z1217 96),Z2367,Z3849,(R u96 Z1217 96)⟩⟩,⟨⟨Z366,(R u96 Z1643 96),Z2901,Z4008⟩,⟨(R u80 Z712 80),(R u98 Z1943 98),Z3412,(R Z4130 u121 121)⟩,⟨Z1048,(R (R Z2196 u47 47) u59 59),Z3684,Z1048⟩,⟨Z1260,(R (R Z2482 u111 111) u128 128),Z3895,Z1260⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R u27 Z1367 27) u31 31) u59 59),Z2654,Z3924⟩,⟨(R Z507 u66 66),(R u98 Z1739 98),(R u124 (R u123 Z3101 123) 124),Z4052⟩,⟨(R u82 (R u65 Z862 65) 82),Z2027,Z3505,(R Z4154 u115 115)⟩,⟨(R u82 Z1113 82),(R (R Z2302 u47 47) u61 61),Z3762,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1470 u31 31) u61 61),Z2753,Z3945⟩,⟨(R Z587 u16 16),(R u34 Z1802 34),Z3220,Z4086⟩,⟨(R u27 Z937 27),Z2076,Z3575,(R u27 Z937 27)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2343,Z3808,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z305 15),(R u96 Z1527 96),Z2804,Z3990⟩,⟨Z664,(R Z1901 u103 103),Z3325,(R Z4117 u107 107)⟩,⟨(R u82 Z1008 82),(R u98 Z2148 98),Z3633,(R u82 Z1008 82)⟩,⟨(R u96 Z1226 96),Z2375,Z3868,(R u96 Z1226 96)⟩⟩,⟨⟨(R u80 Z387 80),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2909 u119 119) u128 128),(R Z4012 u121 121)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u39 Z1965 39),Z3445,(R Z4135 u115 115)⟩,⟨Z1063,Z2228,Z3706,Z1063⟩,⟨Z1288,(R (R Z2538 u115 115) u121 121),Z3902,Z1288⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1420 u32 32) u60 60),(R Z2696 u115 115),Z3930⟩,⟨(R u15 Z519 15),Z1746,(R (R u124 Z3123 124) u128 128),Z4057⟩,⟨(R u82 Z906 82),Z2051,Z3525,(R Z4159 u121 121)⟩,⟨Z1129,(R (R Z2326 u111 111) u125 125),Z3773,Z1129⟩⟩,⟨⟨(R u1 Z213 1),Z1490,Z2762,Z3952⟩,⟨(R u15 Z620 15),(R u98 Z1836 98),(R (R Z3224 u125 125) u128 128),(R Z4092 u115 115)⟩,⟨(R (R Z967 u91 91) u115 115),Z2086,Z3581,(R (R Z967 u91 91) u115 115)⟩,⟨Z1188,Z2354,Z3823,Z1188⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1533,Z2871,Z3997⟩,⟨(R Z668 u79 79),(R u34 Z1916 34),Z3335,(R (R Z4121 u107 107) u121 121)⟩,⟨Z1027,(R u98 Z2160 98),Z3641,Z1027⟩,⟨(R u27 Z1236 27),(R (R Z2457 u16 16) u47 47),Z3880,(R u27 Z1236 27)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 (R u1 Z1669 1) 34),(R (R Z2933 u59 59) u61 61),Z4021⟩,⟨(R u96 (R u80 Z817 80) 96),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3460,Z4140⟩,⟨Z1070,(R Z2244 u60 60),Z3721,Z1070⟩,⟨(R u18 Z1303 18),(R u34 (R u18 Z2561 18) 34),Z3908,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 Z1437 96),(R (R Z2722 u55 55) u61 61),(R Z3934 u115 115)⟩,⟨(R u27 Z528 27),Z1754,Z3190,Z4061⟩,⟨(R u82 Z912 82),Z2057,Z3540,(R Z4166 u121 121)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2330,Z3789,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1499 u95 95) u125 125),Z2782,Z3956⟩,⟨(R u15 Z630 15),Z1852,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4096⟩,⟨(R u18 Z981 18),Z2117,Z3591,(R u18 Z981 18)⟩,⟨Z1212,Z2359,Z3832,Z1212⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u96 Z1539 96),(R Z2883 u55 55),Z4003⟩,⟨(R Z694 u16 16),(R u98 Z1932 98),Z3351,Z4126⟩,⟨Z1039,Z2185,Z3670,Z1039⟩,⟨(R u27 Z1247 27),Z2472,Z3884,(R u27 Z1247 27)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 (R u65 Z1695 65) 98),Z2965,Z4026⟩,⟨(R u96 (R u80 Z823 80) 96),(R u39 Z2015 39),Z3465,Z4144⟩,⟨(R u18 Z1077 18),(R u124 Z2268 124),Z3735,(R u18 Z1077 18)⟩,⟨(R u82 Z1325 82),(R u98 (R u82 Z2587 82) 98),Z3913,(R u82 Z1325 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
