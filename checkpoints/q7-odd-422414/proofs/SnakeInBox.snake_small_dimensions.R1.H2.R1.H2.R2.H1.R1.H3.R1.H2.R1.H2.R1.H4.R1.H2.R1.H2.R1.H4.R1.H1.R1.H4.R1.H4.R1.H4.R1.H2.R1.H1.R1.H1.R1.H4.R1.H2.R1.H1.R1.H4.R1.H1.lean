import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s2569484 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 133602945163411) (lf 134156727763122) (lf 141838208024582)) (node (lf 792721505079378056) (lf 35737953509409) (lf 3424567) (lf 792721505079378056)) (node (lf 32437673615379) (lf 16443449557) (lf 1245208) (lf 32437673615379)) (node (lf 725166411895472272) (lf 1612345848116068390) (lf 725166411895472272) (lf 725166411895472272))) (node (node (lf 13356032135) (lf 101167352037526) (lf 136905641238745) (lf 13356032135)) (node (lf 117108525703317) (lf 14228750536) (lf 3440975) (lf 117108525703317)) (node (lf 12550627475) (lf 999917878962176150) (lf 138549069316126) (lf 12550627475)) (node (lf 1450151) (lf 16712016073) (lf 1450151) (lf 1450151))) (node (node (lf 11476787339) (lf 136902151184537) (lf 139104597409980) (lf 11476787339)) (node (lf 87421443301511) (lf 13758980235) (lf 3309923) (lf 87421443301511)) (node (lf 18144022421519) (lf 14967087315) (lf 138550948364346) (lf 18144022421519)) (node (lf 4094009387) (lf 1941613) (lf 4094009387) (lf 4094009387))) (node (node (lf 2080497671) (lf 846779546229620890) (lf 3244315) (lf 2080497671)) (node (lf 7896026202252887867526) (lf 1728595) (lf 3539321) (lf 7896026202252887867526)) (node (lf 35736342749209) (lf 16980353229) (lf 136355548954736) (lf 35736342749209)) (node (lf 62125695688721) (lf 132507124990128) (lf 62125695688721) (lf 62125695688721)))) (node (node (node (lf 9799024774) (lf 133053390676114) (lf 136905641320661) (lf 9799024774)) (node (lf 3422773267) (lf 1441187618644951072) (lf 3350935) (lf 3422773267)) (node (lf 87421711769739) (lf 16443416725) (lf 138548666662936) (lf 87421711769739)) (node (lf 1368103) (lf 1071984270166999206) (lf 1368103) (lf 1368103))) (node (node (lf 110510650499207) (lf 35737953558553) (lf 136905573990584) (lf 110510650499207)) (node (lf 1237015) (lf 127007083520135) (lf 3293523) (lf 1237015)) (node (lf 86322065875085) (lf 66526426882133) (lf 102266795671606) (lf 86322065875085)) (node (lf 1515697) (lf 15906660555) (lf 1515697) (lf 1515697))) (node (node (lf 86321394720907) (lf 4094124075) (lf 1949918) (lf 86321394720907)) (node (lf 118207768879239) (lf 15906480331) (lf 3457383) (lf 118207768879239)) (node (lf 1288047087694561294) (lf 14832722075) (lf 131954281152576) (lf 1288047087694561294)) (node (lf 1360113478899417102) (lf 139104396091597) (lf 1360113478899417102) (lf 1360113478899417102))) (node (node (lf 87420906365063) (lf 35738221912093) (lf 3473695) (lf 87420906365063)) (node (lf 84628054252200188107210760) (lf 16309215443) (lf 3342715) (lf 84628054252200188107210760)) (node (lf 35736342732817) (lf 1135028616360984732) (lf 35736342732817) (lf 35736342732817)) (node (lf 16174686383) (lf 7852679267) (lf 16174686383) (lf 16174686383)))) (node (node (node (lf 10134560903) (lf 1396146674501828646) (lf 136355885498580) (lf 10134560903)) (node (lf 10403111059) (lf 106115490054320) (lf 3506497) (lf 10403111059)) (node (lf 102814874558603) (lf 1540279456911474710) (lf 100066161770526) (lf 102814874558603)) (node (lf 15503581351) (lf 1908841) (lf 15503581351) (lf 15503581351))) (node (node (lf 13490069641) (lf 12953526455) (lf 942139) (lf 13490069641)) (node (lf 47832447000599) (lf 14564270279) (lf 3473751) (lf 47832447000599)) (node (lf 6936696433977169445004) (lf 119311441764505) (lf 131953610063926) (lf 6936696433977169445004)) (node (lf 1908873) (lf 16040878251) (lf 1908873) (lf 1908873))) (node (node (lf 112160656171146) (lf 3959775259) (lf 3326211) (lf 112160656171146)) (node (lf 118209782145171) (lf 15906480269) (lf 3375473) (lf 118209782145171)) (node (lf 999887088878043278) (lf 14161633435) (lf 131955757547606) (lf 999887088878043278)) (node (lf 1071953480082866342) (lf 16175194287) (lf 1071953480082866342) (lf 1071953480082866342))) (node (node (lf 96217938911367) (lf 139100906021021) (lf 3326245) (lf 96217938911367)) (node (lf 6789122479188201341064) (lf 1089988771796639890) (lf 100065222246416) (lf 6789122479188201341064)) (node (lf 106113677910173) (lf 1859683) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953460881) (lf 7718199347) (lf 12953460881) (lf 12953460881)))) (node (node (node (lf 11208351879) (lf 101717107957911) (lf 1693419988130267224) (lf 11208351879)) (node (lf 14161240211) (lf 178126521466952) (lf 3342661) (lf 14161240211)) (node (lf 10671579283) (lf 119311441748167) (lf 1294366) (lf 10671579283)) (node (lf 100617059360903) (lf 132506789404873) (lf 100617059360903) (lf 100617059360903))) (node (node (lf 5033385995) (lf 16711622839) (lf 139104664527037) (lf 5033385995)) (node (lf 47832446984199) (lf 1044953874296258696) (lf 3318163) (lf 47832446984199)) (node (lf 8117414155484147122316) (lf 136903762026649) (lf 126456320278586) (lf 8117414155484147122316)) (node (lf 12550791339) (lf 130857723248810) (lf 12550791339) (lf 12550791339))) (node (node (lf 3154255887) (lf 102816351084699) (lf 3514795) (lf 3154255887)) (node (lf 118209782145159) (lf 630801) (lf 3375481) (lf 118209782145159)) (node (lf 18144022470681) (lf 120960373571738) (lf 2031736) (lf 18144022470681)) (node (lf 1450033) (lf 1974385) (lf 1450033) (lf 1450033))) (node (node (lf 783713206245908614) (lf 138551351550108) (lf 3506479) (lf 783713206245908614)) (node (lf 1269787) (lf 14832804051) (lf 86871619387416) (lf 1269787)) (node (lf 88521223381137) (lf 1892455) (lf 88521223381137) (lf 88521223381137)) (node (lf 32439284424723) (lf 134706483585203) (lf 32439284424723) (lf 32439284424723))))) (node (node (node (node (lf 1138823) (lf 133603213598867) (lf 133605831098546) (lf 1138823)) (node (lf 792721505079361672) (lf 1441187618913452080) (lf 3473719) (lf 792721505079361672)) (node (lf 32437673615371) (lf 14564368533) (lf 126454038577176) (lf 32437673615371)) (node (lf 864779649745649816) (lf 1612345298024710182) (lf 864779649745649816) (lf 864779649745649816))) (node (node (lf 7305658333200028598407) (lf 100617260679318) (lf 136904835801273) (lf 7305658333200028598407)) (node (lf 116558434312338) (lf 1630279) (lf 3457359) (lf 116558434312338)) (node (lf 12550627467) (lf 999917878962077846) (lf 105564793733166) (lf 12550627467)) (node (lf 1515687) (lf 16040960227) (lf 1515687) (lf 1515687))) (node (node (lf 13624270987) (lf 16711622809) (lf 139104597278908) (lf 13624270987)) (node (lf 100615985504407) (lf 1663115) (lf 3342691) (lf 100615985504407)) (node (lf 10551681742394114621454) (lf 14967087259) (lf 117660629778496) (lf 10551681742394114621454)) (node (lf 1433647) (lf 16980517101) (lf 1433647) (lf 1433647))) (node (node (lf 3154370575) (lf 102816283967642) (lf 3326235) (lf 3154370575)) (node (lf 7896026205551422750854) (lf 1522279351851835410) (lf 3187075) (lf 7896026205551422750854)) (node (lf 35736342749201) (lf 14832738461) (lf 138554706460786) (lf 35736342749201)) (node (lf 62126769446929) (lf 132507124957360) (lf 62126769446929) (lf 62126769446929)))) (node (node (node (lf 1105927) (lf 3825639475) (lf 139104664576213) (lf 1105927)) (node (lf 5570256915) (lf 106115557171361) (lf 3375425) (lf 5570256915)) (node (lf 102815008792731) (lf 1761367) (lf 86871887822876) (lf 102815008792731)) (node (lf 56628540203047) (lf 8781695141208057757862) (lf 56628540203047) (lf 56628540203047))) (node (node (lf 10268778631) (lf 66524816023607) (lf 136904768684216) (lf 10268778631)) (node (lf 17044108140563) (lf 117661167575174) (lf 3342675) (lf 17044108140563)) (node (lf 103914386186389) (lf 66526426882073) (lf 105565330604086) (lf 103914386186389)) (node (lf 1908913) (lf 15906660523) (lf 1908913) (lf 1908913))) (node (node (lf 112710479093899) (lf 4094124059) (lf 3162371) (lf 112710479093899)) (node (lf 118209782161559) (lf 13758980237) (lf 3539303) (lf 118209782161559)) (node (lf 1288046537603203086) (lf 14967005387) (lf 133053792796736) (lf 1288046537603203086)) (node (lf 1360113478899384334) (lf 138554573168844) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 96216999387271) (lf 68723839311901) (lf 3490079) (lf 96216999387271)) (node (lf 119307280507029) (lf 14430134419) (lf 3383707) (lf 119307280507029)) (node (lf 35736342700049) (lf 1827031) (lf 35736342700049) (lf 35736342700049)) (node (lf 106114751783057) (lf 7852679251) (lf 106114751783057) (lf 106114751783057)))) (node (node (node (lf 11208302727) (lf 1396146674501828630) (lf 138554908754132) (lf 11208302727)) (node (lf 12013723795) (lf 106115490054304) (lf 3522881) (lf 12013723795)) (node (lf 10537361547) (lf 1540279456911376406) (lf 102265185058846) (lf 10537361547)) (node (lf 12282290311) (lf 66528037642343) (lf 12282290311) (lf 12282290311))) (node (node (lf 13490135177) (lf 106115288719513) (lf 207816020082746) (lf 13490135177)) (node (lf 47832446984211) (lf 15638012103) (lf 3490135) (lf 47832446984211)) (node (lf 8117288054694580748428) (lf 136903762043081) (lf 136351656640566) (lf 8117288054694580748428)) (node (lf 1044936280432230536) (lf 16040681643) (lf 1044936280432230536) (lf 1044936280432230536))) (node (node (lf 1171471) (lf 103916399648939) (lf 3350935) (lf 1171471)) (node (lf 100615985488007) (lf 1062970472097464460) (lf 3457393) (lf 100615985488007)) (node (lf 999887088878010510) (lf 122060556353738) (lf 1884262) (lf 999887088878010510)) (node (lf 1071953480082866318) (lf 1958119) (lf 1071953480082866318) (lf 1071953480082866318))) (node (node (lf 711647915559436422) (lf 139101174472861) (lf 3359023) (lf 711647915559436422)) (node (lf 7969714099905612644488) (lf 5973385299) (lf 105562780467216) (lf 7969714099905612644488)) (node (lf 88521357598865) (lf 23757471843) (lf 88521357598865) (lf 88521357598865)) (node (lf 16174817457) (lf 63228563054643) (lf 16174817457) (lf 16174817457)))) (node (node (node (lf 13355835527) (lf 100617327796375) (lf 1693419988130267192) (lf 13355835527)) (node (lf 14161436819) (lf 1679561) (lf 3244363) (lf 14161436819)) (node (lf 102815008776331) (lf 119311441748119) (lf 126454441230366) (lf 102815008776331)) (node (lf 127005875364007) (lf 16175145191) (lf 127005875364007) (lf 127005875364007))) (node (node (lf 9597722763) (lf 136901614297241) (lf 139104664395965) (lf 9597722763)) (node (lf 87421443301523) (lf 1663051) (lf 3514795) (lf 87421443301523)) (node (lf 1302559) (lf 136903761928345) (lf 131953878499386) (lf 1302559)) (node (lf 11745452171) (lf 130857723052202) (lf 11745452171) (lf 11745452171))) (node (node (lf 25840603750411) (lf 103366643826858) (lf 3547567) (lf 25840603750411)) (node (lf 6715326495144419672198) (lf 925769) (lf 3424633) (lf 6715326495144419672198)) (node (lf 18144022470673) (lf 122059885199514) (lf 2064508) (lf 18144022470673)) (node (lf 35737416622125) (lf 1657386792527921200) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 97317584773261) (lf 1581121) (lf 3522863) (lf 97317584773261)) (node (lf 17044376608787) (lf 16443416787) (lf 100065759117336) (lf 17044376608787)) (node (lf 106113677893785) (lf 57731273252903) (lf 106113677893785) (lf 106113677893785)) (node (lf 11289920815357093109778) (lf 133605898215603) (lf 11289920815357093109778) (lf 11289920815357093109778))))) (node (node (node (node (lf 1204359) (lf 102266796662930) (lf 2007157) (lf 1204359)) (node (lf 1812111379) (lf 1441187618913452064) (lf 3506487) (lf 1812111379)) (node (lf 10404224881745549475850) (lf 16443482325) (lf 131951596797976) (lf 10404224881745549475850)) (node (lf 864779649745649808) (lf 127008828350631) (lf 864779649745649808) (lf 864779649745649808))) (node (node (lf 84122371432583) (lf 1515577) (lf 136905574121688) (lf 84122371432583)) (node (lf 116558702747794) (lf 6912925767) (lf 3490127) (lf 116558702747794)) (node (lf 6862900449933387776138) (lf 999917328870719638) (lf 1425454) (lf 6862900449933387776138)) (node (lf 1368201) (lf 16040960203) (lf 1368201) (lf 1368201))) (node (node (lf 11476885643) (lf 1531963) (lf 139104060407996) (lf 11476885643)) (node (lf 118208171548823) (lf 630859) (lf 3359079) (lf 118208171548823)) (node (lf 1288047087694594070) (lf 14832787659) (lf 1572928) (lf 1288047087694594070)) (node (lf 26941189316623) (lf 16175177933) (lf 26941189316623) (lf 26941189316623))) (node (node (lf 87420906365067) (lf 1548349) (lf 3359007) (lf 87420906365067)) (node (lf 1253401) (lf 14430150867) (lf 3219847) (lf 1253401)) (node (lf 18143888220177) (lf 16980353181) (lf 18143888220177) (lf 18143888220177)) (node (lf 12953460911) (lf 132506990739632) (lf 12953460911) (lf 12953460911)))) (node (node (node (lf 1006706695) (lf 4094107701) (lf 139104933028053) (lf 1006706695)) (node (lf 12013707411) (lf 106115557105825) (lf 3440961) (lf 12013707411)) (node (lf 10671595675) (lf 47834326425623) (lf 1277980) (lf 10671595675)) (node (lf 12282355879) (lf 1071984270166769830) (lf 12282355879) (lf 12282355879))) (node (node (lf 10268844169) (lf 66524279136281) (lf 1024115) (lf 10268844169)) (node (lf 30238650343447) (lf 126457260597382) (lf 3359063) (lf 30238650343447)) (node (lf 103914386186381) (lf 12691900403601361141784) (lf 117659958689846) (lf 103914386186381)) (node (lf 1515657) (lf 15906463915) (lf 1515657) (lf 1515657))) (node (node (lf 112710479126669) (lf 3959840811) (lf 3227907) (lf 112710479126669)) (node (lf 100615985488019) (lf 15906611405) (lf 3342697) (lf 100615985488019)) (node (lf 122606352326807) (lf 14967005339) (lf 136352327729216) (lf 122606352326807)) (node (lf 1360112928808026126) (lf 1974511) (lf 1360112928808026126) (lf 1360112928808026126))) (node (node (lf 96217938927759) (lf 106115557187741) (lf 3522847) (lf 96217938927759)) (node (lf 119307817394327) (lf 133605092909203) (lf 86871082516496) (lf 119307817394327)) (node (lf 88521357631641) (lf 1826975) (lf 88521357631641) (lf 88521357631641)) (node (lf 132504104607919) (lf 7852679219) (lf 132504104607919) (lf 132504104607919)))) (node (node (node (lf 13355786375) (lf 1396146674501730326) (lf 138555110105300) (lf 13355786375)) (node (lf 14161207443) (lf 106115489988768) (lf 3547567) (lf 14161207443)) (node (lf 12550643867) (lf 1540278906820018198) (lf 105563719991326) (lf 12550643867)) (node (lf 15503646887) (lf 1621361843598311496) (lf 15503646887) (lf 15503646887))) (node (node (lf 1812062219) (lf 136902151184567) (lf 2072701) (lf 1812062219)) (node (lf 30238650327047) (lf 15638143177) (lf 3539287) (lf 30238650327047)) (node (lf 8117414157133615939732) (lf 119311441666201) (lf 105565599039546) (lf 8117414157133615939732)) (node (lf 1400875) (lf 15235375275) (lf 1400875) (lf 1400875))) (node (node (lf 25840603766799) (lf 103916399648923) (lf 3449251) (lf 25840603766799)) (node (lf 118208171532423) (lf 183623408467982) (lf 3482023) (lf 118208171532423)) (node (lf 999886538786652302) (lf 122060556353690) (lf 1966192) (lf 999886538786652302)) (node (lf 1071953480082833550) (lf 1958063) (lf 1071953480082833550) (lf 1071953480082833550))) (node (node (lf 783705509597364358) (lf 105565801365660) (lf 3440943) (lf 783705509597364358)) (node (lf 7969822186296669536392) (lf 7852433491) (lf 1179664) (lf 7969822186296669536392)) (node (lf 106113677910169) (lf 16309346531) (lf 106113677910169) (lf 106113677910169)) (node (lf 16174686353) (lf 134706483716307) (lf 16174686353) (lf 16174686353)))) (node (node (node (lf 11208417415) (lf 101167352135846) (lf 1693419988130136120) (lf 11208417415)) (node (lf 7748434236364146507923) (lf 1745097) (lf 3342667) (lf 7748434236364146507923)) (node (lf 10671579275) (lf 122610110881943) (lf 131951999451166) (lf 10671579275)) (node (lf 127005338427527) (lf 16712016103) (lf 127005338427527) (lf 127005338427527))) (node (node (lf 10403029131) (lf 12953526425) (lf 139104127525053) (lf 10403029131)) (node (lf 100615582834835) (lf 181424519471114) (lf 3162467) (lf 100615582834835)) (node (lf 18144022454295) (lf 977398781112287384) (lf 133053390143546) (lf 18144022454295)) (node (lf 12550758539) (lf 129757540335786) (lf 12550758539) (lf 12550758539))) (node (node (lf 3154239499) (lf 103366643826842) (lf 3383707) (lf 3154239499)) (node (lf 7895918115861830975622) (lf 598033) (lf 3449251) (lf 7895918115861830975622)) (node (lf 35736342749213) (lf 16980353237) (lf 131956831289446) (lf 35736342749213)) (node (lf 35737416622097) (lf 132507124990184) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 720655664502898824) (lf 35738222010417) (lf 3309875) (lf 720655664502898824)) (node (lf 17044376608779) (lf 14295916693) (lf 105563317338136) (lf 17044376608779)) (node (lf 106113677893777) (lf 1612345848116297798) (lf 106113677893777) (lf 106113677893777)) (node (lf 102816619585683) (lf 134156727894226) (lf 102816619585683) (lf 102816619585683))))) (node (node (node (node (lf 1204363) (lf 133053122240658) (lf 139104933028083) (lf 1204363)) (node (lf 1812127763) (lf 1441187618913386528) (lf 3522871) (lf 1812127763)) (node (lf 87421711769747) (lf 14832803989) (lf 136349643374616) (lf 87421711769747)) (node (lf 19596214316) (lf 1071984270166999238) (lf 19596214316) (lf 19596214316))) (node (node (lf 9731907719) (lf 35737953558581) (lf 136905574121656) (lf 9731907719)) (node (lf 116558702772373) (lf 118210990497927) (lf 3539279) (lf 116558702772373)) (node (lf 33537051025429) (lf 1777753) (lf 131953073193006) (lf 33537051025429)) (node (lf 1908903) (lf 16040960171) (lf 1908903) (lf 1908903))) (node (node (lf 13624500363) (lf 4094124083) (lf 1958111) (lf 13624500363)) (node (lf 100615582834823) (lf 14832738507) (lf 3424615) (lf 100615582834823)) (node (lf 1288047087694594062) (lf 14832787611) (lf 126456722931776) (lf 1288047087694594062)) (node (lf 1360113478899417126) (lf 16980484301) (lf 1360113478899417126) (lf 1360113478899417126))) (node (node (lf 96216999387275) (lf 35738222026781) (lf 3440927) (lf 96216999387275)) (node (lf 84628054252200188107210772) (lf 16309199059) (lf 3277179) (lf 84628054252200188107210772)) (node (lf 35736342732825) (lf 139103053652125) (lf 35736342732825) (lf 35736342732825)) (node (lf 11879702673) (lf 1990771) (lf 11879702673) (lf 11879702673)))) (node (node (node (lf 2617434119) (lf 1499191) (lf 138555110105330) (lf 2617434119)) (node (lf 14161191059) (lf 106115288670369) (lf 3473729) (lf 14161191059)) (node (lf 10537361555) (lf 1540279456911474758) (lf 126454307012636) (lf 10537361555)) (node (lf 11745419399) (lf 1071983720075411622) (lf 11745419399) (lf 11745419399))) (node (node (lf 110511187435657) (lf 66524816023577) (lf 1024059) (lf 110511187435657)) (node (lf 47830836387863) (lf 860233) (lf 3424599) (lf 47830836387863)) (node (lf 103914654638229) (lf 136903762043093) (lf 1490998) (lf 103914654638229)) (node (lf 1908921) (lf 16040878283) (lf 1908921) (lf 1908921))) (node (node (lf 112159850864778) (lf 3959840795) (lf 3293443) (lf 112159850864778)) (node (lf 118208171532435) (lf 14832738445) (lf 3285391) (lf 118208171532435)) (node (lf 999887088878043286) (lf 14966939803) (lf 1753174) (lf 999887088878043286)) (node (lf 792729753094504590) (lf 16175194343) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 96217938911371) (lf 139101174472891) (lf 3178789) (lf 96217938911371)) (node (lf 119307817394325) (lf 16309182611) (lf 95667175669776) (lf 119307817394325)) (node (lf 88521357631633) (lf 14967038111) (lf 88521357631633) (lf 88521357631633)) (node (lf 132503030849681) (lf 7718330419) (lf 132503030849681) (lf 132503030849681)))) (node (node (node (lf 10134610055) (lf 1396146124410372118) (lf 2039929) (lf 10134610055)) (node (lf 12013756563) (lf 106115221553312) (lf 3195205) (lf 12013756563)) (node (lf 102815008776339) (lf 122610110882003) (lf 117658348077086) (lf 102815008776339)) (node (lf 15503515783) (lf 136905372803303) (lf 15503515783) (lf 15503515783))) (node (node (lf 2885902347) (lf 12416639129) (lf 139104664527069) (lf 2885902347)) (node (lf 47832447049751) (lf 14564270217) (lf 3211609) (lf 47832447049751)) (node (lf 8117414157133615939724) (lf 136903762043033) (lf 1523770) (lf 8117414157133615939724)) (node (lf 102816082649227) (lf 130857723248842) (lf 102816082649227) (lf 102816082649227))) (node (node (lf 2080514063) (lf 103916399583387) (lf 3482023) (lf 2080514063)) (node (lf 118209782210711) (lf 925773) (lf 3252619) (lf 118209782210711)) (node (lf 1318945) (lf 122060556288154) (lf 1982578) (lf 1318945)) (node (lf 1071952929991475342) (lf 16040911023) (lf 1071952929991475342) (lf 1071952929991475342))) (node (node (lf 783713206245908618) (lf 138551351550138) (lf 3457327) (lf 783713206245908618)) (node (lf 7969822190145161576584) (lf 14564368595) (lf 131951059927056) (lf 7969822190145161576584)) (node (lf 106113677910161) (lf 16242229475) (lf 106113677910161) (lf 106113677910161)) (node (lf 1466419) (lf 134706483716275) (lf 1466419) (lf 1466419)))) (node (node (node (lf 13355901063) (lf 101167352135830) (lf 1693419987324829752) (lf 13355901063)) (node (lf 86321931657363) (lf 1745101) (lf 3359055) (lf 86321931657363)) (node (lf 12550660251) (lf 999917878962176198) (lf 136350046027806) (lf 12550660251)) (node (lf 127005875298439) (lf 16712081641) (lf 127005875298439) (lf 127005875298439))) (node (node (lf 10403045515) (lf 16711688377) (lf 139104597410012) (lf 10403045515)) (node (lf 118207768879251) (lf 1679563) (lf 3260771) (lf 118207768879251)) (node (lf 18144022454287) (lf 1117012018828214424) (lf 136351925076026) (lf 18144022454287)) (node (lf 102266259726474) (lf 130857051963562) (lf 102266259726474) (lf 102266259726474))) (node (node (lf 25840603750407) (lf 103366643761306) (lf 3522841) (lf 25840603750407)) (node (lf 7896026205551489900690) (lf 925713) (lf 3506553) (lf 7896026205551489900690)) (node (lf 18144022437905) (lf 14832803997) (lf 136354877866086) (lf 18144022437905)) (node (lf 62126769446959) (lf 1085498367919587504) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 792713258540826760) (lf 35738221944865) (lf 3359031) (lf 792713258540826760)) (node (lf 32437673631771) (lf 14832836821) (lf 117657945423896) (lf 32437673631771)) (node (lf 106113677861009) (lf 1612345848116297766) (lf 106113677861009) (lf 106113677861009)) (node (lf 133603213631667) (lf 134156727894194) (lf 133603213631667) (lf 133603213631667))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x159627a81e10a49 0x7860f081e30a45 0x78427781df09e5 0x78e27584c483c3) (w 0x122c232c4eb08c9 0x13be26e8474898b 0xe4c2ac4567898e 0x13ac24545698aa6)) (q (w 0x124e22d84928ad7 0x11ac14484590921 0x15b607c825c8923 0x123426dc4dd09b5) (w 0x15c61ba83868adf 0x11ca2b9c3350541 0xe4c20c457589d6 0x15de27584d88833))) (q (q (w 0x13222bcc1e309b1 0x15f61c1857b88ae 0x88c2bfc1a3043d 0x11ce2b584728b03) (w 0x11b22b5c57708fd 0x6e40eb446d88b6 0x160e0c581c68aef 0x13422c2c1b504bd)) (q (w 0x77c14444d18aea 0x11dc26a84688b0f 0x162e06483228b13 0x222c6c16309e9) (w 0x8ac108458f8406 0x164e2c481468b23 0xf722b6c2650ad9 0xcdc21545958786)))) (q (q (q (w 0x166620384008b2f 0x5222cdc3c3076d 0x3c22cec287098a 0x1354251459f846e) (w 0x13560f982968947 0x1202252c4bb0949 0x44c00445a188aa 0x9c42ad45a3821e)) (q (w 0xcc42b945a58a6e 0x15ce0cd81d08663 0x72c2d3c45708ed 0x13ac23f448f891e) (w 0x16ae2b582148b53 0x125a2d6c5a90915 0x125e14c84b709ca 0x85425bc4590909))) (q (q (w 0x137425744e588d6 0xc4c2d8c4670b5f 0x12b627584ac8b67 0x168423345b589b2) (w 0x11ac25b82168b6f 0x116e22d847a896f 0x11aa23dc3610541 0x8ac2ac445988b2)) (q (w 0x50a235c52f0a8a 0x114c23841438b66 0x2ec0a74453830e 0x101c2144471822e) (w 0x16ee091825e8b73 0x9722dec1a70855 0x47c0aa45bf84de 0x14940db80088b83))))) (q (q (q (q (w 0x17160dc81d08b87 0xa422e3c1b90775 0xdd41dc45c983da 0x173624782868b97) (w 0x127a2e7c119029d 0x128c234449f89d6 0x1206277848089d7 0x145a277c1ab0855)) (q (w 0x12bc23483130292 0x11d423b845508ae 0x11de2d9814888ab 0x522257c19b03ad) (w 0x6dc0e945d18922 0x72c2c481488ba7 0x6340f281d48bab 0x2f40fe821e8baf))) (q (q (w 0x176e15a83e28bb3 0xf6a269c45709a5 0x5b40a744d189a2 0xae22efc0c50bbb) (w 0x12040e642b9835e 0x11bc271844a8bc3 0x106a225c1870002 0x11cc14345e38722)) (q (w 0x11fc10945e58392 0x464004445d88ba 0x8542b5841e88ff 0x8a411585068ad7) (w 0x17a608f83548bcf 0x10722c2c2650b09 0x62c1c145eb845a 0x115e22b84828bdb)))) (q (q (q (w 0xee22f7c2df0aa9 0x99422145f18786 0xf0c21f45f3880a 0x17de11585148beb) (w 0xd4c23dc35d08f5 0x134626881c88bf3 0x17ee09082eb06b5 0x84a2fec3010821)) (q (w 0xd1c12f45ff8b5a 0x18060908354868f 0x1322301c1a103a5 0xbec178445788ae) (w 0x18160c582108993 0x1402303c3050889 0x77427b46098162 0x70c0ef85278a4e))) (q (q (w 0x149e0f085268c17 0xd6a2a6c22d0a99 0x1374263460d85d2 0x13762d5841a898f) (w 0x13ca2d5c2ff0541 0x6ac1f044f385be 0xcac20e460f87ba 0xe0422b82148c23)) (q (w 0x184e1c8842a88af 0x185621281af0851 0x160230bc5a70391 0x1866066814f012e) (w 0xa4a30dc43b0829 0x54230ec2950352 0xdc41ff461f80ca 0x188e0ff82228c43)))))) (q (q (q (q (q (w 0xa4a312c1ff04c5 0xc0421f46278462 0x18ae1d084248c53 0xc82316c2b10555) (w 0xafc1ab462f85d2 0xcc42c5463186c2 0xc9415883208b17 0x18d6167807e8c67)) (q (w 0xc422e5c3d30b95 0xd5231bc1450b62 0x51231cc35b058e 0x7fc201463b815e) (w 0x18fe1ba83fc8c7b 0x16de10985b70291 0x1042320c26b0509 0xed4131464387f2))) (q (q (w 0xf8a1dac11f06b6 0xa4a322c447072e 0x3fc0a2464782f6 0x180e30181d68c93) (w 0x54a325c3c7076d 0xb0c1df464d82e6 0x1946132825e8c9f 0x194e18885b10291)) (q (w 0x18922d9c5b30289 0xe6c1c44655837a 0xa5a32cc1950caf 0x12403e465b83e2) (w 0x64c11b82208cbb 0x9b4323465f818e 0xa6624c82988c8f 0x65e1e581970cad)))) (q (q (q (w 0x112224cc371077d 0x12ec25946578746 0x12ee0de858e8967 0x121a330c23d052d) (w 0x7c1904487892a 0x7cc1484663863e 0x198c156831e8ccb 0x19a605b81448ccf)) (q (w 0xdf61b8839306f9 0x1122335c1a90441 0x68c215466d87a6 0xaaa337c39d0712) (w 0xe1c338c3890042 0x19d6203843e8ce7 0xff233bc2bf06a5 0xf342244679882a))) (q (q (w 0x183e1e6860e8cf7 0x84a33ec12306b5 0xd7421f467f816e 0x107c2b7828486bb) (w 0x1a0e2da830e8d03 0xa22342c057028d 0x7410e46878452 0x2340524689843e)) (q (w 0x18361b5860c811b 0x186a293c27b0a4d 0x113c000461b860a 0x11462288000889f) (w 0x61a000c44d0001 0x139c219418788de 0x10ce2748432889b 0x12f222fc49508bd))))) (q (q (q (q (w 0x135c000446f89c6 0x125626784be8003 0x113a254c4b90951 0x1224231444f8972) (w 0x1146244845088c7 0x1062244c2fb0c85 0xafc1db44b98d06 0x12fe00b80e0897b)) (q (w 0x11f2267c0950b01 0x16d4188444f889e 0xbec201447d883a 0x13ac0a344d787fe) (w 0x33400444e385aa 0x15bc20f40cd81a6 0x7dc31044e78512 0x13ae0d0821c89d3))) (q (q (w 0xa1223ec0b108f9 0x64004456f898a 0x11f6116847c8b03 0x136414285f30839) (w 0x12b625a84ad0926 0x50a2f9c06902a5 0x10fa0a1c2a500ae 0x26c2674621881a)) (q (w 0x190e0fb825c899f 0x18a2341c01b0649 0xe641c3462985fe 0xf7615983dc8733) (w 0x15c2254c4a90981 0xdd433c44c187a6 0x1a2e0ca82208ae3 0x1f21e2c3c50979)))) (q (q (q (w 0xf342ca42cb8596 0x114e22984cc897b 0x1832266c36b0891 0xb0c1ab45958226) (w 0xb0c1ac468d8246 0xfac188468f8246 0x67c154838e87d7 0xe3c15983888553)) (q (w 0x1a4e10382628d23 0x97a25ec2b50979 0xbc234ac1bd0222 0xc3a34bc3570132) (w 0xf2c1db4699854a 0x13ae0ff84ea8d37 0xa8234ec1ff0439 0xf2a1afc36306be))) (q (q (w 0xa9c191469f859a 0x1a8e21e825e8d43 0xcbe199832f0541 0x19ce1c382b10ce5) (w 0xce619d83390541 0x10aa120c241052d 0xd4a352c3df0352 0x43c1aa46978d2e)) (q (w 0x1aa613984448d4f 0xef2325c2bf0c95 0x18c41e3844504ae 0x25c10346ab857e) (w 0x1aaa356c25b04be 0xdda355c64b088e 0x1aac22486af87a6 0x1ace11c842a8d63))))))) (q (q (q (q (q (q (w 0xf0c1e6839f0d49 0x1ad601680f68d4b 0xd4a35bc2ef0805 0x19d235cc2cd0592) (w 0x1ae419746bb86c2 0x97235cc2e906d6 0x1ae435d46bd83fe 0xdb40a846b9865e)) (q (w 0x1afe20386148d77 0xa82360c40d0c29 0x96a310c47b0c42 0x2dc0a446c384de) (w 0x1b1e17483fc8d8b 0xff2364c1230ca9 0x4841ad44098812 0x18a415046cb85de))) (q (q (w 0x98a25ec3c3097a 0xf0c1f046298406 0x1a9e17786a68d9b 0x1b3e1ce82430855) (w 0x54a368c3010825 0x11ac20d46d38186 0x1b5e0b784f08dab 0x14ca36cc1b704bd)) (q (w 0x6e413146db845e 0x1b7e1ba83be8dbb 0x722370c1bd04c5 0x40c22846e388e6) (w 0x76c0c341038202 0x76e08f835a830f 0xff2372c11504bd 0x752180c30105ee)))) (q (q (q (w 0x2ec0aa46e780d6 0x2bc23b41198232 0x1ba60f8866088ef 0x139a375c20304b9) (w 0xe02273c1df0726 0x7422bcc41f0af2 0x25c12d46ed8322 0x7fc2ab46ef84be)) (q (w 0x10bc21685370de3 0x11ac19b85008de7 0x11ec1aa46f58452 0xe440c4856a8def) (w 0x221c3c387071e 0xd522b5c093002e 0x98a37cc2a105fe 0x35400446fb8436))) (q (q (w 0x1bfe04980088dfb 0x173a380c2050805 0xac415645cf819e 0xbac381c3250642) (w 0xb7e16f84f48e0b 0x1c02383c2e90805 0x18e437c470185d2 0x1c260cd82208df3)) (q (w 0x1c2e1338169050d 0x11fa37ac6f50a5d 0x33c0a7447f823a 0x1c3e08e81508e1b) (w 0x71a343c1df0d0d 0x16a4108471188e6 0x10ec20942118916 0xd5c16683bc8827))))) (q (q (q (q (w 0x6c1c74713857e 0x77c2f247158032 0x4341b283568e2f 0xbc417c83568e33) (w 0x1c070471b8cfa 0xbe417840e18006 0x1c760c5855285f3 0x1c7e15082e70ded)) (q (w 0x11041a282530779 0x10f41a34721887e 0xefc2238356868f 0xe941a584488e47) (w 0x110c12a87228e4b 0xd042214347868e 0xd1c1d382530892 0x26c10287210e4a))) (q (q (w 0xd1e20383ff07fa 0xb261dc82c9077d 0x15141d3c1df09a1 0x62c22a81cc89a3) (w 0x14742ae82a5016e 0x55c26885510a62 0x115603f808300a6 0x13b602c806309d9)) (q (w 0xdb422a855509a2 0xc5c1e082d10a4a 0xe441938449076e 0x6c41fe83010542) (w 0xd5a22ac2b50356 0x14c27684d18c6a 0x151413587168c6b 0x55c390c55b0a1a)))) (q (q (q (w 0xd5c1b182cf0106 0xa840d881ab0c6a 0x149416f8301056a 0x154630685508e47) (w 0x11d42d08217016e 0x14742ae818b039a 0x149431a87230a62 0xc0415083ff03ee)) (q (w 0x18d615a81ab0362 0x131c1c082a50aa1 0x14c268455188ea 0x15440e381cd0a4e) (w 0x14c42a4855d0316 0x354060833c89a3 0xd8c3904527856a 0xa841c884d106ae))) (q (q (w 0x14c15a81ab0362 0x149c0a7815702aa 0x111c31a85250602 0x94c14882bf08aa) (w 0x6d40dc82590976 0xc041508423068e 0x26c15a82050356 0x14ba22ac3ff07fa)) (q (w 0x111c38944bb8e3a 0xc0415a82a10592 0x77c05b859c89a3 0x14342a2854f04d6) (w 0x155428c852f0ab6 0x61403f80530a4f 0x18d615284768aa3 0xef416885510a49)))))) (q (q (q (q (q (w 0xafc174811f022a 0xff404d8205068e 0x154616483d507fe 0x149404184ed0a4d) (w 0x47c08a83bd05a2 0xb241ea8347057e 0x81412a82910aa2 0x134421183ff0136)) (q (w 0xa840d881ab08aa 0xba415a83fd0602 0x163428c452787fa 0x20c2c6c5450aa3) (w 0xafc08f83bd05a2 0xa440d8852702ae 0x26c10284d104aa 0x115421181ab07fe))) (q (q (w 0xff418082b50542 0x1346121833c88ab 0x16436b45278536 0xa2c292821304f2) (w 0x8c05480df02a2 0x121c25182d500a6 0xa9418784b50962 0x154c2a78225064e)) (q (w 0xf541d981a304be 0xd4416184490012 0xb840fb82bb0696 0x149202cc09b040a) (w 0x12d4243852f0c0a 0x153c19382a5061e 0x16434d83d50aa6 0x1344158833b056e)))) (q (q (q (w 0x7dc1a382e90a4e 0x109c112830105c2 0x1661ff83fd08aa 0x14dc06fc42f0ab5) (w 0xc5c1ce86728697 0x1641fe866d07a6 0x176c0d4842680b3 0xf341e282a10742)) (q (w 0x16da02cc30100b2 0x16430a4317816e 0xb241e583b880b3 0xf2e031851486a3) (w 0x54a22ac11f04c5 0x1602038c0c100e2 0x13460e981d1007e 0x88a293c25f0dde))) (q (q (w 0x1052111c199018e 0x7422c0c3ff09ae 0x46c004460587a2 0x26c1ad469b822e) (w 0xaae34882aa8daf 0x150a348c375071d 0xe222a1c547054a 0x68c0e846ef86ea)) (q (w 0x5cc2f947138352 0x1c8e103825a8e43 0x103e20786070821 0xf7a303c69b0a6d) (w 0x41c386469b8786 0x1c9e17687028e4b 0x45e1b781170e19 0xe32386c1af0711))))) (q (q (q (q (w 0x10412f472987a6 0x972395c11b02a2 0x11022b5c1510ad6 0x1cac2b5472d880e) (w 0x15de1ea85768ad7 0x1552395c1b9077d 0x8fc14b472f85be 0xc8433180da8e63)) (q (w 0x1b9e0c786e68e67 0x73a39ac27904bd 0x1cde0f3818f00d6 0x1ce600b801d03a9) (w 0x88410e86ff088e 0x1cf60d384268e77 0x44e161811306ad 0x1cfe0ef839307b5))) (q (q (w 0xa42372c2710dc9 0xf3c1ef474184de 0x8fc3a04743872e 0x1d1e1ce83888e8b) (w 0x1d261c481ab03a9 0x11f23a5c2c30011 0x8d410e447d8656 0x1d3e19585008e9b)) (q (w 0x8c414b47518ab2 0x1d463a8854e8ea7 0x199a257c3d7095d 0x74218fc31f0566) (w 0x24c10446678082 0x11223aac221043a 0x199c0ea475787aa 0x97c0db86fe8ccf)))) (q (q (q (w 0xa7c19e475984ba 0xc14209429f8536 0xf161e683c4860b 0x1c62209c3d50b8d) (w 0x5fc37445c786da 0x1d3e3a7854e8e33 0x4621aec40b06b9 0xdbc2e7411986da)) (q (w 0x1bb61eb86ec8b9f 0x1a6a060c0c10e41 0xdb41da469b879a 0x1bd613d86f4876b) (w 0x1e2390c3d10891 0x1aaa03bc0770006 0xd84358407986c2 0x105613784148d57))) (q (q (w 0x492341c0170d05 0x19c2092c003000a 0xe02260c4c106ea 0x5c1104671854a) (w 0x1d6e061814e8d63 0xee41db8047037d 0x6fe2298394808f 0xc82155c2ab071d)) (q (w 0x24406d42fb85f6 0xb46168805081b7 0xf821cac09104b9 0x79414843b7879a) (w 0x114e1c9841a8773 0x1b5e09086d704b9 0x1d760dc83d50a4d 0xd5a3afc2e90cc5)))))))) (q (q (q (q (q (q (q (w 0x12cc18a4761822a 0x1d96161867c8ec7 0xef23b3c06b03ad 0x96a1dec3bb0d5e) (w 0x7410f46af83fe 0x11023b4c1ff0d3a 0xac42d5440f881e 0xa622d5c321064a)) (q (w 0xbfc214429985ae 0x64358476b881a 0x10c01d82d28033 0x1ac60cc81d685a7) (w 0x8723b6c0d1043d 0x654155476f8336 0x1dce06c82208ee3 0x1dd60f9839b07c5))) (q (q (w 0x10aa268c12109a1 0x882368c4270da2 0xa0a3bbc237031a 0x72a239c1c908e6) (w 0x10e41f245678ace 0x7cc332839f084e 0x1996203842687cb 0x11022f8c3cd0be1)) (q (w 0x8fc1f2477984de 0x2dc05684fe87cb 0x115e0c5845689ff 0x13fc27d80af0a59) (w 0x57e0af84f489ff 0x14b6299818b0abd 0xba431c85ab06a9 0x18c16a453386d6)))) (q (q (q (w 0x8523bdc2a50abf 0xfa41bf477d816e 0x101427443e98836 0x131c20d859106fe) (w 0x85220dc4db0b42 0x121c0e586c50502 0x1dec253845b08da 0xa060c580b700c6)) (q (w 0x1752274c1df050d 0x10b42ab459180c6 0x153a3c0c55b0eff 0xdb41b58519016e) (w 0x182c0f085488f07 0x7ae0f5829483c3 0x1a1a305c1ff0801 0x1b922ffc2290bfe))) (q (q (w 0x15ac0a747858372 0x67c06382208ad7 0x1e1e1f38754833f 0x74a2ddc1bd0b75) (w 0x19c2e947898376 0x1c5638a82aa8ba7 0x1002084c1090c3d 0xe5c213478b85de)) (q (w 0x1e3e0c482168f1b 0x5ee0f2817b0cc1 0xce22f1c4050bc5 0x11940a34791878e) (w 0x119412781448f27 0xe7c19c842a8f2b 0x4d21e4c2430792 0x101c2214797813e))))) (q (q (q (q (w 0x1e6e1b983828f33 0xf842ed82cd0541 0xede1e183b6859b 0x5522edc375068d) (w 0x7cc34d479d86da 0x1e7e031814a8d37 0x145a3d0c09b0409 0x7cc1db451789fe)) (q (w 0xb3617f82cc8f47 0xf823d2c5890391 0x1ce437f47a783de 0x66c384821d0cce) (w 0x1ce6333873a8e13 0xeda39dc1ab0cc9 0x80435b47a983b2 0x10341d286968d6f))) (q (q (w 0x1eae11582848d2f 0x7ea3d6c36d0309 0x16140e441fb889e 0x9e412e444f850e) (w 0x423081048b0b 0x3e40fb858488c3 0x18c36247af8426 0x1ece09182628f63)) (q (w 0x5243dac5890399 0x62405481b50f6f 0x1ee610e821f04c6 0x15dc29247bb80c6) (w 0x1df402980550312 0x122c23285a90d8a 0x1ef612e8265050a 0x1efe28c8057062d)))) (q (q (q (w 0x1efc0fb87bd0a31 0x1514297846b022a 0x1efe02a85d48f7b 0x170c054818903ba) (w 0x197c2ec821f043a 0x1bcc3e0c263046e 0x5b428c84f502ae 0x13140a347c38a8a)) (q (w 0x1ef408a87c28f8b 0x13d42ad815702da 0x1ebc334416d8f5a 0x190424584650b52) (w 0x1464297846b016e 0x1eb62ad85450a1a 0x1ebe2ad86f30b09 0x31c3dec1230011))) (q (q (w 0x1bcc3e1c5d9043e 0x1eb43d782370ab6 0x55c0b6817902e6 0x41423184aa82db) (w 0x1492045c08b05c6 0x14c0c481c503aa 0x2240fd410583b2 0x71602a859c8113)) (q (w 0x17b20eac27904b5 0x9f430b41fb854a 0x5242db827d88d2 0x6d40dc852500c6) (w 0x1cd2231c26504be 0x6e43b347c78372 0xfe41fd80588ecf 0x1f2e1d0842a8f93)))))) (q (q (q (q (q (w 0x9f436247cd8542 0x9f605b80630b6e 0x118e132864308c5 0x1e3a0e2c1dd0389) (w 0x6e413181d103ee 0x119c0ec85250b42 0x118c362859d038a 0x14640c2811500ae)) (q (w 0x55c27a836d0f06 0x1e6a0eec52f0a8a 0x61c0c582a508de 0x190432282270aa6) (w 0x77c263848b0aaa 0x1674233846503b2 0x2dc13580630d8a 0x48c39b858e830f))) (q (q (w 0x6e421685570e6a 0x14940dc81d50ab6 0x143428c842d030e 0x14bc0ee817902e6) (w 0x156c2a2816d02ae 0x118e063800883bb 0x17643e0821f0222 0x1bcc1b68519030a)) (q (w 0x156c2a2815709ea 0x11be0b681dd0476 0x155c09187690011 0x5e421686f30b0a) (w 0x8ec2ec855b08de 0xe220b6c1dd02da 0x14920eec78d07ee 0xfde02980550bae)))) (q (q (q (w 0x17120eec39703b9 0x7742f7446f83ca 0x13d4292818b0aa6 0x1dfc0c4846f0312) (w 0x1724129860483bb 0x77410b446f83da 0x15c36284670b42 0x14bc05b84f50ab6)) (q (w 0xff20eec1f70a32 0xb8407a85710612 0x541898315064e 0xaac1c782a3003e) (w 0x155200ac30b06ea 0x62c29282df08de 0x543bf42ab8312 0x85c0c482ab0aa6))) (q (q (w 0x1b1423385a10b5e 0x13d42ad81dd00ae 0x7dc28c852f016e 0xdd43a341dd847a) (w 0xaec0da84988557 0xa943bd81cd0706 0x108433943098316 0xdd415580590b7a)) (q (w 0xbcc24b832c8707 0xb7416c8313062a 0xe0c2ab42d9854a 0x16bc16c842d0aa6) (w 0x105c02b86c508ce 0x2dc2ad80e50616 0x13441ac40e58a5e 0xaec17081b903da))))) (q (q (q (q (w 0xb5418a85250aaa 0x2dc152830905be 0x97216cc4f500ae 0xffc26b834d082a) (w 0xb642a983750806 0x16bc26385a70946 0x15c362846708d2 0x156c072877f09ea)) (q (w 0x77428c852f09ea 0x55c0b6817f02ea 0x156a16cc16d047a 0x1ee42e142dd8de6) (w 0x1f0c1fb8263065b 0x8cc2ec821f018e 0x13d428c82d905ba 0x55c0b6817f02ea))) (q (q (w 0xb661ce838c82eb 0x7721a6c4010efd 0x186c1a641dd85ba 0x14641a0855b01ca) (w 0xcb2072c34304ba 0xa2c07285d90cbe 0x15c0ee826304ba 0x5b40bf84f50686)) (q (w 0x55c0ba836d0a32 0xbfc15a833c81cb 0x17fa0b6c429084e 0x1b6c27d41758162) (w 0x153427e41dd8bce 0x2c427c432d8bce 0x5221a6c30b09fe 0xe3e057838d80c6)))) (q (q (q (w 0x27c09c83c7009d 0x1e642228207000e 0x23404980f4809f 0x18542dc840d040e) (w 0xeda1fbc02d0486 0x7d41f0441583ea 0x11be11b821e8843 0x97224bc1df0aa9)) (q (w 0xd941388115009e 0xce41fb404f830a 0x126633a8361030b 0x135e222834304b9) (w 0x111c1cf81f507bd 0x6161e3818483eb 0x141fb862d05b1 0x154c0c28499040e))) (q (q (w 0x7dc10b81890316 0x16843c1830b088e 0x18c29786c508ce 0xce43678552830b) (w 0x119c26383c70612 0x1b1423484a30b4e 0x111c07280630a5e 0x7d424b42d982ae)) (q (w 0xb6426b8265050e 0x1b14232848b030a 0x55c2a2852f00c6 0x394292804f02f2) (w 0x13e1b68519088e 0xd620c2c3c903e9 0x111424481f5875a 0x9c408a844304ba))))))) (q (q (q (q (q (q (w 0xc2e37282d986ca 0x9941efc3c309ad 0x11942aa848b050a 0x174436281f703be) (w 0x11ac03180b70b6e 0xdb428c85450a5e 0x111c0728157009e 0x13240fa404f8a4a)) (q (w 0x4542218799088a 0x7d6372836504e2 0xeea1fbc3a10541 0x122622383bb8586) (w 0x2224cc5bb0011 0x135e09182550d12 0x111c34583770c9d 0x176432f849889f7))) (q (q (w 0x15541e184888a9b 0x13ec054859d03be 0x24244c1ff04a6 0x99426b865f0f76) (w 0x14642a280630a9a 0x13c29281570bb2 0x8dc1b6844701ca 0xdac2a7404f809e)) (q (w 0xf82027c04f09f7 0x15361e183e1888e 0x185a2b8c57f0c45 0x14622c2c4690492) (w 0x159c1c045c386da 0x924123827c8703 0x16e40d38754848f 0xe7c21545678856)))) (q (q (q (w 0x17260ca8754873f 0x179424582510f25 0x92c0a345d7850e 0x175a2c2c0630b0a) (w 0x1a122c2c58500c6 0x92412581c90b12 0x99c286817909ea 0x55c2eb806302ae)) (q (w 0xedc2ad458980c6 0x7640ef8555085e 0x13c29285370b12 0x882027c5450b86) (w 0x72c1448189044a 0x11942d3848b0b13 0x16b43be45d788d2 0xd943cb81f48b5b))) (q (q (w 0x3c4181808c8bcf 0x8ac18b408d81ee 0x17be020807c862f 0x1a2411080130119) (w 0x10341fb4013818e 0xce4046c42b0852 0x69c33243f78476 0x87c11082090c0b)) (q (w 0x24025813301d6 0xd9c11d85670cbe 0x8840d280f08097 0x8ec025809f017a) (w 0x12e1fb865f0b46 0x1ad2075c42d0a79 0x9440a34133846e 0x1d0a104c5d70bca))))) (q (q (q (q (w 0x154c1cb83890756 0x85c2aa81890316 0x16742d081d903be 0xc5c13e84670ab2) (w 0x18c22380b70d8a 0xc2a13ec1b503ee 0x1bcc0fe855b03ea 0x97c13e852f03eb)) (q (w 0x4542a7852504ba 0x154c322846a84fb 0x122c2aa8309050a 0x77c26385a70946) (w 0x119c234846503b2 0x14bc05b86c50b3a 0x1ee2184c063088e 0x169418486f3046e))) (q (q (w 0x153c08a827d04ca 0x9f62928063048a 0x4840da87990e45 0xd0e22781c90686) (w 0x77c2aa83c907c1 0x15521a1c34303b2 0xc5c2c381f707be 0x14941a1855908d6)) (q (w 0x119424584690b4e 0x61a18bc52f0d8a 0x1eb42ad8187885a 0x18c09d852f062e) (w 0x126218bc50d0a4a 0xc5c11b85d90026 0x6142ad4013809e 0x1554142846b030e)))) (q (q (q (w 0x119427a81df0916 0x2dc36281c50b3a 0x61613280630a5e 0x1ebc12a825703a9) (w 0x135c24487ba830f 0x8dc32f85d90012 0x4c1328185030e 0x1494031827d0a1a)) (q (w 0x178410b40138a9e 0x10b41558556830b 0x179c2ad4187888e 0x520c3c115030e) (w 0x155c25983750e1a 0x156c109842d090a 0x154c0c3830b08d6 0x6d40c281890316))) (q (q (w 0x111c12e825f03ee 0x4542a78525009e 0xdc42be40158a5e 0x94c10b83bf0906) (w 0x22a0c3c44703ee 0xc4c0a582f30072 0x11e42d78459062a 0x98c0da81cd08ea)) (q (w 0xa9414082bb030e 0x2dc03182450316 0x111c12183828117 0xb0c0cb858e830f) (w 0x94c36f85cb0592 0x154c1ba81870b02 0x9c421685570116 0x14bc05b80150b4a)))))) (q (q (q (q (q (w 0x454122854f088e 0x4c0ae850d00c6 0x195400440158a4a 0x11bc2ab80c7017a) (w 0x7d412e85a5085a 0x5742868115002a 0xc22009c2450026 0x52a00ac52f048e)) (q (w 0x92c124827f0f4a 0x122c126845c8117 0x19d20c3c28308e6 0x89423585b90f22) (w 0x77c3668554832f 0x65c0c381c583b2 0x57428683650116 0x111c29780b7002a))) (q (q (w 0x10bc2ad84310aae 0xf0c24b401580c6 0xd942d384450392 0x99c0a3850d08d2) (w 0x156c132824b0492 0x1672045c063085e 0x7120c3c2090152 0x22c0c34197888e)) (q (w 0x10bc2ad819700c6 0x111c1ba87708117 0x131c1be8046830f 0x7241d384750782) (w 0xfec1ac41c5888e 0x87437f82c3077e 0xe020eac4470442 0x7140da81d50312)))) (q (q (q (w 0x7162a985590ad2 0x7142aa83c30841 0x168c0c38553054a 0x12c1b282370cbe) (w 0x22c0ae85510a1a 0x156c0318015032e 0x14dc218842f0aae 0x13c223854f0026)) (q (w 0x4e1b585250276 0xe7a00ac4470e29 0x62c338404b8486 0x22e2238046809f) (w 0x65e1fe87a107fd 0x1212009c0130b85 0x4c2a241c58ec6 0x75636480088027))) (q (q (w 0xb7a0fac23d09a9 0x1ba416f420983e2 0x9f60318512848f 0xb7a13fc1a10441) (w 0x7d4009428182fe 0x7d4123855483eb 0x1e8c06f41f58026 0x7d40bf872f0a6e)) (q (w 0x10bc2b140df8026 0x3ac2a041f58862 0x39427d40eb83ea 0x8f41db8447052e) (w 0x37e06f801303e6 0x37c072c7190e5d 0x56c28640138026 0x3b6076822081bf))))) (q (q (q (q (w 0x1d520adc16d0885 0x7d60ca839d0cca 0xa4c148814d04fd 0x5f439842478462) (w 0x5f414b42ab83e2 0x8c426a430983e2 0x4dc18380a2862f 0xe8419e41318262)) (q (w 0xd0e33285b90602 0x24431483b10c79 0x87c06e8367899e 0xdf60ff87690892) (w 0x11e1e683c3008d 0xdda1c1c0630c69 0x8438143898b92 0x19e2010c221064a))) (q (q (w 0xac419f43018602 0x1042158c321064a 0x1d0217dc5fd05f6 0x3b4120427f84fe) (w 0x8cc2dc873b0c0a 0x9062c981c881db 0x1c3a1cbc3490779 0x34c2f9439f80ca)) (q (w 0xec61b5875e874f 0x19620f0c1c303c1 0x83c1a643bf879e 0x4260b78108869b) (w 0x13020b7c36d073d 0x24c1ca439f87a6 0xf261ea8712872b 0x1ce21efc3d70e11)))) (q (q (q (w 0x8e42b343e1888e 0x7d611c81f487ef 0x1c6a208c3d50ecd 0xe8c33a44218086) (w 0x1d4a227c16d0686 0x35c13f445d83e2 0x11ce174868288df 0x1554244c17705bd)) (q (w 0x128e00384208933 0x14da260c67b0931 0x8c41be44cf8862 0x13042ad842f0a6e) (w 0x15942ea437d8f02 0x19ec05481890aaa 0x154379821f043a 0xdf4119817f09ea))) (q (q (w 0x55c0e185190ab6 0x130428c40558982 0xdf633685528467 0x153c3a884770a01) (w 0x155403182a50502 0x55c2a7867b06fa 0xf9439742338466 0xdf611987810503)) (q (w 0x10c429b81f10e81 0x8d42ab878106fa 0x101c227437d8466 0xdf402a80ed0892) (w 0x2202ac233046a 0x133c2ab40ed8212 0x15422e872e8467 0x171202ac055062e))))))))) (q (q (q (q (q (q (q (q (w 0x2218bc18d07aa 0x1d5c292437d83fa 0x37c28c43e580aa 0x15429240df89ea) (w 0x13061ea8524889f 0x7520acc1590a19 0x7fc11887690eda 0x14da0eac3e50f02)) (q (w 0x156c0ea83e5885e 0x135611885c883ab 0x2226bc2e906a5 0x3440f881810d2a) (w 0x11bc13f80cb01b2 0x754227826f051e 0xa3c1188740851f 0x754137862703aa))) (q (q (w 0x1552147c2330eae 0x8c414882098412 0xf4018807e889f 0x1d2c30685f9007e) (w 0x36406881810012 0x126417480210196 0x113c139828d0516 0x754147852500aa)) (q (w 0xc410482968063 0x10c429c40318462 0x1560f28296807b 0x19b433d87570061) (w 0x7560c686668063 0x139a104c0670f11 0x7fc2b8428b845e 0xa3e0b98470851b)))) (q (q (q (w 0x1eca227c06d0c99 0x9942f2446f836e 0x98c12e8471836a 0x1c161871a8933) (w 0x14e61be825c8a27 0x2229ec711050d 0x5e407845418242 0xea422240f1813e)) (q (w 0xf540dd864e8aa3 0x6e40fe82628ac7 0x15c61b283548acf 0x8222bec02d01e1) (w 0x159c004420987aa 0x7560f481d48acf 0x100a29cc6d90a71 0x152a2c0c0970132))) (q (q (w 0x4e22a5c5350862 0x48c38d4139822a 0x3443824593800e 0xb04091835681a3) (w 0xab615982ac8583 0xace2c381df091d 0x145a247c2eb0c01 0x47c2b5434d869a)) (q (w 0x15ae06a85f28a2f 0x14aa2d1c05100f9 0x5c191432d865a 0x57c28c401b8036) (w 0x5ac27a415f8a02 0x4c224416b8a02 0x8fc27787308b93 0x175e11e805489df))))) (q (q (q (q (w 0x14622c5c2a70b15 0x17662a2850d02ba 0x3ca2f0c4470f4d 0x1a822f3c09f017e) (w 0xf0c30745f381b2 0x17861e185e08bfb 0x15be133856f0c91 0x14c20b5c16b0a89)) (q (w 0x177a300c5050452 0x742085c10b06de 0x99429345df8356 0x106a293c28503b2) (w 0x62c298441b8456 0x1784009460f8aba 0x1396272838c8bc3 0x149c1444617815a))) (q (q (w 0x149e0c586168513 0x1aba313c1a90e75 0x13a2022c6bd008a 0x9942ce4629898a) (w 0x63438982208c5b 0x75a321c4470c7b 0x7f410d8009002e 0x192600b86b08c8b)) (q (w 0x1442326c1d30a49 0x6121a6c4ff069a 0x16c418a41858316 0xb5e16b82bc89ff) (w 0x16c607f87c50e15 0x6dc09186fb039d 0x3461b580d08c9f 0x37232ac7a50291)))) (q (q (q (w 0x114232cc003000e 0x724043800f006e 0x15d41c681470396 0x512007c06308ca) (w 0x21605580e7010a 0x21e249845b0b11 0x13a2055c11b0dc1 0x111c389426b84d6)) (q (w 0xdb4289445b8372 0x7f404882628a27 0x16260fe821f0123 0xcb2279c06709e5) (w 0x3e427141dd83ba 0x8e40c683e0865b 0xcac057831089c7 0x111c00a87488ccf))) (q (q (w 0x15b40b0863a802b 0x584249846d050a 0x52c18682d48adb 0x8c41dc430d894a) (w 0x1296136825e8773 0x167a31dc23d0c8d 0x3ca015c02b018e 0x20c0408129002e)) (q (w 0x12440a34129804a 0x167e0d480828923 0xcf2052c3070149 0x18c37143078026) (w 0x81a323c1df0b0e 0xf54144409b8136 0xafc20942898372 0x6e42f84413878e)))))) (q (q (q (q (q (w 0x1a1615f87608ce3 0xf8214cc2db0531 0x6e431e42db8462 0x6a418b43e187aa) (w 0x6643de463d843a 0xf8404882630c7a 0x14740b1859c8123 0x79403784f70a92)) (q (w 0x1914029806703b2 0x86c1ea81d703a2 0xf8405482650122 0x75c01f864480cf) (w 0x97c1ea803f8436 0x6e41f0806704b6 0x14fc115853480cf 0x58e10380aa8123))) (q (q (w 0x1bb20e3c1df038d 0xbcc17141e983d2 0x1792179c313062a 0x16121f0c2410496) (w 0xd943b044f783be 0x25404780f48b0b 0xce4121859705e2 0xe8414e829b0066)) (q (w 0x74c0d085768067 0x902047c1b907aa 0x126412d80f9036a 0x99431481468487) (w 0x77c24c824301f2 0x96e1f586108487 0xe861f683f108f9 0xfa216bc2d70abd)))) (q (q (q (w 0x1b121f4c4cb09c2 0xc5a1f5c0b709fe 0x7fc10c86d10356 0x11f61ea872a87db) (w 0x372183c31d060d 0x76a24cc01306d6 0x86c2bb41db86da 0x13fe10c837d0032)) (q (w 0x9c41b281150269 0x4e22afc07d00a2 0x60c03d827106ca 0x140203dc1f10abe) (w 0x154c28c854f0c6a 0x1ec276815f0273 0xa6c00c81b30a4a 0x1ca436882b5064e))) (q (q (w 0x34c10d81ff056a 0x13fc00f801101b2 0x31c14e80a30432 0x8643e581fd06fa) (w 0x14640b0854480f7 0x57c32d80a38a02 0xc9c36041b382ae 0x18c32581390542)) (q (w 0x10b422385190ab6 0x1ec27f85570a4a 0x86406980c70366 0x7fc1be80d906ee) (w 0x1ec1ce872880f7 0x7e1be801f0436 0xd5c26483a5087d 0xecc1ad407b86aa))))) (q (q (q (q (w 0x5b421d82f104be 0xe5a03dc07b0ed6 0x110a0d9c16d086e 0x9640d984450d2e) (w 0x1e0203dc07b04aa 0x1ec22441b383fe 0x7c10c81fd0366 0xdf406c81ff018e)) (q (w 0xcbc19c80dc803f 0x6ce1b685e880f7 0x7fc06b811b0a25 0xc6c315411b803e) (w 0xd5c33e847b0876 0x14e41b5804307da 0xe5e00f81230006 0x109c03d83050581))) (q (q (w 0xe5c32781ab0856 0x7fc091836b0a72 0x46c00f800303fa 0x7c00180dd0432) (w 0xb0629281fd0236 0x7c00181230a71 0x111c31c43978a4a 0x7c12a81b703ae)) (q (w 0xc1421c82d30436 0x10ac213807b0992 0xc0fe81ff0356 0x7c10c82c10196) (w 0x46c29283ed072e 0x138c21081ce83af 0x7fc1cb825503ae 0xb04065821b03fa)))) (q (q (q (w 0x32e292801f036e 0x7a0dbc31b0cf9 0x6dc2c941cf8b76 0xbfc15a82c7060e) (w 0xc14214842700f6 0x1264346407b8006 0x70c0e7807b0006 0x7f400f811b0196)) (q (w 0x146a00fc21903fe 0xc2c0c0407b80c6 0xa4413f81f1003e 0x91c11880130526) (w 0x32e16e826f0772 0x1eda08dc3950011 0x12642c481b500c6 0x55c0a685250a32))) (q (q (w 0x1a240c681a1052e 0x87c054821d0312 0xff2065c2310196 0x63416d41b78682) (w 0x32c1a541cf83ca 0x684313875483af 0x19d4168807e83ff 0x6040b681b10032)) (q (w 0x101c332865901ba 0x1d54049814d063a 0x73c009874d0442 0xa44139829707ee) (w 0x75c11a80cb03fe 0x10e41c4808a829b 0xa440a6873d0c0a 0x32c0e781d703fe))))))) (q (q (q (q (q (q (w 0x57c3df408b846a 0x53609d84f50aca 0x75e0ab845d02bd 0x4e415181950d21) (w 0x1d442a7831300c6 0x8cc233836b0b5e 0x14640eb8447028a 0xdb406585250116)) (q (w 0x13ea0ffc1cf0026 0x4c28081ff015e 0x8c4184850d01fe 0x73c29b836d0a32) (w 0x7fe2aa82df0196 0x7fc26a8375077d 0x4c3a881390196 0xdb428c806306d6))) (q (q (w 0x22e0e785250116 0x73c009836d03ad 0xabc0df408b8116 0x6fe05883128197) (w 0xa320e7c01f0441 0x60c04141d786ce 0x866031824283ff 0x872108c2110b0d)) (q (w 0xb9437b41cf839e 0xcbc2f9421b853a 0x8e40e742318542 0xdb424c42358326) (w 0x116022811a848f 0xd4006812708c1 0x21407480e70496 0x11b422f82850292)))) (q (q (q (w 0x18dc18884b50926 0x1762006c0af02c2 0xdb430c40858ae2 0x3a61e881d481cf) (w 0x1bba08dc36b09ad 0xdac247412787a6 0x92e1e7877483ab 0x145a068c00501a1)) (q (w 0xa6c2c5425586da 0xa5e0ae85b084ff 0xfa094c1790251 0x1c0b1403f84b2) (w 0x6e41ea81d282c7 0x86e1b5821a83a7 0x100212cc1230945 0x4342ee429b8c36))) (q (q (w 0xcac00642af86da 0xb062fb8510801b 0x4c2018c08b0061 0x564280403b8076) (w 0x55c39880a28117 0xbb410184028263 0x6860d0866a82b3 0xb1e002800700e5)) (q (w 0x1b52044c20b0111 0x82e2aa85590ad2 0x1582048c0910a51 0xb4e29885490456) (w 0x155216dc07f0e5d 0x1b9a16ec5190c8e 0x3c216fc1e7088e 0xcc42f340f1817e))))) (q (q (q (q (w 0xc5c0d4869c85ff 0x18c28c4305831a 0xc26029808e860f 0xc5e0a4830b8a4a) (w 0xd6a18dc2030f15 0x85a17cc35705f2 0xfc418841c5838a 0xd9e35f8232863b)) (q (w 0x5b411c8657068d 0x101c1b3833b0666 0x8cc396847b0466 0x8fc1b282748677) (w 0x13d219dc33b06cf 0x5a6286854502d2 0xcec33282b50b71 0x165219dc23308f6))) (q (q (w 0xcec1a543898586 0x149427681388677 0xb441d580830e26 0x4c40c180070e5a) (w 0x8e410283670c4e 0xce415b816d047e 0x111c1ba86bf064e 0xd9420381b706d6)) (q (w 0x166423d836d06c2 0xd2c119833b0682 0x55c2eb858c8263 0x81404b83588273) (w 0x4b400b82da82db 0x88413a8359048e 0x7440b680310402 0xbdc1d483ab0b32)))) (q (q (q (w 0x69c0d8833d0686 0x1e6415a84230356 0xce41e1836b088e 0x4c430a8675078e) (w 0x4b6119834b080e 0xd1c1d4816d0b31 0x4b433286750472 0x5b6119834b0262)) (q (w 0x12d424982850a89 0xdb4051834d0622 0x8fc11c816d05c2 0xce40968665044a) (w 0x1e641328675078e 0x1854193836b0a9e 0x8cc1a584070262 0xb8431b8518825b))) (q (q (w 0xd4c051834d01f2 0x16620b6c5c706ae 0x5b204bc099012e 0x8e413a83470752) (w 0xc9c0968799047e 0x1854197854f0672 0x8cc2038675078e 0xd0a04cc34b0262)) (q (w 0xce419780990cae 0xf1c09684070c2a 0x4c4119834b0cea 0x13e4117851e8133) (w 0x4c609c815e825b 0xc5a09cc6870a49 0x1164186416d871e 0x14c031864c8363)))))) (q (q (q (q (q (w 0x9cc30e41b7888e 0x6560ca81ce8403 0x8ce002836b0e4d 0x14642a282970a6d) (w 0x59c28642478a1a 0x9d61b5847282cf 0x140214bc58f0db9 0xc04331428b8516)) (q (w 0x816102829a856b 0x74a14dc36f0e49 0xdac33d42d183ca 0x6e41ea835085b7) (w 0xc061d6844485ef 0x15da186c6ff0db9 0x85200ec01d002e 0xcac0df4311845a))) (q (q (w 0x8ee11d821e837f 0x1dba18bc0310a89 0x6a40e8432b8792 0xcee0dc819b07ae) (w 0xcec00c84f30011 0x15240cd857703fa 0xcac01881b903d2 0x6bc1ef40198372)) (q (w 0x152c0cd81270356 0x6601885230032 0x155a01dc03b02a1 0x1c1c2ab41ab868e) (w 0x7f6137875c83d3 0x7f2195c05709e1 0x7c414041fd83ca 0x182429742818e8a)))) (q (q (q (w 0xc4a19dc0310a9e 0x85424284b3054a 0x154c2978501045a 0x1d4429285590976) (w 0x7f4018854f0502 0xc4297433b8676 0x13e41d0851e867b 0x7dc12e80f90cd2)) (q (w 0x12d423684870426 0xeac1c582a30626 0x49c2ab86ad081e 0x8940d181af07a6) (w 0xc413781f10522 0x153c0bb8751069a 0xcf419d80310502 0x92c19d41af82ae))) (q (q (w 0x92c0d7872e8497 0x17220d7c26f0c3a 0x1cba0fec1af03fa 0x9bc11e829302fe) (w 0x6be0fe83cd035e 0xfcc0fec4030aad 0x155a125c2e106e2 0xcbc04642818b32)) (q (w 0x8ce1198556811b 0x1cba149c2ab02bd 0x111c2b941ed83da 0xcee2e585568557) (w 0x155a174c2e90aad 0xdd42ab433d87fe 0xd0e1fd85568683 0x81a1a3c3f50aad))))) (q (q (q (q (w 0x101c2ab420787ce 0xd86205855686a3 0xbc2173c2e70aad 0xbbc2ab42f187ce) (w 0xbb6176855685df 0x155a1b3c3f90aad 0x18342ab42038406 0xdde1f3837686eb)) (q (w 0x155a1c5c6790aad 0xd742ab43978c46 0xe8635c855686bb 0x155a1dcc3e70d55) (w 0x1a9c2ab43bf8d96 0xf3e3808556878f 0x155a02cc0590aad 0xf9c34943d18e3e))) (q (q (w 0xf7e375855687af 0x155a1cfc39f0aad 0x1b1c2ab43b18762 0xfce275855687db) (w 0x155a1fac7690aad 0xf9c20743f78d3a 0xfee305855687f3 0xef21fec5330aad)) (q (w 0x176c2ab43bd87ce 0x10061f386ac87ff 0x155a0cbc1970aad 0xf9c17d4187830e) (w 0x100e31f855685f7 0x962075c3e701d5 0xa342ab425987ce 0x101e35b8556851b)))) (q (q (q (w 0x155a205c5810aad 0x106c2ab411b8236 0x106e3e48556881f 0x155a210c6270aad) (w 0x49c2ab44238c4a 0x109e35e8556824f 0xca0b1c3e702c5 0x1142ab403387ce)) (q (w 0x75e0eb8556808b 0xbe2204c4090aad 0x25c2ab42f987ce 0x10a635f8556812f) (w 0x155a1c4c3890aad 0xc6c2ab415982b2 0xc1618285568637 0x155a102c2050aad))) (q (q (w 0x1b242ab4297852e 0x10ee3178556886f 0x155a04dc3e70135 0x9d42ab42b5856a) (w 0x41e083816884eb 0xcfc18c82b70045 0xf5c14b40238562 0x4bc05342b18372)) (q (w 0xc8404e80ef0606 0x45c10183df05da 0x180a04ec36f019e 0x1be1ea806f0376) (w 0xf6a053c4b70295 0x15ac07640cb8196 0x3be1b583b881db 0x175a097c36b0cd9)))))))) (q (q (q (q (q (q (q (w 0x9b430e42b782ae 0xe620bec17d05db 0x324004430387ba 0xcfe06786fc8633) (w 0x59e28081670a89 0x221ccc1af099d 0xdbc2b5816f0b9e 0x102c04983fc82df)) (q (w 0xf3e1e781e983d2 0xf6e03f81f10305 0xf0c1ae83030541 0xa52181c341078a) (w 0x16d420f426d84da 0x7140fb833c852b 0x7160c482a3070a 0x19fa058c0b10621))) (q (q (w 0x2dc2b7431188d6 0x8a430b435d82ba 0x14042a285190976 0x6ba1c2c0a30a5e) (w 0x15042b343dd899a 0x133c0ccc1990ac6 0x1d5a1efc37906ee 0xcb428c43e786d6)) (q (w 0x1b415285670bb2 0x14c397854f00d6 0x13342bb86e50576 0x133c0dc82f708fa) (w 0xf641ea856307be 0xcb6018837906ee 0xf662ad81af0a89 0x14ea0dbc1e7036d)))) (q (q (q (w 0xfc328406780ce 0x122c10e8221050e 0x51c2488465044a 0x15dc0e8805303b2) (w 0x66c0e180190372 0xcb4033401987aa 0x156a01ec03d0862 0xdac190403f885a)) (q (w 0x58411484e480cf 0x556034815482c3 0x14c1b585c1099d 0x7461a285aa8337) (w 0xf9c218827d0a49 0xa9c004421d8336 0xbec19786210646 0x7441d281d5087e))) (q (q (w 0x87401f836b0892 0xf6c2d141d1857e 0x756028805309da 0x2423e819d06ed) (w 0xb942fc419d8aee 0xa40ea42218542 0xee411084ed04fe 0x17ec0ce85250336)) (q (w 0x8740e8858500a6 0x17ec004836b007e 0x66e1b5821d03a2 0x17ec04983b304c5) (w 0x133c26680090242 0x7520cec19b06d6 0x141eb83b30b0a 0x7429280c90022))))) (q (q (q (q (w 0x66c0ce80d901aa 0x74601f836b0772 0xee40e8811503a9 0x324008803f06d6) (w 0x67406a801d0a4a 0x10c429b84cd0336 0x1a3435183bc8023 0xb0c26781bd0246)) (q (w 0x4601f836b0022 0x171200ec3490889 0xd04337419b888e 0x16f42ef842a833b) (w 0x746223845b0372 0xd0409385e30679 0x84c10a81f70312 0x91a0eac5a109b6))) (q (q (w 0x15c00981d903da 0x15e1b684f50a32 0xd2c02b854d0e5d 0xd2c267830280af) (w 0x143407f81430aa6 0x1cbc2a780af0a6e 0xdb406f84470a32 0xdac02b80990ea2)) (q (w 0x15e27a80570a02 0x8e435981a7039d 0x50e18486c481bf 0x15a0b0c0ad02c1) (w 0x2fc2d540578e32 0x8760c580b083db 0x108a0ebc1d70891 0xdac21d4221822a)))) (q (q (q (w 0x22e0458518848f 0x17ea13ec36f0ad5 0xdac0c342e586d6 0x5b6057816c830f) (w 0x142a01dc0070075 0x9ae28a852104d6 0xc4c25a846d0285 0x12c17b42fb816e)) (q (w 0xc0e17483548097 0xb2a0acc159079d 0x6e41e442cb804a 0xfd4022821e8613) (w 0x6ec1dd40458de2 0x87e054862c8377 0x6560fa82390329 0xc62098c1e70261))) (q (q (w 0x91426741f5817e 0xa6c1b580ec8633 0x53c01d833e81db 0x4341a5827306d6) (w 0xcfc02084a502ae 0xdac086814f02a2 0x187c004403b82ae 0xdac12281170c0e)) (q (w 0x5bc27a404184fa 0x55c01d850d02ca 0x15441e7403b8a02 0xd2c13983650236) (w 0x45e01882450632 0x55c08b826d0a6d 0x5462408214822f 0xec04581f1022d)))))) (q (q (q (q (q (w 0x1c6401dc03b02be 0xec0ab8660822f 0xee08b872f03e6 0x1a40b480d5055d) (w 0x55c1b581530076 0x1a40b5411781aa 0xdac0a981170076 0xcc206ac0d502ae)) (q (w 0x46c051858d0596 0xec406a803b02ae 0xcd4051411784ea 0x17641d8811706be) (w 0xd7a08bc0d50076 0xdac05185d904fe 0x133a0a9c0d50076 0xec2ec8117022a))) (q (q (w 0xdac342411781aa 0x59601d80d50bb2 0x4dc0b2863104ed 0xdac198804d022e) (w 0x16342ec815302ae 0x45e01d80d50146 0x13415082a70571 0x4dc00d807c826f)) (q (w 0x45c07980f70142 0x17642c680c9004a 0xec0ab836b0146 0x2142ad407d81aa) (w 0x17641b582eb021e 0xec05140a18076 0x3ce39f854481ab 0x156a05fc0bf0465)))) (q (q (q (w 0x133c217830306ca 0x3540b38537021a 0xff206ac03b06d6 0x354062807d08fe) (w 0xe2400440c5899e 0x176429b842f0142 0x1f401d80c5099e 0xbc021865c8143)) (q (w 0x18e40f6835f0012 0x454174830306ea 0x28c03e815706d6 0x28401d858d0bb2) (w 0x10e12f80a0805f 0xbc0218271007d 0x28401d85d90222 0x28c0ab802d0bde))) (q (q (w 0x3c2017c03b0b1a 0xbc004802d0b3e 0x1764051807d02ae 0xbfa017c03b0b1a) (w 0x1240268009005a 0x28c2ec858d005e 0xb603e803b02ae 0xec0ab804102d1)) (q (w 0x5aa017c0a1005a 0xb4017810b01da 0xb60ab803b0142 0x6000849b0579) (w 0xbe209845b0f99 0xee1b580990ea1 0x122c01781390aa9 0x14bc232840d0d4a))))) (q (q (q (q (w 0x37c0b6855b07b2 0xdb428c8099085a 0x1d44193854f0c2a 0x28a020c50106d6) (w 0x10e0ab836d09de 0xdac3a883270082 0x126223819c8083 0xe14027823f0c25)) (q (w 0x119c26380490aa6 0x14bc0e8816d0a4a 0xdb428c803b01be 0x1042808751064e) (w 0xc9c021836b0a9e 0x92a01dc36b0ea2 0x62c0fd821703ee 0x10e1c685248083))) (q (q (w 0x13626d85af04b5 0x1464144838f0a49 0x134233848d06da 0x133c026c03b045e) (w 0x1462027c3170ab2 0xdb427d804f015e 0x16bc18e8212809f 0x1342a2407d8b42)) (q (w 0x156c2ac84cf035e 0x13c2a7834d085a 0x156a026c36d06d6 0x28c027c42d0732) (w 0x1361b5836d009a 0xfea050c003030d 0x199c308840505c2 0x1bc42b684b509c2)))) (q (q (q (w 0xaa415040c5845e 0x101c32583610012 0x111c1a080a10806 0x3561b2850c8143) (w 0xc4c2d984ad01fe 0xdb428c836b0a9e 0xa94050855281bf 0xd2c00682e101be)) (q (w 0x146405780c50a6e 0x153c026803b06da 0x15142ac822f06d6 0xdb4051400d8062) (w 0x36018800d0143 0x136424387950425 0xd041c340c589c2 0x5c417640ed888e))) (q (q (w 0x49c17081c481e3 0x1512076c0ed0806 0xa942aa80df0d36 0xe4407685530ad2) (w 0x3142f5841f080a 0xdb428c85370696 0x10a062c559045a 0xdec2a940438286)) (q (w 0x75420f80b1037e 0x8b426d85a10b5e 0x146402180c48163 0x1564058846706da) (w 0xec1b6834d0a5e 0xdac006854f009a 0x8040be834a801b 0xdb4051808b02be))))))) (q (q (q (q (q (q (w 0x36280800d02ae 0xc2c23b404d8132 0x6542a982a50706 0x13ec006803b009a) (w 0x1f423340b1807e 0xf64297816d0452 0x2c4026836b086a 0xfc01d84fb015e)) (q (w 0x1f61738408809b 0x6d42aa81df0a79 0x69c06e858907c6 0xfcc13281890a8a) (w 0x1140e78525051a 0x8e404c8305046a 0x4ec006836b088e 0x19cc02440af809a))) (q (q (w 0xdac223839d0682 0x149415282fa8093 0x12429783850aa6 0x2bc04c804d0276) (w 0x170c01d800d09f6 0x6bc04c404d8142 0x13401f836b001a 0x156a024c00d0092)) (q (w 0x1492050c42d035e 0xe0c152809905f6 0x12429785190aa6 0xc42a7800d0076) (w 0xee1b6836b009a 0x13400682930115 0x36280836d0076 0x2a43ac81d90c59)))) (q (q (q (w 0xaac07c819f00a6 0x6418484af0c86 0x3400981b9062e 0x122c23582888033) (w 0xee297814308ca 0x133c00680130032 0xdb427d85190a8a 0x10c0db832a8033)) (q (w 0x1b3a024c1b90292 0x10b42ad84130672 0x3400980190132 0x156c3c285368033) (w 0x642ec842d0862 0x661b6800d0026 0x153c02484c50511 0x8dc3c3404986d6))) (q (q (w 0x15da026c18d001a 0x6643bb864900e6 0x34223804d0372 0xb1c1eb404d8ac6) (w 0x6e423e834f011e 0x340098537009a 0x6409d83770862 0x23e1db80ea809b)) (q (w 0xac404981a30af9 0x1ac0cc86dd0f8e 0x19c40e9819b09a2 0x158c00684470372) (w 0xddc0f7808f03de 0x13400680130032 0xd3c208830c80d7 0x3423e81990eee))))) (q (q (q (q (w 0x34009803d0ac6 0xec29b403d86ee 0xdac01e854f0a8a 0x13400c800d0026) (w 0x12a01dc43100d6 0xf1400686710672 0x4c01d809906ee 0xea01ec019001a)) (q (w 0x1b04017404b8132 0x6e417b82c90672 0x111c01d803d0096 0x641bb800d0026) (w 0x1e142ec40198b86 0x10c41b6855b0a6e 0x640068013085a 0xbe02b800c8033))) (q (q (w 0x34009801902f6 0x661b580190142 0x143201dc17f0bad 0xf6297846b06ba) (w 0x197c07480bd0011 0x10fa025c00d0eee 0xd0400a404d86ca 0x4c0c8801906d6)) (q (w 0x8240044015801a 0x1cbc006801303ce 0x1ddc32f804b017a 0x14ba025c00d0026) (w 0x17f43974057816e 0x23e2f0800c80d7 0x151429b803d0a31 0x12c1b5854f06da)))) (q (q (q (w 0x10e41d48196807b 0x41416a40a18032 0x1374249849f0506 0x138426c8057054a) (w 0x1564297846b0ad2 0x82c2a285190aa6 0xaec050804d080a 0x27c09a835904ca)) (q (w 0xf41b28179021e 0x8242aa800905de 0x1ac04781e705be 0xdb40068013088e) (w 0x12c00a836b0a9e 0xf604c834b0032 0x88c00480bd0519 0x4c00c86f108de))) (q (q (w 0x1e0c024404b801a 0x151428c852f08d6 0x12c1b6800d0026 0xc9c0e84049807a) (w 0x154c29782a505f6 0x4c00a80490a32 0x12c2a7836d001a 0xa5a00ac36b007a)) (q (w 0x111c0f385d305be 0x642ec81150b1a 0x540068013007a 0xbe017801586da) (w 0x54006803b0025 0x340bd80128077 0x3d2017c02f002a 0x1a3c052869f059a)))))) (q (q (q (q (q (w 0x38c2b181bb0686 0x63c0d286dd00e6 0x794163819b09a2 0x6e416887130c76) (w 0xc41b68019088e 0x4c00a836b035e 0x36017803b001a 0x4e1b984510985)) (q (w 0x19b200ac00d0ead 0x542924019801a 0xee0068448805f 0x153a01ec0b50291) (w 0x34390404987fa 0x342b8850c8097 0x17d41a38046809b 0x3e4025804d01aa))) (q (q (w 0x1552023c55b01fe 0x1ae00a852509ee 0x11e29b84cf008e 0x12605480b70091) (w 0xa62039c00d0cf5 0xa1a047c4510652 0x122c3d483e10492 0x12c292814708ca)) (q (w 0x28420a84ec8143 0x14dc09d804b0a4a 0x1ac29b4047808e 0x2023c55b008e) (w 0x616a82c50072 0xe62a283e5008d 0x12ac25085af05e5 0x4fc08081030002)))) (q (q (q (w 0xb42a782a5027a 0xe0406384ba8003 0x6a429280f700c6 0x21409481d903ce) (w 0xc4c18a832705c2 0x1634051802502ae 0x153c09d8553054a 0x202023c00d005a)) (q (w 0x1e7c02985250262 0x11c25a846d0296 0x1634051802502ae 0x137c20c40478276) (w 0xaec22181b1080a 0xb8404283530256 0x34016854f0276 0x10fc1e080f28097))) (q (q (w 0x12e4258840509a6 0x1494193804b0d32 0x15c01587570266 0x28c0ab80a90282) (w 0xf1c08980090b1a 0x153c152813b0bb2 0x4023800d005a 0x2c29b85590aa6)) (q (w 0x15a41e381130012 0x57406a85fd0aaa 0x4ec267834b0bb2 0x151400680190072) (w 0x2e030803c8003 0x2015c3270851 0xc7c21240398132 0x3417483510742))))) (q (q (q (q (w 0x11e0068676807b 0x1ed2025c15700a9 0x156053814b049a 0x12202bc3650d51) (w 0xc1c0c2406181f2 0x93c12880610aa6 0x1422030c4310276 0x11c1d4833100ae)) (q (w 0x15e174835f0236 0x18cc02b81250e05 0x1241e782e9048e 0x2b400c813b0062) (w 0x3405b854f0152 0x4a024c42f0862 0xdfc02f805b03f2 0x12ec2b48055042e))) (q (q (w 0x131c21885530aaa 0x1240a284670b42 0x54292803100c2 0xc429780990032) (w 0x9cc11e808a8027 0x1260ab81eb0096 0x154c00a81850a49 0x6409f824f04a2)) (q (w 0x14bc016854f016e 0x57a00ac0310026 0x4ec1a58049056e 0x12ec18380548093) (w 0x2dc00a80490a4a 0x4c016854f0a5e 0x1cc00c813b0062 0x85c04482148027)))) (q (q (q (w 0x52401a818b00be 0x562368487028a 0x6fa009c0130a6d 0x1261168035852a) (w 0x1c08e82c305f1 0x4c28c404b801a 0x46c102861c80ab 0xba42e784cd075e)) (q (w 0x12202bc031079e 0xa9407285010e9e 0x15642b480570a9e 0x15426785550aa6) (w 0x19ec006866d0132 0x126018852f001a 0x155400984890a31 0x4e006867b0092))) (q (q (w 0xc92024c00d0645 0x341ab4055801a 0x16e006835a80af 0x18e202fc00d029d) (w 0x343184061801a 0x206006868c80d7 0xf42044c00d077d 0x3437c40a1801a)) (q (w 0x2be00685f8814b 0x1cca038c00d00e1 0x3438140b1801a 0x30600680c0816b) (w 0x1a0a062c00d0ec9 0x3436b40c7801a 0x86006802081ab 0x42206fc00d04b1)))))))))) (q (q (w 0x341d340e3801a 0x3a6006875a81cb 0xa3a075c00d0ae1 0x3400d40ed801a) (w 0x3ce006827e8037 0x8c207ac00d089d 0x3417c40f7801a 0x40600682b481ff)) (w 0x81c00d0da5 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136352328269855),(5,1288059732145463303),(6,223),(7,15238852603523117613087),(8,14429347855),(9,1581242),(10,8782565639842110285384908540207126),(12,231),(13,118761685377159),(14,1139540461721452699),(15,1121499123834839191),(16,8486470663287348846742),(17,41210571101595367365678629146781139079),(21,139104931954777),(22,1761313),(23,46),(24,1581239),(25,1121512319182119027),(26,299612924825390815511258259481),(28,12886425631),(29,238),(30,1139547610359193714),(31,2064499),(32,886458763679773548573985464342),(33,86445095576572959662530582),(34,846779546632380530),(35,14765670605),(36,118761685827734),(37,117658415620211),(38,139102315036700),(39,14362878067),(42,118211594469526),(43,14765605018),(44,1121530462801936498),(45,14094516378),(47,87971601793174),(48,14094540954),(51,118761685926038),(53,16980222106),(55,11745353867),(56,788217906391621767),(57,241),(59,95668115996815),(60,139103389196475),(61,1035914782559297551),(62,136904366006386),(64,14765482123),(66,76472749390855507809615905),(67,1072111387911702669827462397966),(68,111063224967282),(69,86871888822305),(70,1139547609352470712),(71,36574175408371387693350918),(72,9150449853955188408377),(75,1139547605325471858),(76,2039994),(77,116010692010099),(78,7932942212246935855218),(80,1139522869333803122),(81,105563720712225),(82,119311106113690),(83,16624574865262352122691598),(85,102816283877515),(87,139102315430088),(88,65289927304997658451706002),(90,1035946125889290374),(95,1035946122064060530),(96,87421443252359),(98,14094393483),(99,118211594018951),(101,911160140858078926697694363692),(102,100615985488010),(104,126458267099283),(106,111063292403859),(109,6715326496793754263686),(111,963873134192189555),(112,963870386017198219),(113,87421711687819),(114,824246703410520199),(115,100616052662419),(116,824246703410593945),(117,139102315061402),(118,842260551761551505),(119,1139528916983570547),(120,106115422740637),(121,118210990121095),(122,788217356233130129),(123,9187446939189165613191),(127,963881381267652723),(128,76171477238713925323776114),(129,824246703410585742),(131,7084265881867237064737),(140,87421443268750),(150,9150296712868308394014),(151,1892567),(166,430849078165628917400851439638),(168,1364621477110136854),(170,8191070525740255682695),(172,1017931725500735602),(173,76473745668169972097417368),(175,86871620321313),(176,2398324453402820730905),(177,842273196547858547),(179,105563586494497),(183,118208238706833),(186,279800745413397015364444094489),(190,106115422724241),(208,12282372246),(213,1139547610090487922),(215,139102583791803),(217,120960373448863),(227,11142342363015744405542),(235,999901933895573618),(237,115462278439071),(238,1116998272919207993),(240,1080969473349263407),(241,3383655),(244,124259243548786),(250,118207768879242),(253,13208332681419566800943),(254,124258908258418),(255,475422173651522841651654525064),(257,102816350888050),(259,100067571810419),(264,279794095989347741577211330592),(268,56523849616816649693036575),(269,139102651064474),(270,93696215596118192817561625),(271,57127316186261854995341326),(272,842273747042017394),(282,136901748514951),(285,1121496924475826326),(288,14508844018487257410519054),(289,463043376060961994285355622414),(291,118761685434482),(298,103366643679391),(309,6490995052982603582574829605486622),(320,1139547609016713330),(325,376370346118227025904720535584),(326,102816619348082),(335,119311374590104),(342,128108541304966),(345,34154552733070276633559054),(352,7084369466306188484638),(361,9150666030035837517881),(363,100957481297855428346241034),(364,1139547057717338269),(365,1974487),(366,72541378640769807959801888),(370,118211057508499),(372,14430134386),(375,14161174642),(376,963886882650996851),(384,1139531665628430507),(387,10603585551),(392,767597784842121304715385258015),(395,1499200),(397,134152969150578),(407,136903762043084),(408,119311441690777),(412,136903761952921),(413,129757875617906),(416,15504007282),(417,124808731189362),(421,2064570),(422,963870386419859479),(424,139104933027954),(435,134704335839346),(442,118211057238130),(443,15436898419),(446,842273747645841542),(448,31435871654537908059422734),(453,9298276030116244635762),(454,1288055334098952214),(455,10551929449170115747865),(458,103366643605651),(459,842273746773524594),(463,1044962121505898610),(472,118761685311602),(474,1022432576684834975),(478,129755929460851),(485,864777994169081871),(491,6899902032168378056819),(492,117660294545472),(494,139104194404539),(500,130568453148416927244681254),(501,26297162157928485549760526),(502,134155586953330),(507,842274297670320242),(508,1139547061005811827),(510,118207835979890),(511,1139547610426032242),(512,846779546498056307),(519,1042382087290659613793833115686),(525,1121512317907263602),(528,139104932470898),(529,842273747041992818),(531,846779546565034098),(532,139104932790386),(537,224308694499386),(539,102816619257970),(549,234211371087118342),(550,219910647988282),(553,13872496542763753201720),(554,102816283967647),(555,31435871654542306642878486),(556,3514655),(561,824242854582960266),(562,3383583),(565,136352328237113),(566,3547423),(568,57128054056024804384047118),(573,16980353224),(575,10671579270),(584,19647110820264355939172366),(585,3547457),(586,3285347),(587,131945757810735),(596,2908499),(601,3514711),(605,126456051392551),(606,139104395927756),(607,7896026202252887867535),(608,1957934),(611,3449191),(614,1949911),(615,1523827),(617,3481969),(626,16926990828142991851642902),(627,299615645461891771489036132384),(628,11806425149670160719904),(630,86871082655759),(659,31131906138136776894832665),(662,9150620988537844391975),(670,19647258394225192691089440),(673,1035945574924869696),(692,136354877808745),(698,3383599),(700,36573843430029008950460454),(701,3481959),(703,100617260687510),(705,11142297321521979711530),(706,1139532765072941213),(707,11806425149669892284448),(712,1771099121151472033814),(717,1139543212849643722),(718,19647258394216945615552526),(720,3449143),(722,103914385932346),(723,3481903),(724,3383607),(726,11843201539279130247199),(727,3449175),(731,16926990841650492131688462),(735,1139516821147631770),(742,19647258394225192422604814),(743,118208238706835),(744,19647110820264355939139598),(746,14508844000472858901004302),(748,105563720744993),(754,19647258394225192691040270),(758,13208332681418425950255),(760,139104396001450),(766,2072817),(767,279794095952431733781381193750),(768,8855256894083166642233),(775,8855473083357954695207),(779,16926990828142991851642905),(782,12953551008),(795,26599578134303431016529942),(800,11806479192865420607517),(803,34154552733070276901994527),(809,26599578134303431016497166),(810,14508844018487257410486286),(815,12282175623),(820,10551929453568162258970),(832,36573843362462369485094944),(834,999920077314154653),(857,136904768684215),(861,87971601793166),(864,139104932790485),(865,1139516821147631786),(882,139100771664029),(888,102816619585650),(890,977399328853729337),(894,968361341193699466),(895,98416425255046),(907,34154552751084675411476494),(908,12953264273),(910,126447528566823),(919,1966224),(936,136353804386393),(953,968375087236694151),(956,1139544861982597307),(974,87421510402190),(981,11806461178467179749408),(984,10551929453569168900127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2569484,get4 s2569484 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2569484 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x212011c00d0045 0x343424085801a 0x4260068584820b 0x75a085c00d02a9) (w 0x70c03a400d801a 0x1b6036852480eb 0x1da038c0710a49 0x70c0a640778386)) (q (w 0x3d607a8524821b 0x153a037c06f0a49 0x1cc397410f805a 0x17c25f86ba8223) (w 0x1462089c02d02ae 0x1512000c0130002 0x103c24641178026 0x83c04885350b0e))) (q (q (w 0x62c29f83930026 0x13413386808123 0x11fc08c82ef0ea2 0x1d4401a404d8012) (w 0x13201ac54f0a02 0x1cbc01a806d0182 0x15a4266854f054a 0x45c11585370aa6)) (q (w 0x426784c100de 0x3d4083404d8aaa 0x1c400480bb00be 0x15542b482a5006a) (w 0x43c08b822b0aa6 0x4c0268157005a 0xd62ac800100de 0x2442c1824d0421)))) (q (q (q (w 0x122c2ba81df0316 0x8ac2a985550b0e 0x13601a84cf022e 0x2cc05c805d011d) (w 0xa9422b83810af2 0x155425d856903be 0x43c08b822b0aa6 0x156401a820f009a)) (q (w 0x2a402a40358bfa 0x78c10a85ed0546 0xb8a026c18b0b52 0xdcc05982f50952) (w 0x7ec189830f083a 0x16a42bd84b309b2 0xd2a02ec483090a 0x124c1f44035806a))) (q (q (w 0xd2036c3930b0e 0x38201ac0190132 0xf04065406f82e6 0xbf404f82f080e3) (w 0x23e1b280eb026a 0x15542a987510515 0x27e08181668123 0xe600980390a31)) (q (w 0x84193822509cd 0x3a2010c2e9048e 0x1cbc060817308fe 0x4c2a280210122) (w 0xd429780390aaa 0x15640178553099e 0x35c06180908043 0x14bc01c85590042))))) (q (q (q (q (w 0xbc0098545006a 0x27a010c0190132 0x39c004806501c6 0x40ab801301ca) (w 0x1cbc01a80210a5e 0x914000c0730132 0x861ee80008027 0x201ac2d90001)) (q (w 0x48c0004039837a 0x27e09080008133 0x2059c1150001 0x97c00040b9823e) (w 0x32e13080008177 0x206bc25d0001 0x98c00040e184e2 0x396378800081c7))) (q (q (w 0x2073c26f0001 0x94c00040e98406 0x3d612b800081d7 0x2081c0130b49) (w 0xe5c0004107876a 0x2060408000822b 0x10ca08bc0130899 0x224000411b8026)) (q (w 0x1e603c80008113 0x208ec6e50001 0xe5400040c5818a 0x4861fb8000823f) (w 0x206ac0d50001 0x1b0c00041238ef2 0x37e06f8000824b 0x2093c28d0001)))) (q (q (q (w 0x3c400040ed81da 0x4a6211800081e3 0x2095c4010001 0x6cc00040ab8156) (w 0x4ce12a80008263 0x209ac4270001 0x76c000413782c6 0x7e00f80008273)) (q (w 0x209dc3d70001 0x864000413d8486 0x50618d8000827f 0x20a1c5bf0001) (w 0x6bc0004149886e 0x53622a80008297 0x2077c0ef0001 0x414000409d813a))) (q (q (w 0x53e1be8000820b 0x20a9c3d90001 0x8840004155846a 0x58e172800082bb) (w 0x2084c1090001 0x114000400d801a 0x10e0218000808b 0x52000c17d0001)) (q (w 0xd9418040138026 0x2200ac0e10212 0x40617481590202 0x22084c0cd0f39) (w 0x99405d41598132 0x2e005844a82cb 0x14c42a487ab0ac1 0x5ae188852e82d3)))))) (q (q (q (q (q (w 0x2d20b6c5ad0509 0x81c04d8093000a 0x2d601f81430296 0x3ce07f80f30011) (w 0x5aa021c0b70085 0x14aa07fc54f0b42 0x123423384e90086 0x10e2a7851901fe)) (q (w 0x3cc0ee82dd0a89 0x15c23d804302c6 0x176401c803b0766 0xbc0da826501c2) (w 0x15e38b85448087 0x18c295854307d5 0x3ce2a78519027e 0xfc4079801100ad))) (q (q (w 0x3ac07085d90086 0x10e01781b504ca 0x15d42a780110399 0x1524169848b02da) (w 0x1474298860f02d2 0x99407085d90086 0xfe2021c1b5005e 0x35c10380d5075a)) (q (w 0x14aa021c0b50086 0xf2c2a1851507d6 0x160c03d40578a9e 0xfa03dc1df0392) (w 0x2d42a240438086 0x8ac38e82b281ab 0x99409540eb805e 0x77c075852d0b9a)))) (q (q (q (w 0x3540218063005e 0x1b2075c52f005e 0x144428f82c10316 0x2d406a80eb0a36) (w 0x38a036c555005e 0x2d403680850136 0xa82021c03f0086 0xce410d80670066)) (q (w 0x2b405b84fd0a9e 0xce295806b0152 0x85c1f8808d00ad 0x139423382250b42) (w 0x14ac0c58033071a 0x2d401785150a8e 0x153a019c06b0086 0x161c112808d0f62))) (q (q (w 0x11e42ba84590916 0xbc0ef806b0b06 0x3ec07e800a80af 0x1794120822704d2) (w 0x18c323850f08b2 0x15c03d801508f2 0xcc0ef8043036a 0x5942e6400b805e)) (q (w 0xbc0ef8063005e 0xbc019800b0976 0x127415182d68017 0x2a401b800f0092) (w 0x161c2e884910916 0x2c297401583be 0x2e01f85550a32 0x28c019c0e1011d))))) (q (q (q (q (w 0x156c01681570bb2 0x1cc05a800b085a 0xde02083148017 0x7340da82070249) (w 0x51c23485a70e3a 0x3e4017814b0022 0x3d400e4041813e 0xf342f883c30b36)) (q (w 0x151c103813e803b 0x10404f802f0aba 0xddc005803f003a 0x29c1f781fa8087) (w 0x2dc01780430316 0x3e43348467098e 0x15e01780630016 0xcc4012801b00fd))) (q (q (w 0x152400481610a0a 0x6e01781e103b2 0x14400d81df0a89 0x169c021818b0396) (w 0x153c008814708d2 0x10400e807900ae 0xbc059809f0132 0xfc00580f906ee)) (q (w 0x2e00c852f0a32 0x6e16180390779 0x2a00ec0350239 0xab43594025862e) (w 0x7c360804901ee 0x1554077813d065e 0x64012802f0022 0x1da00fc03f0016)))) (q (q (q (w 0x5410d80230106 0x6b4248864701f2 0x1dcc0c184a7044a 0x64c32f80870342) (w 0xc4004805101b2 0xbc0ef801d01a2 0x6c21e80ba802b 0x6e01c80810132)) (q (w 0x440778015062d 0x64005801f0036 0xba00ac03f0aaa 0x2c0aa814f027e) (w 0x2c00d83170aaa 0x156200fc42d0ab6 0x4fc0a7865f0122 0xc42a2802f0036))) (q (q (w 0x5400c800b0aaa 0x1cc28c803f003e 0x5605980328017 0x10b4005802d02a5) (w 0x176400a80a2803f 0xfc005802d02ae 0x14f2005c01f04f6 0x9940da80158976)) (q (w 0x77c37f811f029a 0x11c406b401f805e 0x12ec2e64023829a 0x960ef812b04ca) (w 0x4e401283b30075 0x14c0ef80230136 0x15542a2801f0f3a 0x4dc00c802f0012))))))) (q (q (q (q (q (q (w 0x77c00a401f8016 0x81c06b82650aaa 0x1409d8545036a 0x2e400c802f003e) (w 0x1bc35d40158016 0x1e7200fc0650f3a 0xbc03a8009019e 0x1cba012c00b026e)) (q (w 0x4dc00440338216 0x1d408c40358016 0x52003c00701da 0x53c0114041862e) (w 0xbc01f80110036 0x14c08440118016 0x44025814f0046 0xbc24b800b005e))) (q (q (w 0xca008c041002a 0x54005801101a6 0x40a008c00b0172 0x240038167085a) (w 0xb4017813301be 0x2e402f86bb002e 0x1cc005801102ae 0x461528036800f)) (q (w 0x2c01281770b9d 0x1a00ac031006a 0x560038015009e 0xfc01882070285) (w 0x1600a8005000e 0x1e0bb80690d75 0x1600580b90009 0xe4062834301c5)))) (q (q (q (w 0xd440d581410012 0x9940ad400b800a 0x7842e8859d044a 0x28c28c835109da) (w 0x56200ac005005e 0x2e002800b012e 0xeac02d83430195 0x5e1a884410752)) (q (w 0x384028842103fd 0x1ac0508029002e 0x14ba00bc003000a 0x56c11280630b6e) (w 0xd34017851906a2 0x1414081f70146 0xa7c02881fe8037 0x3842148421004e))) (q (q (w 0xd342a280150036 0xc00283ff007a 0xac31b40038016 0xc170801701f2) (w 0xd342a280150016 0xffc0d5803d0a9e 0xe00280a30a32 0xf40aa80dd024d)) (q (w 0x2e0028019001a 0x10a4001829f0979 0x1400583ff007a 0x46c00785188007) (w 0x122c01781df000a 0x10d401785450b0e 0x1554051800303ba 0x149c2a3400b8bfa))))) (q (q (q (q (w 0x3e27e85150a56 0x560ef80630ba1 0x12440da80f90251 0x1428c80630c8e) (w 0x87a00bc02f03be 0x4b4093804500c6 0xbc0ef8017044a 0x28c2a28555000a)) (q (w 0xe340548126802f 0x5a00dc005005e 0xe001800b00e6 0x2e2aa834d0029) (w 0x83426980710675 0x167423481b50382 0x14031838d0caa 0x180401781df06f2))) (q (q (w 0x146401785450016 0x1cc051812f069a 0x2c2a24015882e 0xe6c1cf400b8146) (w 0x5e1a0838b053a 0x5c17080630ca5 0x540ee87510016 0x1464001802f0146)) (q (w 0x14097834d0a9e 0x18c25d82b28017 0xbc005800f0a32 0x1642007c5550146) (w 0x91a00ac02f0976 0x1400a80a90dea 0x562aa802f03be 0x5e27c82290a21)))) (q (q (q (w 0x2c0078545002a 0x12ec272400f8146 0x3a011c52f002b 0x8c017400f80e6) (w 0x4428140238a32 0x16bc2d0802f0452 0xe34233852f098e 0xd340118017005e)) (q (w 0x28c2a2800f0a9e 0x2cc286400b8016 0x19041428265026a 0x1400d84650916) (w 0x7340da815c801f 0x484022818904f2 0x3a00bc02f000a 0x11a42d38017044a))) (q (q (w 0xbc2ad80630036 0x2c05185450a32 0x33409340038006 0x39400180ab000a) (w 0xff406286fc8017 0x3e05c82e9013a 0x35c071805308e1 0xa00bc02f0f3a)) (q (w 0x71a00dc005001e 0x14bc25d822902a2 0xbc0a681b50a02 0x14ba011c5450006) (w 0x24c08985010bfe 0xbc2a2802303ee 0x155405480030172 0x14040ba852e8047)))))) (q (q (q (q (q (w 0xbc0ef801703ee 0x2e402f81570a9e 0xc2a280230aaa 0xe039801b0032) (w 0x154c10e82a500b9 0x1401785010ab2 0x140058002802f 0x2e073861c8007)) (q (w 0xfb200dc6170a3d 0x52c01081230746 0x114c00d85068047 0x6e0c5804d09b2) (w 0x6c11281f10521 0x6042a98023080a 0x45c24a83730016 0x10d4017801d05d2))) (q (q (w 0xf4039855501ce 0x1401083d30296 0xc018852f0006 0xdd41d781e88017) (w 0x91c1d880b101b6 0x1417480030062 0x764013807e8037 0x43400481cb018e)) (q (w 0x51423485a7060e 0x1404017818b015a 0xb3c07c809f0a32 0xccc19780a5008e) (w 0xba406285530036 0xec03985550032 0xc018852f000a 0x132c2b4837e8037)))) (q (q (q (w 0x62c00280ad0026 0x4041b88501005e 0xc417480c50aa6 0x1cc2aa80190016) (w 0x146400d80050006 0x2e00180310a5e 0x16bc26380110aa5 0xbc1c784670b42)) (q (w 0x146429785010a9e 0xc018800b069a 0x14007800b8032 0x5341b38130801f) (w 0xecc03e805906d2 0x1cba008c3af057e 0x106c0558009000e 0x2e400881390112))) (q (q (w 0x1cc01d800b01e2 0xc018814b000a 0x8b400b4007801e 0x153c00c85010ab2) (w 0x14bc003800f0ea2 0x57a003c0030062 0xc003808b0002 0x25408381fc8003)) (q (w 0x2e4089805f01d2 0xc4003800102ae 0x7d2000c0050006 0xcdc1748247018a) (w 0x1752001c0050002 0x12ec183855503be 0x1e01785190a8a 0x153c00380b70a31))))) (q (q (q (q (w 0x14bc00c8003000f 0x2e1b181048007 0x8ec0a4800d08c5 0x3e002800101ca) (w 0xe00780730005 0x31400081f5048d 0x51a007c00505d2 0x124c236826b060e)) (q (w 0x15415185ed0996 0x40400483710192 0x2c03080af01f2 0x3c1988335057e) (w 0x155405f80c50aa6 0xc000800505d2 0x640038019005e 0x11ac00a40078a5e))) (q (q (w 0xb6c2a7802f016e 0x146400c8003000e 0x197c00440038a5e 0x140018149001a) (w 0x131c01b40038002 0x1cc2aa40078b5e 0x11d42d080068017 0x43c18382a50396)) (q (w 0x43c05b81df005e 0x154c2a284bb0a5e 0x2c01780030032 0x2f423140078a32) (w 0x15fc08a400b8002 0x3940ae80390016 0xc2ec8007000a 0x11fc00f80088007)))) (q (w 0xc0b9816e800f 0x30407680070002 0x1cc39780030002 0x1c0618126800f) (w 0x1c6400080050006 0x1110002 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h39 h40 h48 h59 h61 h84 h90 h95 h103 h109 h112 h117 h123 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have good : Claims4 f s2569484 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1277,(R (R Z2961 u123 123) u125 125),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z404 u104 104),Z1623,Z3575,(R Z404 u104 104)⟩,⟨Z630,(R u98 Z2157 98),(R (R Z3931 u48 48) u112 112),Z630⟩,⟨(R Z825 u112 112),(R (R Z2619 u55 55) u59 59),(R Z825 u112 112),(R Z825 u112 112)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1392 u95 95) u123 123),Z3111,(R u65 Z130 65)⟩,⟨Z498,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3683,Z498⟩,⟨(R u109 Z663 109),(R Z2219 u123 123),Z3980,(R u109 Z663 109)⟩,⟨(R u84 (R u82 Z997 82) 84),(R u84 Z2693 84),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨(R u65 Z232 65),Z1439,(R (R Z3225 u125 125) u128 128),(R u65 Z232 65)⟩,⟨Z543,(R u109 Z1887 109),Z3773,Z543⟩,⟨Z729,(R u109 Z2303 109),Z4064,Z729⟩,⟨(R u18 Z1081 18),Z2753,(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩,⟨⟨(R u39 Z318 39),(R Z1498 u125 125),Z3445,(R u39 Z318 39)⟩,⟨Z562,Z2064,Z3864,Z562⟩,⟨Z783,(R u109 Z2363 109),Z4163,Z783⟩,⟨Z1192,(R (R Z2909 u104 104) u128 128),Z1192,Z1192⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1286 u81 81) u90 90),Z2994,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u1 Z423 1),(R (R Z1631 u31 31) u64 64),Z3613,(R u1 Z423 1)⟩,⟨Z646,(R u98 Z2163 98),Z3939,Z646⟩,⟨Z917,(R Z2642 u123 123),Z917,Z917⟩⟩,⟨⟨Z174,Z1400,(R (R Z3120 u123 123) u128 128),Z174⟩,⟨Z512,Z1782,Z3704,Z512⟩,⟨Z702,Z2226,Z4034,Z702⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u117 Z2732 117),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨Z275,(R u61 Z1456 61),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z275⟩,⟨Z547,(R u98 Z1937 98),Z3789,Z547⟩,⟨(R (R Z749 u31 31) u47 47),(R u109 Z2311 109),Z4075,(R (R Z749 u31 31) u47 47)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2793,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z331,Z1514,Z3464,Z331⟩,⟨Z590,(R u109 Z2102 109),Z3872,Z590⟩,⟨Z791,(R Z2381 u112 112),Z791,Z791⟩,⟨(R u84 Z1215 84),(R u61 Z2917 61),(R u84 Z1215 84),(R u84 Z1215 84)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1363 u31 31) u59 59),(R (R Z3015 u90 90) u114 114),(R u65 Z116 65)⟩,⟨(R u65 Z443 65),(R (R Z1654 u95 95) u128 128),Z3618,(R u65 Z443 65)⟩,⟨Z652,(R (R Z2193 u47 47) u59 59),Z3964,Z652⟩,⟨(R u84 Z950 84),Z2647,(R u84 Z950 84),(R u84 Z950 84)⟩⟩,⟨⟨(R u84 Z186 84),(R u84 Z1425 84),(R u63 (R u61 Z3137 61) 63),(R u84 Z186 84)⟩,⟨Z522,(R u98 Z1827 98),Z3721,Z522⟩,⟨Z718,Z2253,Z4046,Z718⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u117 Z2739 117),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u61 Z1467 61),Z3327,(R (R Z298 u66 66) u86 86)⟩,⟨Z554,(R u98 Z1950 98),Z3826,Z554⟩,⟨(R Z774 u95 95),(R u109 Z2320 109),Z4120,(R Z774 u95 95)⟩,⟨(R Z1177 u95 95),(R u127 Z2841 127),(R Z1177 u95 95),(R Z1177 u95 95)⟩⟩,⟨⟨Z343,Z1536,Z3496,Z343⟩,⟨Z612,(R Z2114 u97 97),Z3901,Z612⟩,⟨Z806,Z2488,Z806,Z806⟩,⟨(R u84 Z1225 84),(R u61 Z2931 61),(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1370,(R (R Z3092 u59 59) u64 64),(R u65 Z126 65)⟩,⟨(R u65 Z450 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3641,(R u65 Z450 65)⟩,⟨(R u109 Z657 109),Z2198,(R (R Z3972 u48 48) u112 112),(R u109 Z657 109)⟩,⟨Z960,Z2679,Z960,Z960⟩⟩,⟨⟨(R u1 Z212 1),(R u84 Z1429 84),Z3221,(R u1 Z212 1)⟩,⟨Z532,(R Z1850 u104 104),Z3756,Z532⟩,⟨Z722,Z2265,Z4059,Z722⟩,⟨(R u117 Z1064 117),(R (R u117 Z2748 117) u125 125),(R u117 Z1064 117),(R u117 Z1064 117)⟩⟩,⟨⟨(R u39 Z310 39),Z1490,Z3337,(R u39 Z310 39)⟩,⟨Z558,(R u40 (R u39 Z2015 39) 40),Z3858,Z558⟩,⟨Z778,(R (R u109 Z2327 109) u125 125),(R (R Z4139 u48 48) u112 112),Z778⟩,⟨Z1182,Z2859,Z1182,Z1182⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z1552 u86 86) u90 90),Z3542,(R Z351 u103 103)⟩,⟨Z618,(R u98 Z2148 98),Z3919,Z618⟩,⟨Z814,Z2594,Z814,Z814⟩,⟨Z1247,Z2948,Z1247,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1280,(R (R Z2964 u123 123) u125 125),(R u65 Z24 65)⟩,⟨(R Z405 u104 104),(R (R Z1628 u31 31) u64 64),Z3577,(R Z405 u104 104)⟩,⟨Z632,(R u98 Z2158 98),Z3934,Z632⟩,⟨(R Z826 u112 112),(R (R Z2620 u55 55) u59 59),(R Z826 u112 112),(R Z826 u112 112)⟩⟩,⟨⟨Z139,(R (R Z1393 u95 95) u123 123),Z3117,Z139⟩,⟨(R (R Z509 u66 66) u90 90),Z1746,Z3684,(R (R Z509 u66 66) u90 90)⟩,⟨(R u109 Z664 109),(R Z2221 u123 123),Z4019,(R u109 Z664 109)⟩,⟨(R u84 (R u82 Z998 82) 84),(R u117 Z2727 117),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨(R u65 Z233 65),(R u84 Z1440 84),(R (R Z3226 u125 125) u128 128),(R u65 Z233 65)⟩,⟨Z544,(R u117 (R u109 Z1898 109) 117),Z3774,Z544⟩,⟨(R Z746 u47 47),(R u109 Z2306 109),Z4068,(R Z746 u47 47)⟩,⟨Z1129,(R u117 Z2781 117),Z1129,Z1129⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z1499 u95 95) u125 125),Z3449,(R u39 Z320 39)⟩,⟨Z564,(R (R Z2089 u33 33) u45 45),Z3866,Z564⟩,⟨Z785,(R u109 Z2364 109),Z4166,Z785⟩,⟨Z1202,(R (R Z2910 u104 104) u128 128),Z1202,Z1202⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1290 18),Z2997,Z88⟩,⟨(R u1 Z424 1),Z1644,Z3614,(R u1 Z424 1)⟩,⟨Z647,Z2170,Z3940,Z647⟩,⟨Z935,Z2643,Z935,Z935⟩⟩,⟨⟨(R u84 Z175 84),Z1401,(R (R Z3122 u123 123) u128 128),(R u84 Z175 84)⟩,⟨Z513,(R (R Z1794 u97 97) u103 103),Z3706,Z513⟩,⟨Z703,Z2233,Z4035,Z703⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u117 Z2733 117),(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨Z282,(R u61 Z1457 61),Z3317,Z282⟩,⟨Z548,(R u98 Z1938 98),Z3792,Z548⟩,⟨(R (R Z750 u31 31) u47 47),(R u109 Z2313 109),Z4076,(R (R Z750 u31 31) u47 47)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2805 u86 86) u114 114),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z332,Z1516,Z3465,Z332⟩,⟨Z595,(R u109 Z2103 109),Z3881,Z595⟩,⟨Z794,(R u127 (R u109 Z2420 109) 127),Z794,Z794⟩,⟨Z1216,(R u61 Z2918 61),Z1216,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1364 u31 31) u59 59),(R (R Z3016 u90 90) u114 114),(R u65 Z117 65)⟩,⟨(R u65 Z446 65),(R (R Z1655 u95 95) u128 128),Z3619,(R u65 Z446 65)⟩,⟨(R u109 Z653 109),(R (R Z2195 u47 47) u59 59),Z3965,(R u109 Z653 109)⟩,⟨(R u84 Z951 84),Z2652,(R u84 Z951 84),(R u84 Z951 84)⟩⟩,⟨⟨(R u84 Z187 84),Z1426,(R u61 (R (R Z3149 u45 45) u53 53) 61),(R u84 Z187 84)⟩,⟨Z528,(R u98 Z1828 98),Z3722,Z528⟩,⟨Z719,Z2257,Z4048,Z719⟩,⟨(R u84 Z1021 84),(R u117 Z2742 117),(R u84 Z1021 84),(R u84 Z1021 84)⟩⟩,⟨⟨Z300,Z1478,Z3328,Z300⟩,⟨Z555,(R Z1955 u104 104),Z3829,Z555⟩,⟨(R Z775 u95 95),(R (R u109 Z2323 109) u125 125),(R (R Z4135 u48 48) u112 112),(R Z775 u95 95)⟩,⟨(R Z1179 u95 95),(R u127 (R u117 Z2843 117) 127),(R Z1179 u95 95),(R Z1179 u95 95)⟩⟩,⟨⟨(R Z348 u103 103),Z1542,Z3536,(R Z348 u103 103)⟩,⟨Z613,(R u34 Z2119 34),Z3903,Z613⟩,⟨Z808,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z808,Z808⟩,⟨(R u84 Z1226 84),Z2932,(R u84 Z1226 84),(R u84 Z1226 84)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1381,(R (R Z3093 u59 59) u64 64),(R u65 Z127 65)⟩,⟨(R u65 Z452 65),(R u98 Z1735 98),Z3665,(R u65 Z452 65)⟩,⟨Z658,Z2200,Z3975,Z658⟩,⟨Z961,(R u84 Z2680 84),Z961,Z961⟩⟩,⟨⟨(R u65 Z221 65),Z1430,Z3222,(R u65 Z221 65)⟩,⟨Z539,Z1852,Z3763,Z539⟩,⟨Z724,Z2269,Z4061,Z724⟩,⟨(R u117 Z1065 117),(R (R u117 Z2750 117) u125 125),(R u117 Z1065 117),(R u117 Z1065 117)⟩⟩,⟨⟨Z314,(R (R Z1495 u95 95) u125 125),Z3339,Z314⟩,⟨Z559,(R u40 (R u39 Z2017 39) 40),Z3860,Z559⟩,⟨Z779,(R (R u109 Z2328 109) u125 125),(R (R Z4140 u48 48) u112 112),Z779⟩,⟨Z1184,(R (R Z2881 u55 55) u64 64),Z1184,Z1184⟩⟩,⟨⟨Z393,Z1606,Z3543,Z393⟩,⟨Z619,(R u98 Z2151 98),Z3923,Z619⟩,⟨Z815,Z2604,Z815,Z815⟩,⟨(R Z1260 u17 17),Z2958,(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1282 u81 81) u90 90),Z2965,(R u65 Z25 65)⟩,⟨(R u1 Z411 1),(R (R Z1629 u31 31) u64 64),Z3578,(R u1 Z411 1)⟩,⟨(R Z643 u45 45),(R u98 Z2160 98),Z3936,(R Z643 u45 45)⟩,⟨(R Z827 u112 112),Z2636,(R Z827 u112 112),(R Z827 u112 112)⟩⟩,⟨⟨Z172,Z1394,(R (R Z3118 u123 123) u128 128),Z172⟩,⟨(R (R Z510 u66 66) u90 90),(R u39 Z1763 39),Z3686,(R (R Z510 u66 66) u90 90)⟩,⟨Z665,(R Z2222 u123 123),(R (R Z4025 u48 48) u112 112),Z665⟩,⟨(R u84 (R u82 Z999 82) 84),(R u117 Z2729 117),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨(R u65 Z237 65),Z1447,(R (R Z3227 u125 125) u128 128),(R u65 Z237 65)⟩,⟨Z545,(R u40 (R u34 Z1906 34) 40),Z3784,Z545⟩,⟨(R (R Z747 u31 31) u47 47),(R u109 Z2307 109),(R (R Z4070 u48 48) u112 112),(R (R Z747 u31 31) u47 47)⟩,⟨Z1135,(R u117 Z2782 117),Z1135,Z1135⟩⟩,⟨⟨Z328,Z1500,Z3460,Z328⟩,⟨Z565,(R u109 Z2091 109),Z3868,Z565⟩,⟨Z788,(R u109 Z2365 109),Z788,Z788⟩,⟨(R u84 Z1213 84),(R (R Z2911 u104 104) u128 128),(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1299 18),Z3003,(R u1 Z89 1)⟩,⟨(R u65 Z440 65),Z1646,Z3616,(R u65 Z440 65)⟩,⟨(R u109 Z648 109),Z2185,(R (R Z3952 u48 48) u112 112),(R u109 Z648 109)⟩,⟨(R u84 Z948 84),(R Z2645 u123 123),(R u84 Z948 84),(R u84 Z948 84)⟩⟩,⟨⟨(R u84 Z184 84),Z1404,(R u63 (R u61 Z3125 61) 63),(R u84 Z184 84)⟩,⟨Z518,(R (R Z1795 u97 97) u103 103),Z3716,Z518⟩,⟨Z705,(R Z2249 u48 48),Z4039,Z705⟩,⟨(R u84 (R u82 Z1010 82) 84),(R u117 Z2736 117),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨Z288,(R u61 Z1465 61),Z3321,Z288⟩,⟨Z550,(R u98 Z1948 98),Z3800,Z550⟩,⟨Z757,(R u109 Z2315 109),Z4077,Z757⟩,⟨(R (R Z1155 u31 31) u55 55),(R u127 (R u117 Z2834 117) 127),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z334,Z1529,Z3467,Z334⟩,⟨Z598,Z2106,Z3897,Z598⟩,⟨Z804,(R u127 (R u109 Z2424 109) 127),Z804,Z804⟩,⟨Z1217,(R u61 Z2919 61),Z1217,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1366 u31 31) u59 59),(R (R Z3017 u90 90) u114 114),(R u65 Z118 65)⟩,⟨(R u65 Z447 65),(R (R Z1656 u95 95) u128 128),Z3620,(R u65 Z447 65)⟩,⟨(R u109 Z654 109),(R (R Z2196 u47 47) u59 59),Z3966,(R u109 Z654 109)⟩,⟨(R u84 Z952 84),(R (R Z2671 u20 20) u50 50),(R u84 Z952 84),(R u84 Z952 84)⟩⟩,⟨⟨(R u1 Z205 1),Z1427,Z3177,(R u1 Z205 1)⟩,⟨Z529,(R u98 Z1839 98),Z3724,Z529⟩,⟨Z720,Z2258,Z4050,Z720⟩,⟨Z1023,(R u117 Z2745 117),Z1023,Z1023⟩⟩,⟨⟨Z308,Z1479,Z3333,Z308⟩,⟨Z556,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3830,Z556⟩,⟨(R Z776 u95 95),(R (R u109 Z2325 109) u125 125),(R (R Z4137 u48 48) u112 112),(R Z776 u95 95)⟩,⟨(R Z1180 u95 95),(R u127 (R u117 Z2847 117) 127),(R Z1180 u95 95),(R Z1180 u95 95)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z1547 u86 86) u90 90),Z3539,(R Z349 u103 103)⟩,⟨Z615,(R u34 Z2125 34),(R (R Z3909 u48 48) u112 112),Z615⟩,⟨Z809,(R u117 Z2525 117),Z809,Z809⟩,⟨(R u84 Z1227 84),Z2946,(R u84 Z1227 84),(R u84 Z1227 84)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1389 u95 95) u123 123),(R (R Z3094 u59 59) u64 64),(R u65 Z128 65)⟩,⟨Z455,(R u98 Z1736 98),Z3670,Z455⟩,⟨(R u109 Z659 109),Z2203,Z3977,(R u109 Z659 109)⟩,⟨Z962,(R u84 Z2682 84),Z962,Z962⟩⟩,⟨⟨(R u65 Z225 65),(R u84 Z1437 84),Z3223,(R u65 Z225 65)⟩,⟨Z541,(R (R (R Z1877 u33 33) u45 45) u53 53),Z3765,Z541⟩,⟨Z725,(R Z2271 u112 112),Z4062,Z725⟩,⟨(R u117 Z1069 117),(R (R u117 Z2751 117) u125 125),(R u117 Z1069 117),(R u117 Z1069 117)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z1496 u95 95) u125 125),Z3341,(R u39 Z316 39)⟩,⟨Z560,(R u40 (R u39 Z2018 39) 40),Z3861,Z560⟩,⟨Z780,(R u109 Z2361 109),Z4154,Z780⟩,⟨Z1190,(R (R Z2906 u104 104) u128 128),Z1190,Z1190⟩⟩,⟨⟨(R Z401 u104 104),Z1617,Z3560,(R Z401 u104 104)⟩,⟨Z620,(R u98 Z2152 98),Z3925,Z620⟩,⟨Z817,(R (R Z2615 u55 55) u59 59),Z817,Z817⟩,⟨Z1273,(R (R Z2959 u123 123) u125 125),Z1273,Z1273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1285 u81 81) u90 90),Z2992,(R u65 Z28 65)⟩,⟨(R u1 Z417 1),(R (R Z1630 u31 31) u64 64),Z3579,(R u1 Z417 1)⟩,⟨Z645,(R u98 Z2161 98),Z3938,Z645⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R Z2641 u123 123),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩⟩,⟨⟨(R u84 Z173 84),Z1395,(R (R Z3119 u123 123) u128 128),(R u84 Z173 84)⟩,⟨(R (R Z511 u66 66) u90 90),Z1781,Z3688,(R (R Z511 u66 66) u90 90)⟩,⟨Z677,Z2223,Z4030,Z677⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u117 Z2730 117),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨(R u65 Z239 65),(R u61 Z1454 61),(R u127 Z3260 127),(R u65 Z239 65)⟩,⟨Z546,(R u98 Z1936 98),Z3787,Z546⟩,⟨(R (R Z748 u31 31) u47 47),(R u109 Z2309 109),Z4073,(R (R Z748 u31 31) u47 47)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u117 Z2787 117),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z329,Z1503,Z3463,Z329⟩,⟨Z588,(R u109 Z2096 109),Z3870,Z588⟩,⟨Z789,Z2375,Z789,Z789⟩,⟨(R u84 Z1214 84),Z2912,(R u84 Z1214 84),(R u84 Z1214 84)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1341,(R (R Z3013 u90 90) u114 114),(R u1 Z102 1)⟩,⟨(R u65 Z441 65),Z1649,Z3617,(R u65 Z441 65)⟩,⟨(R u109 Z651 109),(R (R Z2191 u47 47) u59 59),Z3955,(R u109 Z651 109)⟩,⟨(R u84 Z949 84),(R Z2646 u123 123),(R u84 Z949 84),(R u84 Z949 84)⟩⟩,⟨⟨Z185,Z1413,(R u63 (R u61 Z3128 61) 63),Z185⟩,⟨Z519,(R u40 (R u34 Z1811 34) 40),Z3719,Z519⟩,⟨Z709,Z2252,(R (R Z4041 u48 48) u112 112),Z709⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u117 Z2738 117),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u61 Z1466 61),Z3325,(R (R Z296 u66 66) u86 86)⟩,⟨Z551,(R u98 Z1949 98),Z3823,Z551⟩,⟨(R Z773 u95 95),(R u109 Z2317 109),(R (R Z4115 u48 48) u112 112),(R Z773 u95 95)⟩,⟨(R Z1176 u95 95),(R u127 Z2837 127),(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨Z340,Z1530,Z3488,Z340⟩,⟨Z604,(R u109 Z2109 109),Z3900,Z604⟩,⟨Z805,(R u127 Z2427 127),Z805,Z805⟩,⟨Z1218,(R u61 Z2930 61),Z1218,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1367 u31 31) u59 59),Z3071,(R u65 Z125 65)⟩,⟨(R u65 Z449 65),(R (R Z1657 u95 95) u128 128),Z3633,(R u65 Z449 65)⟩,⟨Z656,Z2197,Z3970,Z656⟩,⟨(R u84 Z953 84),Z2678,(R u84 Z953 84),(R u84 Z953 84)⟩⟩,⟨⟨(R u1 Z211 1),(R u84 Z1428 84),Z3220,(R u1 Z211 1)⟩,⟨Z531,(R u98 Z1840 98),Z3726,Z531⟩,⟨Z721,Z2259,(R (R Z4056 u48 48) u112 112),Z721⟩,⟨Z1063,(R (R u117 Z2747 117) u125 125),Z1063,Z1063⟩⟩,⟨⟨(R u39 Z309 39),Z1481,Z3335,(R u39 Z309 39)⟩,⟨Z557,(R u40 (R u39 Z2014 39) 40),Z3854,Z557⟩,⟨Z777,(R (R u109 Z2326 109) u125 125),(R (R Z4138 u48 48) u112 112),Z777⟩,⟨(R Z1181 u95 95),(R u127 Z2850 127),(R Z1181 u95 95),(R Z1181 u95 95)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z1548 u86 86) u90 90),Z3540,(R Z350 u103 103)⟩,⟨Z616,(R u98 Z2145 98),Z3914,Z616⟩,⟨Z811,(R (R (R Z2538 u81 81) u97 97) u114 114),Z811,Z811⟩,⟨Z1235,Z2947,Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1390 u95 95) u123 123),(R (R Z3096 u59 59) u64 64),(R u65 Z129 65)⟩,⟨Z486,(R u98 Z1739 98),Z3680,Z486⟩,⟨(R u109 Z660 109),(R Z2217 u123 123),Z3979,(R u109 Z660 109)⟩,⟨Z963,(R u84 Z2691 84),Z963,Z963⟩⟩,⟨⟨(R u65 Z231 65),(R u84 Z1438 84),(R (R Z3224 u125 125) u128 128),(R u65 Z231 65)⟩,⟨Z542,(R u117 (R u109 Z1886 109) 117),Z3771,Z542⟩,⟨Z726,(R Z2275 u112 112),Z4063,Z726⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R u117 Z2752 117) u125 125),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨Z317,(R (R Z1497 u95 95) u125 125),Z3439,Z317⟩,⟨Z561,(R u40 (R u39 Z2021 39) 40),Z3863,Z561⟩,⟨Z782,(R u109 Z2362 109),Z4156,Z782⟩,⟨Z1191,(R Z2907 u128 128),Z1191,Z1191⟩⟩,⟨⟨(R Z402 u104 104),Z1620,Z3572,(R Z402 u104 104)⟩,⟨Z621,(R u98 Z2154 98),Z3929,Z621⟩,⟨Z820,(R (R Z2616 u55 55) u59 59),Z820,Z820⟩,⟨Z1274,(R (R Z2960 u123 123) u125 125),Z1274,Z1274⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
