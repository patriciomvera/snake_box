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
private def s2576197 : Store4 := (node (node (node (node (node (lf 155659) (lf 12282355879) (lf 999917328870719638) (lf 3293509)) (node (lf 3154239495) (lf 63225610002451) (lf 1612345848116297766) (lf 1179683)) (node (lf 100615582834823) (lf 103366643826858) (lf 134706483716275) (lf 16643981347)) (node (lf 121506840682651) (lf 14564270279) (lf 3449251) (lf 16912449637))) (node (node (lf 2617434119) (lf 1908913) (lf 1117012018962530504) (lf 3539287)) (node (lf 792721505079378060) (lf 7852171285) (lf 136904835915977) (lf 95667712540696)) (node (lf 84628054252200188107210772) (lf 106115557187741) (lf 139104664576213) (lf 13087719478)) (node (lf 1288047087694594070) (lf 15906480269) (lf 3408159) (lf 1288047087694594070))) (node (node (lf 10268844169) (lf 7315267629) (lf 120960373571738) (lf 3457383)) (node (lf 10403111059) (lf 1515577) (lf 130857723248842) (lf 102265050841116)) (node (lf 7969822190145161576584) (lf 869298094524989600) (lf 136905574121656) (lf 136351925076026)) (node (lf 35736342749213) (lf 16309182611) (lf 3359023) (lf 35736342749213))) (node (node (lf 13624270987) (lf 35737416622125) (lf 1826975) (lf 3449251)) (node (lf 47830836387863) (lf 12953526425) (lf 1958063) (lf 10603749406)) (node (lf 10537361547) (lf 1679555) (lf 139104127525053) (lf 1966275)) (node (lf 106113677893777) (lf 16443482325) (lf 3522871) (lf 106113677893777)))) (node (node (node (lf 1597575) (lf 15503646887) (lf 5973401625) (lf 3359055)) (node (lf 87420906365063) (lf 133602945163411) (lf 128108608643239) (lf 12886081600)) (node (lf 118208171532435) (lf 1548349) (lf 134156727894194) (lf 105564793733166)) (node (lf 103914386186381) (lf 14564270217) (lf 3383707) (lf 138553901154406))) (node (node (lf 13355786375) (lf 1400875) (lf 14967087307) (lf 3375457)) (node (lf 1812111379) (lf 31339772698647) (lf 16175145161) (lf 10201096216)) (node (lf 119307280507029) (lf 105565801365660) (lf 138554908754132) (lf 16107618358)) (node (lf 88521357615247) (lf 183623408467982) (lf 3522847) (lf 88521357615247))) (node (node (lf 1006739467) (lf 11142049619144025096206) (lf 6241820701) (lf 3309929)) (node (lf 14161240211) (lf 66524816023607) (lf 130857051963562) (lf 117658213859356)) (node (lf 17044376608779) (lf 106115221553312) (lf 1024059) (lf 117660629778496)) (node (lf 4362346527) (lf 6241820755) (lf 3506479) (lf 4362346527))) (node (node (lf 1155085) (lf 106114751783057) (lf 193520221224992) (lf 3187075)) (node (lf 47832446984211) (lf 1531963) (lf 1085498367919587504) (lf 126454441230366)) (node (lf 102815008776331) (lf 1745101) (lf 139104060407996) (lf 16644595832)) (node (lf 864779649745649808) (lf 1761367) (lf 3277117) (lf 864779649745649808)))) (node (node (node (lf 106662426919046) (lf 127005338427527) (lf 8120901657) (lf 3539279)) (node (lf 96217938911367) (lf 133053122240658) (lf 1071984270166769830) (lf 1179749)) (node (lf 118209782210711) (lf 33539064438813) (lf 68727597867123) (lf 126455514972206)) (node (lf 6936696433977169445004) (lf 1679563) (lf 3424537) (lf 136355683172466))) (node (node (lf 11208417415) (lf 102816082649227) (lf 14832722075) (lf 3539297)) (node (lf 5570224147) (lf 1396146124410372118) (lf 16040960171) (lf 16107372568)) (node (lf 119307280507017) (lf 1581121) (lf 1693419988130267224) (lf 105565599039546)) (node (lf 720663361889681550) (lf 12470512450370236071954) (lf 3260709) (lf 720663361889681550))) (node (node (lf 2885902347) (lf 1360112928808026126) (lf 14832803997) (lf 3285391)) (node (lf 86321931657363) (lf 66524816023577) (lf 16175177933) (lf 133051376877596)) (node (lf 10404224881745549475850) (lf 680003) (lf 8389566557) (lf 133053792796736)) (node (lf 88521357631641) (lf 7852433429) (lf 3309875) (lf 88521357631641))) (node (node (lf 112159850864778) (lf 16174817457) (lf 133056343859394) (lf 3342715)) (node (lf 47832446984199) (lf 3959840811) (lf 132506990739632) (lf 138549069316126)) (node (lf 12550627467) (lf 6912794631) (lf 3162371) (lf 126458199326806)) (node (lf 417827) (lf 1540279456911376406) (lf 3440961) (lf 417827)))) (node (node (node (lf 4764803079) (lf 1368201) (lf 119311441666201) (lf 3359063)) (node (lf 97317584773261) (lf 4094107701) (lf 197920146923620) (lf 16644178040)) (node (lf 7896026205551489900690) (lf 35738221912093) (lf 112434528969722038816768052) (lf 138550143057966)) (node (lf 8117414155484147122316) (lf 15906480331) (lf 3244315) (lf 8117414155484147122316))) (node (node (lf 84122371432583) (lf 102266259726474) (lf 14161633435) (lf 3342691)) (node (lf 82814444134824463330082835) (lf 101167352135846) (lf 16040878283) (lf 86871887822876)) (node (lf 6789122479188201341064) (lf 1441187618913386528) (lf 1693419987324829752) (lf 12483076154)) (node (lf 999887088878010510) (lf 14295916691) (lf 3309863) (lf 999887088878010510))) (node (node (lf 11476770955) (lf 1071953480082866318) (lf 139103053717661) (lf 3342709)) (node (lf 116558702772373) (lf 136902151184567) (lf 1974511) (lf 95668115193886)) (node (lf 10671595675) (lf 1728707) (lf 14020088509751603462204) (lf 14362894422)) (node (lf 106113677910169) (lf 14295916693) (lf 3408183) (lf 106113677910169))) (node (node (lf 2080497675) (lf 1466419) (lf 958565) (lf 3383707)) (node (lf 118207768879251) (lf 103916399648939) (lf 64329148424243) (lf 12885426211)) (node (lf 51131384569883) (lf 127007083520135) (lf 3285391) (lf 138552827412566)) (node (lf 30239724199943) (lf 122610110881943) (lf 3547567) (lf 30239724199943))))) (node (node (node (node (lf 9518817198302440800262) (lf 11745419399) (lf 1777753) (lf 3342661)) (node (lf 3154370575) (lf 92487031319405306755432466) (lf 1612345848116068390) (lf 11678122030)) (node (lf 118207768879239) (lf 103366643826842) (lf 134706483585203) (lf 16912449571)) (node (lf 86322065875085) (lf 15638012103) (lf 3482023) (lf 16108011622))) (node (node (lf 4764917767) (lf 1908921) (lf 977398781112287384) (lf 3244381)) (node (lf 792721505079378056) (lf 93091568025198314593337364) (lf 16712016103) (lf 100065759117336)) (node (lf 84628054252200188107210760) (lf 139101174472891) (lf 139104933028053) (lf 117659958689846)) (node (lf 1288047087694594062) (lf 1062970472097464460) (lf 3440927) (lf 1288047087694594062))) (node (node (lf 110511187435657) (lf 90673421238059478307651596) (lf 122059885199514) (lf 3506535)) (node (lf 12013723795) (lf 35737953558581) (lf 130857723248810) (lf 105563585773596)) (node (lf 7969822190145161560200) (lf 106115490054320) (lf 136905573990584) (lf 138550948364346)) (node (lf 2214846493) (lf 8929188018558074372242) (lf 3408175) (lf 2214846493))) (node (node (lf 11476885643) (lf 12953460911) (lf 14967038111) (lf 3473785)) (node (lf 47832447000599) (lf 16711688377) (lf 16040911023) (lf 13087522846)) (node (lf 12550643867) (lf 1745091) (lf 139104597410012) (lf 16241279043)) (node (lf 106113677861009) (lf 14832803989) (lf 3178809) (lf 106113677861009)))) (node (node (node (lf 1204363) (lf 15503515783) (lf 66526426882073) (lf 3440975)) (node (lf 96216999387271) (lf 133603213598867) (lf 1071984270166999238) (lf 1179715)) (node (lf 118209782145171) (lf 35738222026805) (lf 134156727763122) (lf 11677491246)) (node (lf 103914654638229) (lf 1044953874296258696) (lf 3391763) (lf 16242311282))) (node (node (lf 10134610055) (lf 32438747504683) (lf 14967087259) (lf 3440993)) (node (lf 3422724115) (lf 1396146674501828646) (lf 16712016073) (lf 13087473688)) (node (lf 88520954929289) (lf 138551351550138) (lf 138555110105300) (lf 133053121708086)) (node (lf 122606352326811) (lf 1728595) (lf 3178789) (lf 122606352326811))) (node (node (lf 2885787659) (lf 1360113478899417126) (lf 8389369885) (lf 3342697)) (node (lf 14161436819) (lf 66524279136281) (lf 1941613) (lf 10469810204)) (node (lf 32437673631771) (lf 1597507) (lf 942139) (lf 12885729344)) (node (lf 2214830105) (lf 7852433491) (lf 3522863) (lf 2214830105))) (node (node (lf 86321394720907) (lf 132504104607919) (lf 1859683) (lf 3219847)) (node (lf 30238650327047) (lf 4094124083) (lf 1085498367919587504) (lf 16107421726)) (node (lf 10671579275) (lf 116561924391106) (lf 1139544861982818492) (lf 16912449603)) (node (lf 864779649611399312) (lf 48934106587159) (lf 3350935) (lf 864779649611399312)))) (node (node (node (lf 1105927) (lf 127005875298439) (lf 136903762043093) (lf 3162451)) (node (lf 711647915559436422) (lf 133053390676114) (lf 1071983720075411622) (lf 15436218470)) (node (lf 118209782145159) (lf 68723570860061) (lf 66528306159701) (lf 16107552814)) (node (lf 8117288054694580748428) (lf 13758980235) (lf 3490073) (lf 138554706460786))) (node (node (lf 13355901063) (lf 12550791339) (lf 14967005387) (lf 3162467)) (node (lf 3422773267) (lf 101717107957927) (lf 15906660555) (lf 133051108442136)) (node (lf 119309428007063) (lf 35738222010417) (lf 1693419988130267192) (lf 12482797626)) (node (lf 8191075032088930599054) (lf 14430150867) (lf 3309861) (lf 8191075032088930599054))) (node (node (lf 5033385995) (lf 96218744414351) (lf 16980353229) (lf 3482023)) (node (lf 117108525703317) (lf 11511308765289750364184) (lf 16980484301) (lf 136349911810076)) (node (lf 87421711769747) (lf 811075) (lf 8389566525) (lf 136352327729216)) (node (lf 88521357631633) (lf 14564368595) (lf 3326259) (lf 88521357631633))) (node (node (lf 112160656171146) (lf 16174686353) (lf 827491) (lf 3375485)) (node (lf 84023517438318590189256710) (lf 3959840795) (lf 1990771) (lf 11677319203)) (node (lf 6862900449933387776138) (lf 12027736550504384708614) (lf 3187075) (lf 16107880534)) (node (lf 811043) (lf 1540278906820018198) (lf 3473729) (lf 811043)))) (node (node (node (lf 1543626759) (lf 1908903) (lf 136903762043033) (lf 3424599)) (node (lf 6493974569610265067656) (lf 7852204085) (lf 136905372803303) (lf 16912613500)) (node (lf 7896026202252887867526) (lf 68723839311917) (lf 112434676543674628493180980) (lf 102266795671606)) (node (lf 1302559) (lf 13758980237) (lf 3326235) (lf 1302559))) (node (node (lf 9731907719) (lf 3288703019) (lf 122060556353738) (lf 3359079)) (node (lf 10403094675) (lf 101167352135830) (lf 16040878251) (lf 10469269532)) (node (lf 7969714099905612644488) (lf 1441187618644951072) (lf 136905641238745) (lf 126456320278586)) (node (lf 999886538786652302) (lf 16309215443) (lf 3162411) (lf 999886538786652302))) (node (node (lf 13624254603) (lf 1071953480082833550) (lf 139103053652125) (lf 3252619)) (node (lf 1237015) (lf 12416639129) (lf 16175194343) (lf 100066161770526)) (node (lf 102814874558611) (lf 1859779) (lf 139104664527069) (lf 15435874371)) (node (lf 106113677910161) (lf 14832836821) (lf 3424567) (lf 106113677910161))) (node (node (lf 3154239499) (lf 32439284441139) (lf 1892455) (lf 10201727000)) (node (lf 87421443301511) (lf 103916399648923) (lf 7718330419) (lf 14362001443)) (node (lf 51131384569877) (lf 127008023044231) (lf 3293443) (lf 1966181)) (node (lf 56628540203047) (lf 999917878962176198) (lf 3178821) (lf 56628540203047))))) (node (node (node (node (lf 1138823) (lf 15503581351) (lf 5973401685) (lf 3342663)) (node (lf 87420906365067) (lf 102816619585683) (lf 1612345298024710182) (lf 12214992950)) (node (lf 118209782161559) (lf 103366643761306) (lf 133605898215603) (lf 100067235512366)) (node (lf 103914386186389) (lf 13490512009) (lf 3514795) (lf 133056342933606))) (node (node (lf 10134560903) (lf 1908873) (lf 1117012018828214424) (lf 3293533)) (node (lf 792721505079361672) (lf 1499191) (lf 136905372803273) (lf 102264782405656)) (node (lf 84122774184073) (lf 139100906021021) (lf 138555110105330) (lf 12214640694)) (node (lf 1288047087694561294) (lf 614471) (lf 3473695) (lf 1288047087694561294))) (node (node (lf 13490135177) (lf 1433647) (lf 1810525) (lf 3539303)) (node (lf 14161207443) (lf 66524279136309) (lf 130857723052202) (lf 10469531676)) (node (lf 1269787) (lf 106115490054304) (lf 136904768684216) (lf 12885450816)) (node (lf 35736342749209) (lf 1744981) (lf 3440943) (lf 35736342749209))) (node (node (lf 13624369291) (lf 11879702673) (lf 761945) (lf 3506553)) (node (lf 30238650327059) (lf 136902151184537) (lf 132507057856689) (lf 117658348077086)) (node (lf 102815008776339) (lf 1679561) (lf 139104597409980) (lf 16241942642)) (node (lf 725166411895472272) (lf 16443416725) (lf 3211577) (lf 725166411895472272)))) (node (node (node (lf 1597579) (lf 100617059360903) (lf 8120901717) (lf 3457359)) (node (lf 96217938927759) (lf 102266796662930) (lf 1071984270166999206) (lf 1597584)) (node (lf 100615985488007) (lf 35738222026781) (lf 133605831098546) (lf 13087653934)) (node (lf 121508719763613) (lf 1663051) (lf 3162391) (lf 16644964472))) (node (node (lf 11208351879) (lf 32438747488267) (lf 14832787659) (lf 3490145)) (node (lf 1812127763) (lf 1396146674501828630) (lf 16040960227) (lf 117657945423896)) (node (lf 119307817394327) (lf 138551150198940) (lf 2039929) (lf 136351656640566)) (node (lf 122606352326807) (lf 63227757764691) (lf 3195173) (lf 122606352326807))) (node (node (lf 1812062219) (lf 1360113478899417102) (lf 1567320846287667228) (lf 3244397)) (node (lf 7748434236364146507923) (lf 35737953542169) (lf 200118431940652) (lf 126454307012636)) (node (lf 32437673615379) (lf 581699) (lf 207816020082746) (lf 126456722931776)) (node (lf 4362346525) (lf 7852499029) (lf 3162419) (lf 4362346525))) (node (node (lf 112710479093899) (lf 132503030849681) (lf 13060808269526108487714) (lf 3277179)) (node (lf 47830836371463) (lf 4094124075) (lf 132507124990128) (lf 133051511095326)) (node (lf 12550660251) (lf 1630279) (lf 1958111) (lf 16913031292)) (node (lf 319523) (lf 1540279456911474758) (lf 3375425) (lf 319523)))) (node (node (node (lf 1006706695) (lf 1450151) (lf 119311441764505) (lf 3293523)) (node (lf 783705509597364358) (lf 3825639475) (lf 1908841) (lf 1966224)) (node (lf 6715326495144419672198) (lf 35738221977629) (lf 68727597867093) (lf 133052584837166)) (node (lf 8117414157133615939732) (lf 1663115) (lf 3522841) (lf 138555109113976))) (node (node (lf 13356032135) (lf 11745452171) (lf 14967005339) (lf 3260771)) (node (lf 5570256915) (lf 101717107957911) (lf 15906660523) (lf 136349643374616)) (node (lf 119307817394325) (lf 1441187618913452080) (lf 1693419988130136120) (lf 13087752250)) (node (lf 999887088878043286) (lf 133605092925651) (lf 3326245) (lf 999887088878043286))) (node (node (lf 9597722763) (lf 792729753094504590) (lf 14832738461) (lf 3277173)) (node (lf 116558434312338) (lf 12953526455) (lf 139104396091597) (lf 138548935098396)) (node (lf 87421711769739) (lf 1630403) (lf 8389369917) (lf 138551351017536)) (node (lf 106113677910173) (lf 14832804051) (lf 3375413) (lf 106113677910173))) (node (node (lf 1171471) (lf 132504104607889) (lf 860261) (lf 3391869)) (node (lf 87421443301523) (lf 3959775259) (lf 7852679251) (lf 12214255651)) (node (lf 1286173) (lf 127008023060679) (lf 3227907) (lf 133055269191766)) (node (lf 1315106070263595042) (lf 122610110882003) (lf 3506497) (lf 1315106070263595042)))) (node (node (node (lf 2617368583) (lf 1515697) (lf 136903762026649) (lf 3473751)) (node (lf 720655664502898824) (lf 4094074901) (lf 132506789404873) (lf 85772107743256)) (node (lf 7896026205551422750854) (lf 68723839311901) (lf 139104933028083) (lf 105565330604086)) (node (lf 17044242358287) (lf 15906611405) (lf 3391773) (lf 17044242358287))) (node (node (lf 110510650499207) (lf 4094009387) (lf 122060556353690) (lf 3408231)) (node (lf 12013707411) (lf 101167352037526) (lf 16040681643) (lf 95667980976156)) (node (lf 7969822190145161576596) (lf 106115557171361) (lf 136904835801273) (lf 16107651130)) (node (lf 1318945) (lf 14430134419) (lf 3309867) (lf 1318945))) (node (node (lf 10403045515) (lf 1071952929991475342) (lf 1135028616360984732) (lf 3375481)) (node (lf 17044108140563) (lf 16711622839) (lf 16175194287) (lf 102265185058846)) (node (lf 10537361555) (lf 178127595274306) (lf 139104664527037) (lf 15436636262)) (node (lf 88521223381137) (lf 16443449557) (lf 3473719) (lf 88521223381137))) (node (node (lf 25840603750407) (lf 32439284424723) (lf 57731273252903) (lf 10470162460)) (node (lf 100615985504407) (lf 103916399583387) (lf 7718199347) (lf 1966115)) (node (lf 85837127663781805736280076) (lf 963880284776317062) (lf 3326211) (lf 16241279077)) (node (lf 10846928735012479320070) (lf 999917878962176150) (lf 3195205) (lf 10846928735012479320070))))) (node (node (node (node (lf 1204359) (lf 12282290311) (lf 8120901719) (lf 3342667)) (node (lf 96216999387275) (lf 133603213631667) (lf 128108608643271) (lf 12483428410)) (node (lf 100615985488019) (lf 102816283967642) (lf 134156727894226) (lf 102266258800686)) (node (lf 121506572230805) (lf 15638143177) (lf 3547567) (lf 136354877866086))) (node (node (lf 11208302727) (lf 1044936280432230536) (lf 14967087315) (lf 3318163)) (node (lf 1204243) (lf 31339772796951) (lf 16712081641) (lf 105563317338136)) (node (lf 101715094462613) (lf 139101174472861) (lf 136355885498580) (lf 126456051843126)) (node (lf 1288046537603203086) (lf 581647) (lf 3490079) (lf 1288046537603203086))) (node (node (lf 1138699) (lf 26941189316623) (lf 8389369941) (lf 3211625)) (node (lf 12013756563) (lf 35737953558553) (lf 129757540335786) (lf 13087506460)) (node (lf 17044376608787) (lf 106115489988768) (lf 1024115) (lf 13087801408)) (node (lf 2214846489) (lf 5973385299) (lf 3457327) (lf 2214846489))) (node (node (lf 13624500363) (lf 16174686383) (lf 729121) (lf 3539321)) (node (lf 47830836371475) (lf 16711622809) (lf 132507124990184) (lf 10604027934)) (node (lf 10671579283) (lf 1745097) (lf 139104597278908) (lf 16643981379)) (node (lf 864779649745649816) (lf 9003002018649834406036) (lf 3391803) (lf 864779649745649816)))) (node (node (node (lf 1597587) (lf 127005875364007) (lf 5973385241) (lf 3490127)) (node (lf 96217938911371) (lf 133053390700723) (lf 8781695141208057757862) (lf 14362476630)) (node (lf 118208171532423) (lf 68723839311931) (lf 2007157) (lf 117659421818926)) (node (lf 103914386137229) (lf 181424452288522) (lf 3293463) (lf 16913399932))) (node (node (lf 13355835527) (lf 10994520700901422022666) (lf 14832787611) (lf 3514795)) (node (lf 3422740499) (lf 1396146674501730326) (lf 16040960203) (lf 126454038577176)) (node (lf 101715094462601) (lf 138551351550108) (lf 66528306077753) (lf 138550679928886)) (node (lf 122606218043535) (lf 12470512451469814947906) (lf 3227941) (lf 122606218043535))) (node (node (lf 2885804043) (lf 1360113478899384334) (lf 16980353237) (lf 3309933)) (node (lf 29139004497941) (lf 66524816023605) (lf 16980517101) (lf 16107405340)) (node (lf 32437673615371) (lf 614467) (lf 2072701) (lf 16107700288)) (node (lf 4362346521) (lf 6241820693) (lf 3277107) (lf 4362346521))) (node (node (lf 112710479126669) (lf 12953460881) (lf 16309346531) (lf 3309947)) (node (lf 47832447049751) (lf 4094124059) (lf 132507124957360) (lf 136350046027806)) (node (lf 12550627475) (lf 6912925767) (lf 1949918) (lf 14362124374)) (node (lf 352291) (lf 1540279456911474710) (lf 3408193) (lf 352291)))) (node (node (node (lf 2617319431) (lf 1515687) (lf 136903762043081) (lf 3342675)) (node (lf 783713206178758790) (lf 7852171315) (lf 197919140266084) (lf 16241524850)) (node (lf 7895918115861830975622) (lf 68723839311925) (lf 68727597867061) (lf 136351119769646)) (node (lf 8117414157133615939724) (lf 14832738507) (lf 3162395) (lf 8117414157133615939724))) (node (node (lf 7305658333200028598407) (lf 12550758539) (lf 14966939803) (lf 3309923)) (node (lf 5570453523) (lf 100617327796375) (lf 15906463915) (lf 138548666662936)) (node (lf 119307280490633) (lf 1441187618913452064) (lf 13872496542763149099064) (lf 117660227125306)) (node (lf 999887088878043278) (lf 16309199059) (lf 3162407) (lf 999887088878043278))) (node (node (lf 10403029131) (lf 1071953480082866342) (lf 16980353181) (lf 3309941)) (node (lf 116558702747794) (lf 106115288719513) (lf 138554573168844) (lf 10603487262)) (node (lf 102815008792731) (lf 1663171) (lf 68727329235005) (lf 14362001475)) (node (lf 88521357598865) (lf 16443416787) (lf 3359031) (lf 88521357598865))) (node (node (lf 25840603750411) (lf 1080969475564880016) (lf 893029) (lf 3416479)) (node (lf 100615582834835) (lf 11584825526706189451290) (lf 7852679219) (lf 12482723875)) (node (lf 33537051025429) (lf 118210990497927) (lf 3260675) (lf 136353804124246)) (node (lf 1368103) (lf 119311441748119) (lf 3522881) (lf 1368103)))) (node (node (node (lf 4764852231) (lf 1450121) (lf 136903761928345) (lf 3490135)) (node (lf 792713258540826760) (lf 7852236853) (lf 16175145191) (lf 86871619387416)) (node (lf 1253401) (lf 95509714816837451367415836) (lf 136905641320661) (lf 12214362166)) (node (lf 10551681742394114621454) (lf 14832738445) (lf 3359007) (lf 10551681742394114621454))) (node (node (lf 10268778631) (lf 4094042157) (lf 122060556288154) (lf 3424615)) (node (lf 14161191059) (lf 100617260679318) (lf 15235375275) (lf 100066027552796)) (node (lf 7969822186296669536392) (lf 106115557105825) (lf 136905574121688) (lf 133053390143546)) (node (lf 18144022470681) (lf 133605092909203) (lf 3375405) (lf 18144022470681))) (node (node (lf 11476787339) (lf 1450033) (lf 1827031) (lf 3424633)) (node (lf 30238650343447) (lf 136901614297241) (lf 1958119) (lf 105563719991326)) (node (lf 102814874558603) (lf 1646787) (lf 139104664395965) (lf 1966147)) (node (lf 106113677893785) (lf 14564368533) (lf 3506487) (lf 106113677893785))) (node (node (lf 2080497671) (lf 63225878470707) (lf 1612345848116297798) (lf 10604380190)) (node (lf 118208171548823) (lf 102816351084699) (lf 134706483716307) (lf 16241279011)) (node (lf 103914654638235) (lf 1035937878814244998) (lf 3350935) (lf 16643981413)) (node (lf 10847144912192639614982) (lf 999917878962077846) (lf 3227973) (lf 10847144912192639614982))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ea3cbc3bb07f5 0x19e42cf463b8cf2 0x6843cdc5ed0f33 0x1e7e33085c48f3b) (w 0x1ac23d0c6790bd9 0x198a3d1c78d0822 0x1e9632085330b06 0x168a2fbc5870bed)) (q (w 0x17d23d3c63f0cc2 0x1ea62d3833b0b0a 0x197a3d5c1450605 0x1ebe2f887ad8cc2) (w 0x199a3d8c33b0a66 0x1ece2d485350b0e 0xdaa3dac46f0915 0x19e42e047b78832))) (q (q (w 0x1eee330862a8f73 0x1e64314465f8cbe 0x19723dfc1a50f7b 0x19e431447c18cf2) (w 0x1f1631d865c8f87 0x7d430086270b65 0x160c32047c786ba 0x1f2610b82ba8c83)) (q (w 0x1e842e047cb857e 0x1f063e085d68f43 0xd5c3e6c35b0981 0x1f4616082ba8f9f) (w 0x68c2d4c5870b51 0x1f56119825c8fa7 0x5143ebc2290609 0x167c2e081a3049a)))) (q (q (q (w 0x83415e459f8b12 0x13fc26047d98202 0x171c32985a48fb7 0x1f7e18686ce8fbb) (w 0x1f8636c82330db9 0x1ca23f1c10307fd 0x423f2c7830412 0x19a42e647e78516)) (q (w 0x1fa608881ba8b9b 0x68a3f5c2c90555 0x1fbe12887ed8fba 0x1eaa3f8c2ed05de) (w 0xcdc0d187ab8612 0x16242c185ed0b4a 0x6922c4c5c10b8e 0x139a2e0c1c701be))) (q (q (w 0x106c2a247f3899e 0x1fde28e850a8feb 0x6923fcc4cf0981 0x1d0a3fdc3390f36) (w 0x1cc23fec7550642 0x1ff63fe8327064a 0x23c3ffc7590021 0x18b6317862c9003)) (q (w 0x194c30648038bea 0x194e13883488c1b 0x1724307c62f0c1d 0x201e2c085da900b) (w 0x20260ae81610021 0x20222f3c6770bcd 0x42405c1630e6a 0x1d1c008480d8eda))))) (q (q (q (q (w 0x204639a8010901f 0x95a20ac4150f6d 0x160c2e347b7841e 0x17ce2f9824f1027) (w 0x2056006800f02e5 0x205e0b3816b0021 0x20661ab83590875 0x14d240dc6790bad)) (q (w 0x206c2f6481d8f5e 0x177a410c2af103f 0x169c15788238b0a 0x209e330861a904b) (w 0x20ae1f888298b46 0x1974416c6790c31 0x20c640385a2905f 0x20ce2d388230561))) (q (q (w 0x4241ac0c10239 0x161c2e548378e42 0x172e413860a8b0f 0x1d2439182c90eed) (w 0x20e6229836a8c17 0x20ee39184070e59 0x19d241ec82d0c51 0x16142d346758cee)) (q (w 0x179433585ac8b0b 0x15e42e745a783ea 0xd722bcc5b10506 0x15fc2da45e58bf6) (w 0x3d40da457f83ea 0x150a41fc1650b6b 0x5c418248418a3a 0x211610d85449087)))) (q (q (q (w 0xc02423c3230605 0xce2424c30300c6 0x5b40dd484b9006 0x213e1198256909b) (w 0x21461aa83590801 0x130a429c2330989 0x59c0da485588de 0x182633c860890af)) (q (w 0x1e3a42cc40307e1 0x14fa42dc7890936 0x18342d2485d8a3a 0x1dcc24d877090bf) (w 0x218e26a84ec90c3 0x1b922edc79f0bb5 0x186c2d283f1034a 0x17142e385810b06))) (q (q (w 0x160e41581a48b03 0x1b722e3c20f04b9 0x151c2a486ed050e 0xc3436a479f8de2) (w 0xc3439f4865861e 0xd6c24948678da2 0x1ea40d2486986aa 0x169e2d382d290d7)) (q (w 0x42436c70d0021 0x61c06b486f90a2 0x64a05dc0bb07c6 0x8c412c418788aa) (w 0x93c3ee81a490e3 0x21d610d84ee90e7 0x80443bc26304b5 0x3dc14282ba90f3)))))) (q (q (q (q (q (w 0x21f61c384ee90f7 0x21fe38784070e2d 0x14e4440c49509dd 0x16402f809a9107) (w 0x221e0e881b4910b 0x13b4375488981fe 0xe2e111838a9117 0x15c2446c5db04a1)) (q (w 0xc2d5888f8cd2 0x1254299489183ea 0x144e28985349127 0x1dca44ac4110a69) (w 0x1444377489789de 0x226e12f84ec9133 0x1bc244ec3df01ad 0x1e8419c48999132))) (q (q (w 0x15c4001489f849a 0x1f0429c45718ae6 0xb2435a4573855e 0xb2438448a1858e) (w 0x5b421e48a38e0a 0x1f5e18487d6914b 0x2252453c2cb0a69 0x7ec24248958596)) (q (w 0x17c03084c89153 0x22b626784c29157 0x159a457c50f0ac5 0x158a458c50f0612) (w 0xb2436f48b3899e 0x20e62278838916b 0xef422148b78876 0xf7429348b982de)))) (q (q (q (w 0xcdc40f82ac9177 0x22fe2178304917b 0x2306222850f0acd 0x962461c16f0879) (w 0x76435648c5842a 0x231e152860b0596 0x139a464c3d70785 0x7ec15548cb893a)) (q (w 0x233e12f84ee919b 0x110a468c3e10ad1 0x184a469c35706b2 0x23562fd86138cd2) (w 0x14e246bc49508fd 0xc8c2b348d9892a 0x2376277874e91b7 0x110a46fc2cb0ea5))) (q (q (w 0x198431f48e18776 0xc4e18986c28c7f 0x238e01880350801 0x13b2472c3db06d5) (w 0x92a473c4e70442 0x102c29a48e98bb6 0x23b613c830691d7 0x23be29f82230a85)) (q (w 0x1f2a478c8130499 0x23ce08381b5018e 0xab247ac6ab0021 0x223c2fd48f7900e) (w 0x14aa447c35d0006 0x8741a248f98abe 0x2140db48fb868e 0x23fe14382be91fb))))) (q (q (q (q (w 0x158a480c287060d 0x12ac29f490387ba 0x241e1c0837c920b 0xff2425c84b08d1) (w 0xe4421f49098776 0x10543f1490b88a6 0x24361f085068fc7 0x11a2487c3b7087a)) (q (w 0xe041fe49118812 0x15e40fa49138802 0x245614b84f70af3 0x245e2a583bb0f15) (w 0x215248cc39f013d 0x20a41f7485589be 0x1ef4234491b8342 0x110c1cb843c923b))) (q (q (w 0x31c17d8172923f 0x248e07081a09243 0x141a492c2870a19 0x20c40d2492788de) (w 0xc7419b4929855a 0x24b628185269257 0xc1a40ec81d066d 0x5b4221892f897e)) (q (w 0x24ce13884e89263 0x15b449ac49b09dd 0x24e60ef8344926f 0xcec29c825f1101) (w 0x52c0d0493b85a2 0x384204882a927b 0x231412e493f9246 0x250626984c0918b)))) (q (q (q (w 0x6da4a1c1d70371 0xe54264494582b2 0x2526237856d128f 0x252428682370519) (w 0x187a4a4c00b08de 0x252e15688239046 0xab24a6c3090609 0x20c4156494f84f2)) (q (w 0xab24a9c1a112a3 0x11fc24a85410582 0x187c31785df0c86 0x9e4382895587e2) (w 0x107407186a092af 0x104c387836f12ae 0x142c23588ef0806 0x1c44382851f0a0e))) (q (q (w 0x186c3dd846892af 0x3bc35e83f10386 0x1114228836f10fe 0x1184220870f0db2) (w 0x2524388895708be 0x20a40d247bb8e0a 0x104c477495987de 0x38c4aa495b8a3e)) (q (w 0x23bc201841d0d42 0x1c4428f850b04f2 0x20ac0d049558e0a 0x1b644afc0ef12bb) (w 0x1af24b0c14502d6 0x71c0e586d902aa 0x70c40486bc92c7 0x5ac36c49658e1a))))))) (q (q (q (q (q (q (w 0x21fc4b0896592ca 0x1c3c1b789550e1e 0x1324235870508be 0x1c442b687bb00c6) (w 0x8dc48047bb9292 0x255624f848c9293 0x141c29084d70412 0x25862b6836908de)) (q (w 0x2724b3c26f0691 0x152438c496980d6 0x25b6220844f12d7 0x70c35e496f8e0e) (w 0x1eec4a4896e92e3 0x25d6193834492e7 0x258c40b893f0db1 0x147c477841d0d42))) (q (q (w 0x1c441b781450e1a 0x7f4242481792c2 0xfb430f862f0c86 0x17ac2dc86170762) (w 0xc2bd857d0c4e 0x1bcc38580ed01ce 0x51402386d912ba 0x21fc0b5870f06de)) (q (w 0x11ac15283c509e6 0x1c442b680630992 0x25cc40b896512c2 0xe543dd845f0e1e) (w 0x143425a83068de7 0x1eee386896f0fce 0x5bc40bc5490e0d 0x31c28585210e32)))) (q (q (q (w 0x1c3437980110f76 0x14343f388168f77 0x12cc28385210e32 0x1bce37987bb0e1a) (w 0x1a0c38482d912cd 0x24fa3ddc1bd039e 0x118422086d9028a 0x255c387836f0f76)) (q (w 0x23bc20e83db0d42 0x1eee388851f12b6 0x40410382db0579 0x71c4abc6a1102f) (w 0x2586190893892b7 0xd724b1c20711fd 0xb5419746038c06 0xc1c29082b902c6))) (q (q (w 0x12d428580310602 0x258e492828712c6 0x255a4b2c52112d5 0x1b644b68145127e) (w 0x258c4ad84610e0e 0xdbc38284610db2 0x25c40d049578e1e 0x11a24adc14502c6)) (q (w 0x258e222845112e2 0xb8449cc3271271 0x152435087090e32 0x1c1c0b981c70392) (w 0x11040a2895b0342 0x198431485a312c6 0xfc430c861b0cf2 0x255c23086d901de))))) (q (q (q (q (w 0xdbc003800510fe 0x1bcc3dd845f0e1e 0x2594383461b8e22 0x1af23ddc507124a) (w 0x1564451844b0642 0x19e432e86730a6a 0xc141f883090c32 0x1eec382828d01de)) (q (w 0x1c3c36c836f10fe 0x1c6422f843708c2 0x143c28f85210e2e 0x12cc25b85070a1a) (w 0x1c26587110c36 0x82c4aa46198de6 0xd4246461b89ae 0x141c290861a8ce7))) (q (q (w 0x18641b4846f0cf3 0x132230cc56d0de6 0x1f0c2eb46f388d6 0x1eee15684690baf) (w 0x141c256c4ad0add 0x187e317861e8f87 0xd224aac2370fcd 0x1ef40d0495785c2)) (q (w 0x2596257856e92c7 0x25ae31885f71255 0xff22f0c5f90bc1 0x1f0a4b6c3fb0066) (w 0x259430c843b07c2 0x9c41a146198c32 0x25be2f082b08f87 0x25c64b6837f07f5)))) (q (q (q (w 0x1c4a4b9c40308d1 0x18644bbc36b09a2 0x3bc0d046198e1a 0x18641db897692f3) (w 0x19a42fd46198e1a 0xaf22fdc35d0c66 0x9d44ab4977843a 0x71c38486830d42)) (q (w 0xfba350c1bd0392 0x15ba4bdc62b104e 0x85c2a2497d89be 0x12324bfc4a3091a) (w 0xd724c0c4a30412 0xd41be45ff8bfe 0x158a4c1c48b091a 0x12ec28649858a3a))) (q (q (w 0x1806300835c930f 0x141a4c4c3910875 0x70c234498b8a56 0x263e24c847e931b) (w 0x139a4c8c4d90add 0xd724c9c4d9094e 0x239a46ac3b111aa 0x1864389899589b2)) (q (w 0x1c2413a8682932f 0x139a4cdc1c91333 0x10ea4cec47f092a 0x5c4221499f87b6) (w 0x268e07782ac9343 0x11a24d2c44f0ac5 0xc84181496b92d6 0x8e24d4c157134f)))))) (q (q (q (q (q (w 0xe441b549ab85f2 0x26be24d84e6935b 0x26c60da805d0371 0x20724d9c145060d) (w 0xc415c49b585a2 0xd6c23849b78576 0x26e605e80d688e3 0xf0a1bec35506f9)) (q (w 0xd541bf43c386b2 0x238622f88e086ff 0x241a464c3591191 0xf8447c490786aa) (w 0x125e23a849691f3 0xdca28dc4790a35 0xd3c1c74373869a 0x8be0f7822e871f))) (q (q (w 0x146224cc4750931 0x7c4141451988f2 0x7f60f681fc8507 0xec2266c4770999) (w 0xd441d743b186a2 0x7b60f681fe875f 0x1dda0f9c1f308d9 0x11e448a41ff918e)) (q (w 0x15ee2bd800288db 0xa2bec57d0005 0x15dc00145758aea 0x2e62c580b88007) (w 0x7d22bbc5ab03e9 0x16bc0fa458b8b5a 0x16b62d881f48b57 0x90a0fac5b303e9)))) (q (q (q (w 0x175415142438b7e 0xd762fe835c8547 0x15322d7c66d0a99 0x19c42a645b18cde) (w 0x167633b859c8a9b 0x164205cc6770171 0x18bc2c945918cc2 0x16562fc85948b27)) (q (w 0x16322d9c6690c65 0x19a42cb458d8cd2 0x16de33485b68b2f 0x162a2ddc6690b75) (w 0x19ac1ae458b8cd6 0x15d632d857486bb 0x17fa2d5c65b0b55 0x194431a45bf8cb6))) (q (q (w 0xe32880028bab 0x163a2d6c6510b59 0x189c30a458f8c4e 0x17f631386248bf3) (w 0x18022bdc6270af5 0x17ac2cd45ff8c4e 0x174e2f585d28b37 0x7ca2bec5eb0af9)) (q (w 0x24b20f9c47306a6 0xd6c008447387ae 0x180637180108bd7 0x4230ac75d0021) (w 0x1d8400846258eca 0x18be36380108c4f 0x42319c7690021 0x7c423646358d1a))))) (q (q (q (q (w 0x19460e3893e88db 0xcda32dc3910981 0xac08d4661861a 0x19ae06287ca8cd3) (w 0xfba336c57b0ba1 0x14e2337c535105e 0xea2338c5a30f5a 0xf5448646778b96)) (q (w 0x14241eb850c8d8f 0xea442f81a2905f 0x243626d856e918f 0x69407680e70af9) (w 0x24b618d857e922b 0x14e249fc57d0c71 0x97c24a833b0f5e 0xfba3d7c4ed09ce))) (q (q (w 0xc2440e49bb8756 0xae24dec5690a1e 0x38448d49bf842a 0x19be071866e9383) (w 0x424e1c0e307dd 0xb2c33749c5805a 0xcdc45885348cdf 0x20b42fb865d138f)) (q (w 0x17fc32749c98c42 0x2240dc464f899a 0x304032886c9397 0xff44b6843b087a) (w 0x14d24e7c3b3139b 0x24ea27cc2ad09f2 0x168c3cc87ad0bda 0x274e160892a93a3)))) (q (q (q (w 0x10fa4eac1450341 0x158a4ebc38d028a 0x32c33549d98a46 0x276e01784008cd7) (w 0x212a4eec5270ac5 0xf6c48149df839a 0x27860e783369207 0x13324f1c327068d)) (q (w 0x127424544cd8c9a 0x1a8635086d88c9b 0x139a4f2c275068d 0x3fc1ff49e78706) (w 0x27ae2fc863693d3 0x13ba3dac4df0f69 0x11bc4c549ed84ea 0x27c623784c093df))) (q (q (w 0xa6c28d49f389be 0xed4283429b8a72 0xa6c29843b58a42 0x27d610482bc8537) (w 0xec20fec1fd0909 0x27de1f683f10162 0x27e630c849d0f69 0xdac24f89e70f69)) (q (w 0x158c4f885210722 0x27ee26d870d099e 0x14c24fec37910d9 0x7841a349ff892e) (w 0x1a8623086a09403 0x1132501c4b30881 0x196a502c5bf0c46 0xf744e7465b89a2)))))))) (q (q (q (q (q (q (q (w 0x117c26788b313ba 0x281e13a8348939f 0xe6c04e4a0983c2 0x1fce26c87f29417) (w 0x273622f83bb1399 0x265a506c49d0fe5 0x1a0a507c7b5093a 0x6f402c805f013a)) (q (w 0xe141bc846910da 0x132441386190c56 0xf0421683ed13e2 0x28461b6846f0756) (w 0x284e470816108b9 0x200e19b880308d1 0x27be4f78367132d 0x284a50ac45f0add))) (q (q (w 0x265c1ca836506ce 0x285e02385709427 0x10fa50cc16111c1 0x28760b88a1b872a) (w 0x110250fc9910e25 0x4fa510c171072a 0x133c4734a239372 0x1c6450f856d0e26)) (q (w 0xfba512c7150a8e 0x8dc4fe4a2789ea 0x11bc4f884c90c32 0x27f44cb4a2989be) (w 0xf043838a29072a 0x27ec38c89ef0a92 0xd9426b49fb941e 0x27f626f89f10c32)))) (q (q (q (w 0x27ee51289fb0e25 0x28444f889f913f9 0x21fc38789ef085a 0x12324f7c44509be) (w 0x15ba4fcc4930706 0x141c2ad89f10852 0x1c4a4fec46f09be 0x27bc4fe8a11141e)) (q (w 0x1c3c26f89fb088a 0x6824f7ca2510fe 0x27224fdc0db0b52 0x27f638488a30392) (w 0xfc2507c3230609 0x28a60d28a11874e 0x157c1814a2b905a 0x25ec2344a2d8a16))) (q (q (w 0x1c4c25487f292f7 0x1c64518c997145f 0x14aa519c7070a92 0x142c4cb8367145e) (w 0x28be5128a33050e 0x262c23584b31339 0x15a251ac99706ce 0x28e61918a37899e)) (q (w 0x11043898a3513fa 0x18742d4864112b6 0x1c1407783f10c42 0x15b423086d9145e) (w 0x21fc38b8a33143e 0x27bc388836f144a 0x58c181495b8e1e 0x142c22e88f913fb))))) (q (q (q (q (w 0x265c143836506ce 0x28be38c85490e0e 0x26644efc30d13bd 0x136426784ed04be) (w 0x235e46b87f29333 0x11a424a899b09dd 0x1904315846b08fe 0xd9c30e88271316)) (q (w 0x1c14077899707e2 0x111443f870f145e 0x1c1407783f09337 0x28b43148287105a) (w 0x26640e1870708d2 0x1b644cd84570d7a 0x287c2b684610856 0x21fc4ad84450e26))) (q (q (w 0x27bc388836f144a 0x14ac284495b8e1e 0xa1c21f8307097e 0x1b64225898c9337) (w 0x26360b1816d0d7a 0xcd40de825f0145 0x228c29a8553066e 0x197431085f70e12)) (q (w 0x7840394a2d905a 0x28b413a80a3013e 0x1c4c03a8683007a 0xe341c883a9132e) (w 0x2874436843f1336 0x28941e083b70e2e 0x1c1c4c6861d0c1a 0x209c31587190a92)))) (q (q (q (w 0xdbc4ad83ab07da 0x21fc38789ef0e22 0x12d44ce87129337 0x14ac183850908d6) (w 0x26762b68711050e 0x1a0c451849513d9 0x11a42a885350a62 0x20b432e88270c56)) (q (w 0x1c4c2b687170d42 0x1c1c4c6899b133a 0x28941db87190a92 0x209c315861d0c82) (w 0x21fc4ad83ab07da 0x1c3c4f7871106de 0x133c3ed88b28d43 0x28c4350471189b2))) (q (q (w 0x109c50f46a1944a 0x1c4a350c95b0d42 0x1c542a38719139e 0xa4418347178d42) (w 0xe1c3f987128fb7 0x228e2a48719132e 0x1c643cc86291319 0x1c4c06d87f30342)) (q (w 0x265c1c083870802 0x70c0a289cd0806 0x5b436c81630d7a 0x1c1c22f83bb087a) (w 0x1a8438b89cd1146 0x1c5e4f383fa8db3 0x13644cc84cf0806 0x1af438985490e32)))))) (q (q (q (q (q (w 0x1c641dd883908ae 0x1c342a585490e2a 0x1fca38cc44508be 0x1f9c18348a3870e) (w 0xe1c273495b86ee 0x12fc259895b07f6 0x262c22e816311c2 0x1364509836506ce)) (q (w 0xeec22f870d132e 0x133c451871692b7 0x256c41c871789b2 0x1c4c1dd845f0e1a) (w 0x1b6438c8707144a 0x57c18246a18d42 0x34406646d9846e 0x10fc06483c28e0f))) (q (q (w 0x1c661b783ec8e1b 0x26fa4adc4d70981 0xa1c15c498d850e 0x22c645883369333) (w 0x266e22a845106d5 0x26424cec39d09ad 0x133c4d749bf88c2 0xddc1ff49af89be)) (q (w 0x273e13a84ec939b 0xc124f7c4030a85 0x104c1b54a138ac2 0xe044c14413882e) (w 0x10741b54a1f8916 0xb941a44a2d883e 0x13a410e8544945f 0x1c36386843a9463)))) (q (q (q (w 0x1512519c4d306d5 0xc3c19b42e585ca 0x28ee1938568946b 0x263e2ff8649131d) (w 0x131a4a0c3911281 0x242c269856905fa 0x31c1484a3d8722 0x28f251fc301060a)) (q (w 0x11c251ec9410ada 0x28f42b78a4189be 0x291610e84ee9487 0x1512523c285057d) (w 0x129c5184a4985ba 0x502518c4cf09b2 0x12543f94a4b8082 0x293e26d84ee949b))) (q (q (w 0x1432483c033120d 0x20e44c24a518782 0x295606f81a094a7 0x295e1ce83990875) (w 0x104a52cc4531309 0x295e1dd845f14ae 0x265a52dc2870605 0x1a0a4cbca25070e)) (q (w 0x1c4c26c84ef04e6 0x295c52c4683932e 0x5b418249978826 0x17ee2fd81f2944b) (w 0x6da52bc4a70e25 0x13645224a5988c2 0x1a0c52b87130a8a 0x13544c246838d42))))) (q (q (q (q (w 0x1a861db883906d6 0x15da389c51d11dd 0x23ba522c1f30b66 0x10244e14a578a46) (w 0x20e44ec836a9387 0x68c0a4891493b3 0x29764cd843e922b 0x133c45189030841)) (q (w 0x298606d81a494bf 0xc0232fc65f08d1 0x3bc0d24a638646 0x17fc32b851894cb) (w 0x299e1cb88e48a33 0x2522534c2e10689 0x42c1fe4a6b82e2 0x147c2834a6d877e))) (q (q (w 0xf040b7844294df 0x29ce1db850694e3 0x133c451890306d5 0x240e24f89329147) (w 0x13b2499c28b060d 0x15b44bf4a75899e 0x29e62ff865694ef 0x29ee1b484d513b9)) (q (w 0x29f625182e70a89 0x27a253fc29f0a65 0x144440e49e9882a 0x2a0e08381b49503) (w 0x139a542c0df1251 0x2a261b58a87873a 0x13542b1853b09cd 0x2a361ee85289517)))) (q (q (q (w 0x3f40dc4a8f8a82 0x2a4e23584809523 0x2a5601880c50021 0xc1254bc10f0375) (w 0x74c3424a99846e 0x2a7611883049537 0x1c6a54fc153106d 0x25aa550c54902da)) (q (w 0x112c425496b8896 0xb443964aa3863a 0x2a9e1198306954b 0x1322554c0630021) (w 0x9a412d4aab88de 0x2a7e0aa8a9e955b 0x1c6a557c237060d 0xb444014ab18a92))) (q (q (w 0x53c2be4ab38822 0x9842bb4ab5829a 0x2ae625f825c956f 0x110a55dc26103e9) (w 0x58c1824abd82da 0xf741e98506957f 0x2b0e045825a9583 0x1322562c2330609)) (q (w 0x11bc5604ac788e2 0x59c07a81ba9593 0x10fc064843a9597 0x160e0708582959b) (w 0x255a14dca790535 0xa2c1814a7984de 0xc940ad8194959f 0x14e43e2848295a3))))))) (q (q (q (q (q (q (w 0x27c626b89f08f8b 0x1c8441b87e714a1 0x2b56102825695a7 0x2b5e18280c70601) (w 0x146a56cc62908d1 0x174432b82830a92 0x20e421e45d1852e 0x2b6e0fb824e8caf)) (q (w 0x124c24a81f70ae5 0xac0084add8916 0xf6c21e4adf8186 0xadc1834ae186d6) (w 0x2086410833a95c7 0x1432572c0c30021 0x42442b4ae7851a 0x2ba61c0837e90af))) (q (q (w 0xef4575c40107fa 0x2bbe1dd850c95db 0x2b9a578c23d1121 0x247c5704af38776) (w 0x2bd610782bc95c3 0xc2418783030e6d 0x2086163882095ef 0x122c57cc21b0925)) (q (w 0x2bf611c84c895f7 0x6da57fc1090369 0xdd41b54b0182d6 0xac411488ec9607) (w 0x2c1613f82aa91db 0xaaa3d0c7a10495 0x267a583c5ed1036 0x136457e499f8972)))) (q (q (q (w 0x2c2e2af85289613 0x10041fe802f15d1 0x10fc1ce84c695d3 0xbc2494b0d8722) (w 0xdd45704b0f805a 0xdd6428840107fa 0x2c460b380c50375 0x2c4e0ac8457087d)) (q (w 0x2c5608681070ffd 0x26841e183d5087d 0x14005811a962f 0x8ac11688909633) (w 0x2c761ea83c29637 0x159421682f9098d 0x158445f4b1f8ac6 0x13242b6843e917f))) (q (q (w 0x12bc219856e9643 0x159c17d8b209647 0x109c2b348bf917e 0x22fc25882f90ade) (w 0x32c1468b1f1646 0x12c628e85090a0e 0xe6626183990991 0x3bc0fd858104a1)) (q (w 0x1ca4375878306de 0x29403a81bd0ee6 0x20c33f4581813e 0x11842c08694917f) (w 0x13041fa83a10c32 0x2b041b584030ade 0x884112850706b2 0x246421f4581870e))))) (q (q (q (q (w 0xdbc47087728c33 0x24662e2863f0906 0x94434a80750c31 0x1ca43c181fb1232) (w 0x8941ac836b092a 0x141c56083870442 0xe442c0856d0d06 0xdac114823305fe)) (q (w 0xe1c14683591582 0x160628485070196 0xdac1cc856d1619 0x141c1ac8ac1070e) (w 0x1dcc077891a8c33 0x160a48cc7290dd6 0x3bc1f74b1f86de 0xeec0b689189643))) (q (q (w 0x32c14684030756 0x24660a285090a0e 0x1862591c0a50d29 0x19fa48cc5811232) (w 0x2943a78b258392 0xe440b684c70742 0xd0c1128919037a 0x32c146861905f6)) (q (w 0x160429e82210a12 0xd64560838706d6 0xb9c21145818a0e 0xd641b5861986ca) (w 0xab454d832e9233 0x36c08c81b7067a 0x18341d48075006e 0xfb4310861d0bc2)))) (q (q (q (w 0x1dcc160840306de 0x38c4a589c2806f 0x4663b887270d5e 0x46219ec8231385) (w 0x12f410b8305006e 0x10e41ca856f0022 0xd6413c838d0866 0x32c14682c10756)) (q (w 0x1ca44668682806f 0xdbc1f686210bc2 0x138408c87730806 0x107c1c4803712b6) (w 0xeec30c89190702 0x2b041d582790962 0x141c2c085410582 0x52c36740378a12))) (q (q (w 0x11a208cc73d0dd6 0x128c50f44338896 0xd644be84df07ea 0x37c43543f58a0e) (w 0xde1fa80368873 0x21f41fac21d0a81 0x136432d836b0956 0x141c1ac8ac1006e)) (q (w 0x2940e48688806f 0x3bc4944581837a 0xde01b88ee8c33 0x208e3c1836f0751) (w 0x23361cc84d70985 0x16f248cc0830dbd 0x9a43a845bd8af6 0x5b4183495b8d2e)))))) (q (q (q (q (q (w 0x2c9e04881b89537 0x59c2da4b2981f6 0x95c02e89c48b6b 0xc1456b89c584b2) (w 0x83408082be9657 0x1424417852a965b 0x2cc626e8256965f 0x203a32fc65f0a69)) (q (w 0x110a599c16502d2 0x27e41be4b358196 0x2ce62378492966f 0x2cee3a6836f0e91) (w 0x95a59ec46f0919 0x272a59fc21d042e 0x23442934b4183ae 0x133c27445258a4a))) (q (q (w 0x2d0e0a98afe91a3 0x2bfa5a2c3bf15d5 0x18d257fc46302ca 0x2d1e048808d011e) (w 0x21ba5a4c20d057d 0x44423180850112 0x2d3626f84909697 0x118c087802f0375)) (q (w 0x6dc02f8304969f 0x2b7c1814b5182d2 0x14742b24adf836e 0x2d5626c84ee96a7) (w 0x238256fcb5115bd 0x227409c4b5180c2 0xfe07d803f0282 0x13223eac4e10fa9)))) (q (q (q (w 0xb8c1a4489d8466 0x2b3c064850a96af 0xff44b6811496b3 0x2d761018ac296b7) (w 0x9525afc32f0609 0x2d8613282030116 0x96a583cb070669 0x15b45b1c02b0062)) (q (w 0x2d9615e82b915ca 0x21125b3c21b0a81 0x2d9e5b3852907ba 0x2da61ca8161087d) (w 0x2afa5b5c50108e1 0xc8c1a14abf864a 0x232e26d88ca96db 0x2dbe24d84db09d1))) (q (q (w 0x2db2032c06502e5 0x129c2774b7185c6 0x2dd625387f296e7 0x1bb25bbc26709dd) (w 0x133c2b24b798a96 0x2df60b1843c96f7 0x2dfe1c383810f69 0x814146800b1611)) (q (w 0x255424f848d0412 0x137c37184c913e2 0x88412d49f188de 0x117c1ba4b09891a) (w 0x27e45c0c37d06eb 0x11bc26f8239040a 0x32c06380c300ce 0x1e7c1464b83800e))))) (q (q (q (q (w 0xdac1db85070a42 0x2e0c30083790722 0x2e0e033846f0dc6 0xde44c1849f0dd5) (w 0x1b8c5c187e706f6 0x2e0e033846f09be 0x2e161bd83bf0c01 0x26b41bc83c10c01)) (q (w 0x19c5c1850d105e 0x18025c1c46f0dc6 0x2e261e08b87872a 0x262c5c5c4cf0dd5) (w 0x130c1b383791712 0x2e3623784df1706 0x1c06380c31701 0x2e0430d86009703))) (q (q (w 0xe541db85070a42 0x2e341b5882f0986 0x1b8c26f8b830732 0xed44f8461b88de) (w 0x27c62378369105e 0x2e144f88a331315 0x27cc23786e306f6 0x96c11c49f18c36)) (q (w 0xda41db86789467 0xdac32d86ea8cf3 0x27cc371837d0cf2 0x19e623784df0c36) (w 0x19e4470806313e1 0x11bc26f861b0992 0x27c604f867e8cf3 0x27c25c0c5490de1)))) (q (q (q (w 0x13244558059042a 0x19e44fc83850c36 0x11025c1c46f09be 0x14344c580c70ab6) (w 0x19ba5c6c3c10a0e 0x2e34300466f8816 0x19e41b383791706 0x186e237861b13e6)) (q (w 0x137c33cc38112fd 0x260a5c1c61b08de 0x2e145c189838946 0x186c23784df0dc6) (w 0x8144aa82389707 0x1b8c251848d006a 0xe6430d846f09be 0x147c26f86e306d6))) (q (q (w 0x2e36237850d0c36 0xde43f385490db9 0x1b8c5c1850d171a 0x260a5c1c6f108de) (w 0x2e14065860106f2 0x1b8c5c185070a12 0xde630d846f09be 0x11bc26f89810961)) (q (w 0x137c4c0861a9307 0x19e41b5498188de 0x147c14689550732 0x1423784df0dc6) (w 0x186c4c183790016 0x11bc4c080371302 0x8644f843998c36 0x132233cc059042a))))))))) (q (q (q (q (q (q (q (q (w 0xde400284df1712 0xe64286861b1306 0x22ac33c439988de 0xde41cc84a3091a) (w 0x137c237861b1306 0xde457c87b486f3 0x1b721bcc4df08de 0x102c31943999702)) (q (w 0xb642a2461b91ea 0x101c20486b48cf3 0x260620886ac92ab 0x260e13182d50691) (w 0x25564aa89810eed 0x171a4f8c86f0ffd 0xe0c4b845c789c6 0x10243594af987f6))) (q (q (w 0x2e1602f82569707 0xaf415c80c30525 0x2e36270856e9713 0x1bb25c2cb8504b5) (w 0x6fc52a4b8f86f2 0xfec1c1854494ab 0x100c2a289549723 0xc141188ae49727)) (q (w 0x111421e4b958606 0x2e6602d8072972f 0x2e6e07a80fb106d 0x2c2a54ac3591529) (w 0x117c3cb4b0b87c2 0x196e26c865a8f2f 0x2c52429c4e110a5 0x118c3f44b158222)))) (q (q (q (w 0x2c9659286888fd3 0x29e2589c4611625 0x101c4c04b9d83c6 0x299e1ab8a669303) (w 0x2e6a481c4db1205 0x14844d24b9b81fa 0x2b2e2308aca934b 0x215a4a2c4611289)) (q (w 0x13dc2e8485788c6 0x2c462308b108ba3 0x2d0256ac4e315a9 0x11842da4b4181f6) (w 0x234626c88d08b6b 0x24c25a4c1131691 0x105c5c8493188c2 0x1f8e00487e29723))) (q (q (w 0x1a8228cc4790a31 0x118c4f446a186b2 0x2a8e0e68aa293d3 0x2b825cfc4dd0add) (w 0xa2c5ac4ae191a6 0x28f62298a3c96b3 0x2aca01fc007007d 0x114c5214ab3839e)) (q (w 0x276e01589da9487 0x5ce002800702e5 0xdf25d0c26d09dd 0x19ce3da846f0ce6) (w 0x120a5d1c62d08d1 0x7dc12d4ba586de 0xdbc3c44ba780ea 0x2eae26e84ec9753))))) (q (q (q (q (w 0x2a0a5d6c02b0579 0x72c3614a8382a6 0x2ec6230856e975f 0x8e25d9c0fd0369) (w 0x130c2608bb580ce 0x21545da89f28983 0x25d60ea897493e7 0xff259bcb370925)) (q (w 0xe840394bb587ae 0x2ee60078810976f 0xaea5ddc0c10605 0x13642764bbd820a) (w 0x2f061438b2e977f 0x14a25e1c4a909dd 0x16b42f44bc587ae 0x2f1e13183428bd3))) (q (q (w 0x2cd41814bc985c6 0x13845954b3582de 0xeec4b64bcb8466 0x5240a3857c979b) (w 0x2f460b1843e979f 0x19fa5e9c61f07e5 0x73436f81bd12ce 0x2f5e1ca89a097ab)) (q (w 0x9725ecc26d04b1 0x29042634bdb8116 0xa1c18044c7898a 0x266401882ba9483) (w 0x14942b24bdd850e 0x11cc21785668a4b 0x21441c088e497bf 0x150a472c3fd0802)))) (q (q (q (w 0x4fa5f0c52307b6 0xb45d64be38202 0x18402a83a2975b 0x14a614385288747) (w 0x2e5a5f2c20d04b9 0x82459b4b978756 0x2fa625f844097cf 0x3141b2850d08ba)) (q (w 0x4b41fc81170846 0x261e54a898697d7 0x2a345f5856f046e 0xc8433c854107ba) (w 0xaec10d82070646 0xb5410a834905fa 0x2fae2a386ec952b 0xaec3788237130e))) (q (q (w 0x12d427486ea930f 0x261c2a386ed165e 0x85419186f1152a 0x18024c3c2d50436) (w 0x261c18380c102e2 0x261e10382d50576 0x1bc44c3899917d5 0x1e7a4c3c2d50646)) (q (w 0x13ba4c3c9870646 0x2fb61388a95893e 0x72c5ea82e10d3d 0x27125eac3210d72) (w 0x78c33f4bef82de 0x1eb429c82cb0d3e 0x1b9420384690c56 0x129c1a486ef142a)))))) (q (q (q (q (q (w 0x1b6c27784950446 0xc8c378844b130e 0x2f5413883210d72 0x1e5c372498789b2) (w 0x1254241836d06de 0x261c3754bd58a8a 0x2fc62a38b8e930f 0x15124b9c9730a89)) (q (w 0x128c5f9c541151a 0x38c2b94bf585c6 0xab22b9c2cb0816 0x117c1be427f84fe) (w 0x18c03388e097ef 0x17ce2f9833480cf 0xb6c5fcc2010579 0x15042ae84f097f7))) (q (q (w 0x13c613887c3094e 0x22b23e1c51d0a81 0xb8c2784bfd89b2 0x3bc06f86ac89e3) (w 0x30060e5867a97ff 0x1a9436e80e10e6d 0x1a8c07087229807 0x7ec3c34bff97fe)) (q (w 0x239421e4c058e5a 0x301e22f83bb123e 0xe0e1c183870f2d 0x1b1c3cb848715f1) (w 0x23841c1836b14ce 0x117c21e891f11a6 0x202c40a43838776 0x20c1d444878012)))) (q (q (q (w 0xaba605c36f1813 0x76c1a34c0d81de 0x1e863d08334981f 0x302c242838d0de5) (w 0xac0da4c1186de 0xb1c0e283369827 0x2b413e82b0982b 0x30660418872982f)) (q (w 0x196260dc5e11819 0x87c04e45d38ba6 0xd8c4c546598142 0x142a60ec35b06b2) (w 0x2345ec4c1f850e 0x136426789ce97b3 0x3086101825a939f 0x2caa522c5171489))) (q (q (w 0x17dc4f04c238466 0x309e22385fe984b 0x24b2614c2d113c1 0x5543ff492d862e) (w 0x8cc55f4c2b836e 0x2b7e56f81b4985b 0x111c3014c2f82ae 0x84c08082bc9863)) (q (w 0x30d62798b889867 0x15fa61bc1710ffd 0x8dc4214c39858a 0x30ee04681b69087) (w 0x21c261ec23504b1 0x2c3c59b4871810e 0x30fe2be8c30961f 0x23f2620c44b0d91))))) (q (q (q (q (w 0x145c2ac48fd82aa 0x1034301864f0afe 0x18b42f7867508d2 0x75456f4c438bea) (w 0x15c256fc32102ae 0x126c2a04c45829e 0x312626884ec988f 0x1312266c5ab0999)) (q (w 0x6c22d5c4d10722 0x1cda625c0f502a6 0x7dc1584c4d8a92 0x31460ef8956989f) (w 0x3142629c07504b5 0x12742774c5184c6 0x31560758570893b 0x1dca500c2691401))) (q (q (w 0x127c4684c57894e 0x316e287889298b3 0x148426a8bc306d5 0x3176132868e9787) (w 0x31343bc84cf1755 0x31362b084ec9757 0x1dca62fc4d31459 0x180a5d5cc5d1756)) (q (w 0x109c2854c5d881a 0x318e3cc81a298c3 0x31963cc82f30341 0x6842d182eb11ed) (w 0x1e642f68c1491ef 0x31a62a5877498cf 0x15125b7c4cf16dd 0x31b62538c6b945a)))) (q (q (q (w 0x22f2637c2e709aa 0x13845d84c71858e 0x6dc07a880098e7 0x2ca46154801836a) (w 0x54c3ff4c2b9896 0x2ca46158801011e 0x143c459480183a2 0x31d628e85669857)) (q (w 0x255a63bc22311a1 0xe1c41c4c7983b2 0x293a63dc8410f86 0x21863b8877310c2) (w 0x3cc01181f30909 0x9f455b85b30b1a 0xaac1578b0504f6 0x12642404a4f83f6))) (q (q (w 0x21f41ce836a8933 0x15243bc4b0589da 0x1eb44494c7d8e6e 0x1dc03e88909127) (w 0x311263fc1fb04a2 0x39462a4c45829a 0x32060f9848098ab 0x1ffc16580fb0d59)) (q (w 0x36c060816b055e 0x6de23081b9036e 0x320e12f8075049d 0xbc463f82610495) (w 0x206c3f5827b04fa 0x72419b85ed0f72 0x11144574c7f83f6 0x1dcc5598895099e))))))) (q (q (q (q (q (q (w 0x18ec3d6824b149e 0x17b42f887b91036 0x1bec3ab8c7f03f6 0x133c5df48af8ede) (w 0x31fe12f8773149f 0xbc43f54c85866a 0x32142f688af1036 0x7ec3a487770c16)) (q (w 0x20c3f748af8e46 0x2eac38786e50392 0x129446847ef8e92 0x321e12f87730d42) (w 0x321424a82c10f85 0x1ee431f85ed0902 0x142c643824b0b8a 0x1c8c0fd827905e2))) (q (q (w 0x1dd4258846b0a3a 0x31f43a488af0a96 0x321e39b8bab0e1e 0x133c46884a514a5) (w 0x32263ac825f0ee6 0x107c51684d314a5 0xb1c42086ad14a7 0x321c6448b070582)) (q (w 0x7ec457854b0eea 0x1c3c39187370eb2 0x22be3a48c7d1756 0x2adc00d858d01e5) (w 0x92c12882af112a 0x17c43dc881b0f5a 0x143c0cd8c850bda 0xbcc17885090fde)))) (q (q (q (w 0x1dbc13c827b04fa 0x2eac38787230df6 0x1dd43b8846f18fa 0x22bc3bb860b0a96) (w 0x1c8c3f587370e92 0x1ddc64285ed1036 0x163663e87490c16 0x27e41b5852114e5)) (q (w 0x25042c687ef83ee 0x152c3ba84df08de 0x1dc463e87370eb2 0x11bc258458d915e) (w 0x16342a5877514e7 0x31f439b88af0ee2 0x22be1e6851a8b1b 0x1dca474c8e90fd5))) (q (q (w 0x321622b8569099e 0xc34364830918fa 0x16363a487370b1a 0x1b240a58c790dc9) (w 0x11840dd4c79864e 0x1a3c0ed81b6990f 0x322603a80770dca 0x7ec645cc7f0495)) (q (w 0x323e13888d0991b 0x24fa648c4950ee6 0x120424181f30046 0x175432a851a927f) (w 0x14cc29c81f3081a 0x1eb431f8c938902 0x32542e28c8c992b 0x9ec0fd87770a9e))))) (q (q (q (q (w 0x16d401f87fe84f7 0x69c37281ff12ea 0xdc42bd80471912 0x120424181f30c6e) (w 0x17142e4863f0b0a 0x7ec37d87571916 0xa9c16082f304fa 0xbc413d82cb0d5a)) (q (w 0x31f42c6854b1922 0x1ddc39b8bab0e1e 0x204c645403f8e46 0x7ec178803f0bba) (w 0x1cdc5d5870f0e46 0x303c347403f98fa 0x97c55a8c790dca 0xbdc128824b003e))) (q (q (w 0x142213dc6fb0eae 0x1d5c49f80a7051a 0x120423587750df6 0x2eac387872303f6) (w 0xdc405c857a84fb 0x9ec11682f504fa 0x18dc31c85f9075e 0x143c4aa840d0542)) (q (w 0x14cc29c8c9303e6 0x179c32e84810906 0x176440d88130c82 0x1bec3ab82ab0bba) (w 0x1c3c39181fb0a9e 0x1cdc2a58c911756 0xfc63e858d0eee 0x53c2c780f28173)))) (q (q (q (w 0x8c0f9893f0c6e 0xac42408483182e 0x179c403863f05ee 0x1d5c64685c30b8a) (w 0x8e16581fb0df6 0x7fc0db8c830691 0x17841588c550dca 0x7cc24086450b0e)) (q (w 0x8ac61c85770c72 0xb041628023045a 0x7ec648803f0172 0x1c8c37d876f0eae) (w 0x163463e8bab0e1e 0x8e39b854b0eee 0x35a01fcc8b0e1d 0xb840a0813f03be))) (q (q (w 0x1ab406d87b5070a 0x14cc44a82af092a 0xfc2e287ad100e 0x25041b58b7f0e46) (w 0x1dc43ac846f09be 0x31f45d5803e8173 0x3ce04181a6807f 0xa9c01f85c90b0a)) (q (w 0x20bc28783c10172 0xbcc17885090a1a 0x2eac387872304f2 0x2ec4372846f18fa) (w 0x152c3ba877109be 0x1c3a01fc58d0e6e 0x22b43b940b98106 0x11bc26f82510452)))))) (q (q (q (q (q (w 0x90a0dbc54b0eea 0x15a40cb84cb00d2 0xc9c22b81df18fe 0x52c62286c90aee) (w 0x1dbc3ab82f7028a 0x2ffc0728b1b0df6 0xaac15882c501d6 0x17143dc85e7100e)) (q (w 0x1d5c01f81b70b86 0x1c3c39186fb0ede 0x1b9405c877718fa 0x1dc42c684df1762) (w 0x1fbc5d587370046 0x1dc426f846f1282 0x1d642a587750046 0x15ea011cc7d0e6e))) (q (q (w 0x1dca01fc07d00ee 0x163463e802309e2 0x13cc6488c808047 0xdac290856680d3) (w 0x11840dc41ff9072 0x39437281d90457 0x3214364422d81b6 0x324a121c3090622)) (q (w 0x206c320865d14fe 0x15ea13dc2ab0bba 0x1d4644822d0036 0x161c2f082510562) (w 0x7d431c80690c8a 0xb2c1628c390d5a 0x7ec648824304f6 0x1c8c37d876f0eae)))) (q (q (q (w 0xd0200dc7750a9e 0x1a3c15582c104de 0x1fc42e281bd100e 0x1a61758309036e) (w 0x1a40fb89f903fd 0x2ec44a086e50172 0x6c3b884df08de 0x2eac38787230eb2)) (q (w 0xbac184858d18fa 0x152c3ba802305da 0x31ec63a401b8e6e 0x1dd400d877705c6) (w 0x163401183090a96 0x6e63e87370eb2 0x293a011cbff0dc9 0xf6c582406984e2))) (q (q (w 0x6de3ee824c8173 0x13b20ffcc271575 0x2b6c15e422d84da 0x1fec2f680db0f72) (w 0x2d8c57242438672 0x83c57a82b9170a 0x9f61338c7684f7 0xcea150cb8516c9)) (q (w 0x196c4ec42a7919e 0xdc611087c28623 0x1fca1c2c4451165 0x31f45278c7d0442) (w 0x132e26789f2875f 0x120a1d7c3af0ee5 0x97c527458d83ee 0x170e22b85688b1f))))) (q (q (q (q (w 0xb7c250841f0a89 0x17e61448a508bb3 0x1c3231bc2011711 0x1dd23f7c523095e) (w 0xb2419b47f18a8e 0x233e3aa872f105f 0x7a249fc2c90d7d 0x19b4141497588c2)) (q (w 0x27ce2a8881c8cdb 0x932338c4950ce1 0x9223ebc3390fae 0xc1415e822903ee) (w 0x694184814501b6 0x161c2d483390346 0x83415042498bee 0x1d43fd4a518012))) (q (q (w 0x2b6e2a3875094ff 0x14d419b855708d1 0x1eb42f686290aaf 0x155a5b2c5a30f32) (w 0x206c31685ed0cba 0x2e9c60645578bbe 0x145c1414b7f94ca 0xc242e78a81103a)) (q (w 0x9e405983030006 0xab40a2804d003a 0x3bc5328979181a 0x2d942ab84610cfe) (w 0x6f417486850592 0x1a2434d86810d16 0x151c34b4003880e 0x86c5d3c9991503)))) (q (q (q (w 0x2e9a5d5c69509de 0x1a640018bab042a 0x20c46064ba78d36 0xe00186989063) (w 0x305e29a855108d1 0x2e9e5d382db0005 0x2d8461cc087106d 0x994119825915ae)) (q (w 0x25e44b586b8988b 0x51462282c916ca 0xcda622c407158a 0x17b44bc846902f2) (w 0x177c40d85850c5a 0x1eb446c822698f3 0x2dfc60685a303ee 0x1b5437882c918f2))) (q (q (w 0x1041978c450e5e 0x1f5246cc40704ca 0xcbc1814c4583ee 0x97c277878e98f7) (w 0x17b429c833b092a 0x6842d187990f5a 0x20b45088a6498fb 0xc2446785ed0f32)) (q (w 0x9e463e81450606 0xb240778c79055a 0x284639786d50de2 0x1da4132832f1845) (w 0x75c0ee88d91903 0x262a641c1bd174e 0xec43a8846f078a 0x2f3c30b8b3b0a8e)))))))) (q (q (q (q (q (q (q (w 0xfc40a383ab003e 0x20b453289791642 0x11a431886290b52 0x1c74203844b01de) (w 0x1b7c3aa87530d86 0x7e1f486f90e8a 0x3b407381490af5 0x20c642c1a50346)) (q (w 0xb3c31881f50b52 0x2a8c4b5846904c2 0x1bd438f86bf0896 0x542644c4070e4a) (w 0x2cc2bac5750b32 0x1b1435d81f900ee 0x303415681a50342 0x3bc5b2855712d6))) (q (q (w 0x7e62038c890592 0x1b6c35c82c912d5 0x31ea2ccc40703f2 0x31f4156814504f2) (w 0x284263cc0ef18f2 0x284617484070b32 0x29944bc8147007d 0xb0c3188abb0b52)) (q (w 0x112c551896b08d2 0x32260418a6498fb 0x24ac16185ff1575 0x32243cc85ed0672) (w 0x1bbc18e8c7d080a 0x1c043ca86d30e5a 0x1a0c50887670efe 0x7740de801f1906)))) (q (q (q (w 0xc1a63ecba703ae 0x80412e4c8382e2 0x18bc645c231010e 0x26645c28624991b) (w 0x2a8c12f85470402 0x32363ec887b191a 0x101c6468c8b1019 0x2752646c7d910f6)) (q (w 0x322c31949d581b6 0x322e43d87d9191a 0x16602c805f013d 0xa1c646c5470da1) (w 0x1f763ee82509923 0x36c1148c93834a 0xae415d830703ee 0x1a0c0418c91192b))) (q (q (w 0x18bc5ee8c8c992f 0x21ec35c8c9702e2 0x2a643124c8d9916 0xa1c54cc817065e) (w 0x8dc3004c9790f6 0x325e64b8c7a9933 0x1df43b1857b1575 0x39c15d82870dfe)) (q (w 0x68403b807d01b6 0x2f74300407d8346 0x51403e86ed02e2 0x18c42d48547192e) (w 0x2a8c4b58469059e 0x1a0c43d8c8d0896 0x2d7a03ec4071916 0x205c40646ff846e))))) (q (q (q (q (w 0x1f443d8c8d8dfe 0xbfc1098ac6992f 0x2f7408082bb057a 0x325c0b88437101a) (w 0x325203ec87b00fa 0x1a0c14382138106 0x325e2a38790958f 0x1e543778c8b158e)) (q (w 0x6f40ee81d700fa 0x2f740b88010958f 0x1e545638c970ed2 0x75c0ee81bd00fa) (w 0xa1c56d4ac790f6 0xaec4ea8c7a95b7 0x11a431885a915b6 0x1d54361844b080e))) (q (q (w 0x2b1c36f89d58ea6 0x75c0ee81bd18fa 0x8745bf4c7d974e 0xba42cc86bf0d7a) (w 0x25ac35c8b650aae 0x31ea2abc2c1080e 0x14d22ccc96b1922 0x17dc3d683370aa6)) (q (w 0x1af616086310c56 0x1af42348079187d 0x6840d180ed01ce 0x1ae42ab8599028a) (w 0x2d9436286cb0d76 0x155e20382c112d6 0x14443a88435183d 0x18ac3d685350a1e)))) (q (q (q (w 0x112c56d846918f6 0xb042ab86c3003e 0xb0463c4557880e 0x166636a8755080e) (w 0x1bc42cc82db0e5d 0x2dfc43f45578aae 0xfa43968c89043a 0x12444745998582)) (q (w 0x68c0be80ed01ce 0xa1c63d81450342 0x206c2ce8599192e 0x17b42f784050f32) (w 0x24ac225831d12d6 0x1d4c3ca86d30dde 0x155c3b3877f0e02 0x7740eb8c7d0582))) (q (q (w 0x68a024c1bd174e 0x129c39445998f36 0x5442cd86168bdf 0xfca05ac0b50762) (w 0x1a0a2cdc34d06a2 0x96c34146bd8466 0x97c03a81f7048e 0x7c4059866c848f)) (q (w 0x21fe3ea86828cdb 0x299435ec8bf0d79 0x9043274adb8d0a 0x2dcc34a42418ab2) (w 0x2dfe19c864f84be 0x2e9e2a284a70d29 0x17b45bf4c3f8806 0x23143414b7f8f32)))))) (q (q (q (q (q (w 0x2b6c5328075117e 0x11a256dc68516fe 0x29943cc8629187e 0xc145bfc6bd0d0a) (w 0x2b6e56d83090aaa 0x2b6a56cc40315b1 0x1240e881dd037a 0x97c5b94c3f82c6)) (q (w 0x74461f867e98f3 0x25444bc4c3f83ba 0xb9c61f4c7d81de 0x17a418f4c3f8092) (w 0x140425388cc863f 0x1a6a2f4c5430a8a 0xaf261fcc3f03ba 0x32460968c8b8436))) (q (q (w 0xb7c64dc5430a82 0x32745468ba6993b 0x2a3616f81dd050e 0xaec15c812d1089) (w 0x12416f8a8d174f 0x26e261fcc3f151b 0x327e2a1813f0a3e 0x22f419c82c31575)) (q (w 0x1b2c35d86bf0bfe 0x11a422584470aaa 0x1e641a885ed0c52 0x1ca235dc1a11236) (w 0x1aec07784c509a2 0x1a0c2f48403145a 0xbfc13c814516c2 0x240638291086e)))) (q (q (q (w 0x1aee2f584c88bd3 0x10dc06382ff0bd2 0x7a40de81710bd3 0x328602481ab187e) (w 0x1b3a651c32f0601 0x11dc1204ca5863a 0x329419c84778ab2 0x100c2028545094e)) (q (w 0x17b4314859b08d2 0x168c3cc8675104e 0x329607789790b42 0x97c39485ef09dd) (w 0x1a0c041889f194f 0x329435f831d0466 0xdbc4544ca58452 0x1a0c366863f1953))) (q (q (w 0x25e4119846f0b46 0x11ac652844b0d7e 0x3296286850b0a1e 0x1e2c655c27316e5) (w 0x328c21a8ca50a8e 0x6f46508ca5828a 0x6ac61f81e90092 0x100c42d85449943)) (q (w 0xcc64f4cad88d2 0x140424684930a76 0x123442d8540891b 0x2f6c34181fb0f12) (w 0x9e417f82b103ee 0xdbc4c7448d8072 0x14b42348cad080a 0x216a4c7c7810ed6))))) (q (q (q (q (w 0x151423283f106de 0x2ea4105849088cb 0x100c29d83f106da 0x142c235898f08ca) (w 0x201c077848d0a1a 0x18a42d1863f104e 0x11960a289790f32 0x7ec12f885b044d)) (q (w 0x20c128824d03ee 0x328c11482330d06 0x1cbc4bc85a51026 0x11962328291028a) (w 0x10d40b7880d0072 0x6f4650872f02e2 0x6ac61f81e90092 0x1baa246c04905ce))) (q (q (w 0x14042a18a2d09a2 0x1b8c17f84c9098a 0xb0c13084cc931f 0x19d449583390ab2) (w 0x1214322863d0bee 0x143c65187e103f6 0x263c286850b08d6 0xba45f886e906de)) (q (w 0xc7422586e70dae 0x10d45f586f10d72 0xb9c266c6f1086e 0x6f40d5848d0db6) (w 0x25ba246cc3f0092 0x11a44258631048e 0xccc47842478806 0x69449485598b4a)))) (q (q (q (w 0x8a411986830106 0x90231ec309060a 0xce423484050a32 0x1e6433a85ed0c52) (w 0x8cc5af42418b42 0x299404186830a33 0x22f4161824112df 0x3bc36286cb0c7a)) (q (w 0x11da362cc7b04f2 0x100c20285430a1e 0x18a42cd833908d2 0x1e6433a88270bda) (w 0x26b223bc5a10b46 0x140c22083570956 0x31ec2a185450a3e 0xc7423b8a65048e))) (q (q (w 0x13cc63d82790d8a 0x25ba123c0ef0a5a 0x151c368831d08ee 0x2f6a123c0ef048e) (w 0x24dc36746758466 0x19d434181fb0d9a 0xac419c81f704be 0x168c3cc88070bda)) (q (w 0x9e4145862f12de 0x1b440778c7b0dfe 0x91c22585470aaa 0x66c0f4848d037a) (w 0x2d82123c049187e 0x1b2e04186830466 0xda4b7c4770349 0x11044c7c5030a0a))))))) (q (q (q (q (q (q (w 0x36c64f8a2d0722 0x2401c86cb12de 0x31ec37f828b106e 0x1cac35f831d0896) (w 0x1240de82470a8e 0x30fc0cd81e9091a 0x1ae2123c04905ce 0x12ac2a249ad88c2)) (q (w 0x3286516836b17b7 0x147c28184410722 0x150425386ea995b 0x1bb43718c7b195a) (w 0x1244ba81d70a8e 0x32be123848d187e 0x7ec00886750d05 0x1ba437f828b03ee))) (q (q (w 0x1b8c5f886ed0556 0x25d42f681d71036 0x9e42a389ad1256 0x6f465782c118f6) (w 0x32be123848d187e 0x1a12658c44b1359 0x91c65786db03ae 0x1bc40eb869a848f)) (q (w 0x24a42ac8a64995f 0x2d722acc0ef0106 0x3bc31e4cb384ca 0x18a44b9463d84f2) (w 0x29943c78799094e 0xc1411986830106 0x2aec3fd4cb5865e 0xc1411986830106)))) (q (q (q (w 0x18f445e82c3065e 0x1c0c3c08c7b04f2 0x32d422485ff01de 0x18f636a87810ed6) (w 0x91c39781bd05ce 0x32bc0248c3f091a 0xa1c63d4247848e 0x4401c8be2891b)) (q (w 0x150c294836307ca 0x9421f2c2df10f6 0x18ba5f1c1f700a2 0x1892657c6d117ba) (w 0xb7c43d8287102e 0x6842258476996f 0xaec06d81010c02 0x5c4657831d196e))) (q (q (w 0x21ec0de81450356 0x2a620d5c54705be 0x21ec2a381ab091a 0x5c440641ab85be) (w 0xb7c43d82bb0202 0x30cc2384a998356 0x5c421b84c9101a 0x21ec54c828705fe)) (q (w 0x6ac64681ab05be 0x30fc12382df10f6 0x77434441ab8092 0x209c4f783f0848f) (w 0x168c1608b3b0a02 0x68463e8aab0992 0xfa40a282ff086e 0x1d3a280c27901de))))) (q (q (q (q (w 0xb9c6568541094e 0x140437f880f0012 0x1a0a280c6df0516 0x8cc3a68b3b1152) (w 0x328c235846f0c7e 0x10d40d0850d0b46 0x1d442808c7b028a 0x75c36f80ef0a8e)) (q (w 0xfa438e82470d12 0x6ac3aa8049037a 0x14060d58688848f 0x2f742468171101d) (w 0x14040ee85470ea2 0x1d5412382df10f6 0x313a024c0490356 0x3bc34241ab900e))) (q (q (w 0x6ae0d585a2848f 0xcfe182833f04b1 0x21da280c07514c9 0x2994158807503ee) (w 0x11a24f7c27901de 0x101c34c4a99880e 0x112c34d4aab88d2 0x313e5558c3f8cfa)) (q (w 0x1a4a63ec27116e5 0x100c17286950936 0x112c33e4c8d88d2 0xac40fd8c8d1947) (w 0x168c3cc88070c52 0x22fc34280ef14ca 0x129c1724c8d84f2 0x32b623486950806)))) (q (q (q (w 0x16a42f089ef0d09 0x328c65649ef8c62 0x1a6c646868313de 0x25e435e89b293df) (w 0x18c42d4868514ca 0x6f44f78c3f195a 0x19fc0ec81e303be 0x24724d9c1d903c6)) (q (w 0xcfc34149ef880e 0x1d445f86bd028a 0x1a140de8a6512f2 0x6f462786310b52) (w 0x78c0ef89b30cfe 0xa1c540433f83b2 0xcfc0f186bd8d36 0x1892540c0491367))) (q (q (w 0x2a045d34c8d8a8e 0x2a06024833f05ae 0x1d445f88790d05 0x313c31885a9034a) (w 0x1af45d3c2bb01b6 0x78c0ef81bd1502 0x12419f82d703b2 0x1240ec81e30cfe)) (q (w 0xe3411486f28093 0xdbc6058251090a 0x128c24841d983f6 0x6f42228b7e8d7b) (w 0x7a40c68181060a 0x175c15646f38092 0x101c16487ba8baf 0x1d54397879501de)))))) (q (q (q (q (q (w 0xe37980028f77 0x1b1418e808312dd 0x151c296842b088a 0x10ac28c868301de) (w 0x1b14655874e8d8b 0x97c58287288d8b 0x1a0c64f889f07b6 0x25bc114823301b6)) (q (w 0x2401c86cb16be 0xc7414586ff106e 0x1b1438e86bf0e56 0x10ac22281bd0a8e) (w 0x1b16024800303ba 0x6f43628cb50e5d 0xc0ee842b088a 0x236434146c58092))) (q (q (w 0x7e600f82e903f2 0x3224365cc810d05 0x22f42a382c30482 0x1b4c396831d01de) (w 0x1eec0fc87670efe 0xc0ee86c5003e 0x9e40248445037a 0x266c5168bda8007)) (q (w 0x7e637181e908aa 0x190430f885917a9 0xdbc15885dd0bbe 0xe7412f888a8d8b) (w 0x327c2018a2d1546 0xe40fd86c501b6 0x2d7c37f86010fc2 0x2fc437686e90516)))) (q (q (q (w 0x77426686b90a8e 0x1240de82e903f2 0x1b8c36f86f104f2 0x19fa0fcc0030db6) (w 0x25ac35c84cd83ba 0x7e437784070592 0xc37886df0db6 0x6041814003837a)) (q (w 0x151c3784181831a 0x6042158c7a83f3 0x12423080030303 0x2aaa362c2e70007) (w 0x3bc15685df0c5a 0x11140de81dd0d0a 0x1b1413c82c10092 0x20c36546f38006))) (q (q (w 0x7a42ab872d0c32 0x11840de82790de6 0x1b1636280030582 0x25ac20382e70ddd) (w 0x1bc436f84cd0d72 0xc16081810d8a 0xe0248461037a 0x3274266c3e10a51)) (q (w 0xa362c0490006 0x2b1c4ea46cb951a 0x1b2c0f48003037a 0x1e52379c6c508c2) (w 0x1f862ab87bb992e 0xc14381bd0de6 0x60436284610d96 0x1e7c00146c58092))))) (q (q (q (q (w 0x1240c086c508c2 0x2e9a0c0c9b30007 0xc0c0968987108a 0x10ac0c082bb0572) (w 0x77c0f1833f05ae 0x12423081bd0006 0xb1c07188bc8007 0xf6c1c384228093)) (q (w 0x13ba0c0c5430a82 0x20c36d433f84e6 0x1b2e04186188d8b 0x1bce4508aa50d45) (w 0x216645088df0d4d 0xfa45ff80e30d3d 0x23662a386b69117 0x69246fc2cd1575))) (q (q (w 0x275607089b38106 0x2a06132820104b5 0x1c2546c97704b5 0x2c068819909a6) (w 0x1c663a85690522 0xa444dc80c3027d 0xb9c47788410a46 0xb9c09f4aa58082)) (q (w 0x133c3d74ac78082 0x8f611e824c8f5f 0x18b429a88c108d1 0x23062f885f50f5a) (w 0x1e32582c273149d 0x9cc2764b5f899e 0x2e9e16d82ba96ff 0x2f5628784450cbd)))) (q (q (w 0xc0a640c5650ad2 0xc940b1807180e2 0x189a64bc1e908ae 0x28b4004800d001e) (w 0x77426784d3154a 0x28b264ec56d0006 0x2a9464fc50706b6 0x14744c2842708a6)) (q (w 0x32b61c884409947 0x2a9420f8a2d1072 0xa44007816f0196 0x325c0ee8c9d1946) (w 0x552c56d0006 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,76171108290306255799656535),(13,117660227911766),(15,5111781296414861163450596822876192),(17,7896026205551489368087),(27,1121530463943147702),(31,122406174417886809864421391),(36,26296534923593984359268377),(44,792727552393306248),(50,7490215850328657715346),(51,133605092581515),(52,16980517057),(56,42041886231439717445509694695314497680),(62,12656157512229202720431349262840930239242922560687304178409504),(90,34457485285851971472023562),(92,8892402621749917139120),(93,14832328853),(121,1288055334031802390),(140,1080966175754780699),(185,837756402579759239),(192,9187577548526832779416),(195,7563885732483294199948),(213,1292624905967648790),(219,1292559484488859662),(236,59489727883970323585424843395913998350),(246,1324114369164140550),(249,23757471843),(250,1819509228529090594),(252,138549069242398),(254,886453927976544622506295017478),(255,2535548816574276448068810578452514),(265,463045192032744552131226501151),(277,87971601760398),(278,1085498367919120529),(279,1342104577746755594),(286,11142108166489272328206),(288,3200327097113337269126478004372125240932073504),(289,3732416472773544201412099336036366),(291,819734302857355287),(292,71948258538071699694848073926311141390),(317,71939609536631984769859759),(318,139104395665583),(319,11437499272096421175318),(321,11289920815357093109778),(333,7626493056676983223133022513168450),(336,589326863472449989976341733542),(337,124523639335178673135697940),(339,96722957971798121005908000),(370,1121523865061171353),(392,76473745654671270393479362),(393,7084252354570109820987),(399,307039355139028688265558638620),(414,1400667318371409945),(415,132507124957329),(430,216060746432578),(440,1139547611231355057),(441,1468229559387742214),(442,1040449725516693654),(444,133606166216734),(446,117661167575174),(447,126457260597382),(449,133606300901530),(450,139104597450845),(453,972888033719689352),(455,22146539530),(460,138550948642846),(465,1062970472096981131),(471,14362820694),(472,1522279351851835410),(474,1139544311555875029),(481,1089988771796639890),(498,5111783779548679231942298262708362),(506,136905574121649),(521,1121515618656944322),(522,977399330331181209),(537,1585335794216992797),(540,160949132097932079029763121166),(562,56998293862997780316336736329641150866091949101561688434392977370930254970911),(566,526953045662466066),(568,16242229475),(569,136355885244595),(571,47691105124374882989835297946008289302),(579,878304192523100218),(582,76171292618135405923106970),(587,24160051302),(588,13283268087715086483494),(590,1085498367583789232),(598,15906660574),(600,1139547611231699126),(608,1071986468854382766),(611,133056746307754),(613,9335147008513138966702),(614,9298262516566905512115),(632,139104932995265),(636,7626953570371634206016490371997718),(640,10552181672741024563231),(649,13872496542212319518776),(652,9298023807094151676058),(653,13724936101522781667380),(658,1139547061408858300),(660,9298262511619103187123),(678,224308694499386),(683,23021416404352208192779197685899570423495029088288),(684,1764730586160950542496173423591455),(696,14351864145614343323654),(697,4464580488031405129753),(698,163425615864559321056148537350),(699,1747451634491162658),(700,282280554242613596177798807570),(701,14942159955973048975366),(702,15089733908562725388294),(703,1842027226665943074),(704,7084342434813826048031),(705,26599578080260235488075790),(706,3514655),(707,3547439),(708,750248187656341085507639566350),(709,1769969632628015138),(710,1612380482799722566),(711,16980516913),(712,3449113),(713,3514649),(714,3547417),(715,3186971),(716,1445673074652561422),(717,188022327369750),(718,3416349),(719,1022595298862544476828044877838),(723,297135834677153679078179749912),(724,3547423),(725,132507124736170),(726,1805998429646979106),(727,219910647988282),(728,222109671243834),(729,3187043),(730,87971601784979),(731,3186983),(733,3186987),(734,11031450212346624032774),(735,218259769688130),(736,1288059732078305294),(737,139104060145821),(739,1040432130981970062),(741,2810191),(742,3186995),(744,1819518576525467666),(745,3055923),(746,3285347),(747,1589801458478759958),(748,1121523314298642585),(749,2548015),(752,3547447),(754,213311967363138),(755,3416379),(756,849340764626907228753649732328486816769231123328718815349514868883487),(757,124804368777350),(759,136904835514422),(761,19647258430254539801411598),(763,3547457),(764,133605830877331),(765,513465339746091074),(766,3318109),(767,222657816199234),(768,711649014735487006),(769,224307083640898),(772,3383631),(773,9150548936445525671993),(774,3481935),(775,3514703),(777,3187027),(778,1035908187906162790),(780,26296202859679909463449614),(781,74959009283906837427200087),(783,3514711),(786,1089951383434608754),(787,131951194357894),(790,3514721),(791,702641815480746012),(793,1116972981198831736),(794,80274013634694),(795,1089973376754573487),(797,3383655),(798,23021427492106870256321020572990863472691830325279),(799,3449191),(800,3481959),(806,8892402627248079315142),(807,136905170747441),(808,391851652568793113),(809,132504104665248),(811,9335052415876453646490),(812,87970662170764),(813,16175087821),(815,4464634533977927385120),(816,11806208973589243494429),(820,7896026202252887867535),(821,14161469587),(822,282270278373146871828672757766),(823,4464634531228745654297),(824,1292661194280861752),(825,8966189604093008986312),(826,8781492448434473541767),(827,188571210792974),(828,1121523865061171383),(833,1425454),(848,9335174031211086110920),(861,8781559999678762795142),(862,1121527164602728614),(866,819741997224288271),(867,133605831188693),(869,26296202859679910470090783),(876,103366643654795),(889,1116992773347090489),(895,9298023807092876591243),(899,63475173277808086433841299),(902,8929224051753341321418),(904,9335147008512400974026),(905,139104933011672),(907,9335137990867450216649),(908,1540287703315832914),(971,133605160050886),(972,3383583),(973,2629919),(974,1445673074652561430),(975,1135007723425087518),(976,19647258430254539801444390),(977,136355549216857),(978,1616858794464968760),(979,2941215),(980,1292568830941724704),(981,102816283074587),(982,3449209),(983,626470506440229363530265460768),(984,36574286156377732283760672),(985,1292599621294161976),(986,133606233923782),(987,8781690611216795689130),(988,3383599),(989,138555110080632),(990,2892063),(991,1589788262728384526),(992,3088695),(993,1139547611231748280),(994,36573843430029008950460454),(995,3689727153397983182882),(996,100617260687510),(997,12282380438),(998,130857723052227),(999,15973843139),(1000,100617260548153),(1001,1950076232918056974),(1002,102816082608270),(1003,6491118845475226862268143154495502),(1004,828762948495417479),(1005,8929066404872709161106),(1006,1292558934397468686),(1007,1080949676838461499),(1008,23021416409799218994773387537628938721900700033056),(1009,8191322754810400415879),(1010,131952603349046),(1011,8965991420966902775942),(1012,968374535870169230),(1013,11437526296992653131814),(1014,1364608281359892494),(1015,5132066197919072488653884682371286),(1016,133055269281878),(1017,16980517096),(1018,1121523864993988761),(1019,1139547611231568050),(1020,1139543212849643722),(1021,19647258394216945615552526),(1022,851266649557827642),(1023,963850593868234838),(1024,67103278983292823385874518),(1025,3394597262067920994336),(1026,2744623),(1027,3449143),(1028,106663165255814),(1029,86322065752122),(1030,1134987379708313724),(1031,864771402066083904),(1032,837749804301860922),(1033,3481903),(1034,878304192523108507),(1035,12282175623),(1036,14899970243),(1037,3383607),(1038,36574286084320138514333728),(1039,2629943),(1040,19647073926779507122053142),(1041,12323506031598225670158),(1042,1292563883072208918),(1043,3449175),(1044,2810143),(1045,1292581477405999126),(1046,3383639),(1047,11806461178467179749408),(1048,10588822942266880737311),(1049,1292563332980850710),(1050,7896026205551691227270),(1051,819735405792378934),(1052,139103053611202),(1053,1117010367546597430),(1054,2892119),(1055,8191196629828960985235),(1056,1139547611231617208),(1057,12617998475),(1058,136903694680231),(1059,1139516821147631770),(1060,103366643826827),(1061,3394597262067920928800),(1062,999901932284985486),(1063,1071959527463968934),(1064,122060220686486),(1065,129755929600175),(1066,133606502359210),(1067,118208238706835),(1068,1116998270905163831),(1069,1135044010932404326),(1070,1139547611231748312),(1071,2744607),(1072,1121513966771421270),(1073,1139543212849471664),(1074,1134992872366907451),(1075,8929061886975671803965),(1076,130857387450534),(1077,19647110820264355939139598),(1078,783706608773414958),(1079,8191322725120096682118),(1080,8781492448984833335435),(1081,14508844000472858901004302),(1082,132507124498599),(1083,1071962825931669646),(1084,1071962826468614286),(1085,842274297670213779),(1086,1085498366644265136),(1087,102815478431790),(1088,132507124498537),(1089,113647919446372146884575288),(1090,6494024117452704669832),(1091,8191070527389791625366),(1092,8191322730068637335705),(1093,6715326495140123959319),(1094,1400645325454360590),(1095,30226244840626380884492294),(1096,247607957051759257103510880262),(1097,1896143544348737592),(1098,1693419988129865753),(1099,1071984269025738838),(1100,9298275992726473170974),(1101,132507124990001),(1102,1071980969685639343),(1103,19647258394225192691040270),(1104,1116976274834137143),(1105,1139543211440177346),(1106,999920077649698975),(1107,13872496542762075086873),(1108,13208332681418425950255),(1109,130857051480203),(1110,1139543212849643690),(1111,13724936101522781741108),(1112,96723400612527874823880736),(1113,139104597450972),(1114,7084261359569871495198),(1115,9335052415876587913410),(1116,999917328333758611),(1117,136355885498585),(1118,19647258430258388293386262),(1119,86871082655759),(1120,97025631923318544608460832),(1121,999920077649698963),(1122,130853629149326),(1123,2730433392477196206094),(1124,1103514963975757970),(1125,132506990731465),(1126,1135039063466459306),(1127,792357794553648545187936829472),(1128,139104396050608),(1129,14899765402),(1130,4206308054953573761042),(1131,13209008299979827855430),(1132,138548666589208),(1133,1139544860908855483),(1134,1071984267549343808),(1135,1000285777286411089550051131417),(1136,133605092835482),(1137,999917328870465671),(1138,8191349782456284315798),(1139,16175186156),(1140,299601136580997818730529767462),(1141,13872496542762007986201),(1142,93698650796001910482845718),(1143,16712106200),(1144,1914056233065988110),(1145,999899733328912531),(1146,684627416971264024),(1147,151046518514938761147261861910),(1148,136355885326525),(1149,12953551008),(1150,8191075032089131884683),(1151,1094477526070509718),(1152,1094477526070542490),(1153,132506990731457),(1154,136905573990601),(1155,119311374540951),(1156,1094496769738989718),(1157,139103120760986),(1158,16175128798),(1159,1094498969164882074),(1160,1585317652208025625),(1161,999917328870744214),(1162,8296213655892576140887563882962958),(1163,131955825467451),(1164,864777994169081871),(1165,26599578134303431016529942),(1166,157786093322272),(1167,122059885224090),(1168,6973675491067398676618),(1169,10551929440923711389721),(1170,1094498968359362743),(1171,134156727935186),(1172,16926990841650492131688462),(1173,11806479192865420607517),(1174,15089999657227778498594),(1175,1022428728394137754),(1176,1022432576684834975),(1177,1094477525197996179),(1178,1121528814340202672),(1179,1121528813870375088),(1180,1139516820946133145),(1181,7626978365444732549724533231452185),(1182,10551803340134145040406),(1183,6715317470896962609180),(1184,139104194674893),(1185,8191070525190499868814),(1186,87971601817742),(1187,130857051701387),(1188,1094477526070411403),(1189,1544765462205054998),(1190,102815746965565),(1191,1396214294534086678),(1192,1292563883072307222),(1193,16926990841650492131721238),(1194,136353804386393),(1195,106114684551321),(1196,26599578134303431016497166),(1197,1089968428347703360),(1198,26599578080260235488083990),(1199,26599578080272879938953242),(1200,869297544769020057),(1201,1589788262728417302),(1202,15906619595),(1203,106115221422225),(1204,5903665248452677296264),(1205,4612082370932482768925),(1206,999917878962176135),(1207,338951812232686770394820133109754136543246),(1208,69521425955105635693035714),(1209,12987629351754437197856),(1210,1004408280825692304),(1211,100617193570454),(1212,10551929453568162258970),(1213,3394597274164025098262),(1214,1892574),(1215,1121527164602958040),(1216,117657945710681),(1217,106115154436256),(1218,1139547611231781084),(1219,869298644481982494),(1220,122060556353741),(1221,9298276039463033012434),(1222,1094477526137757873),(1223,1121529912039489715),(1224,1974494),(1225,16712081644),(1226,1974508),(1227,9335174031209475530946),(1228,1094477526137757862),(1229,121509458231453),(1230,138554573168861),(1231,8818566106408933826770),(1232,999914579554689163),(1233,11437373169657520209951),(1234,139104530301141),(1235,869297544366366874),(1236,869297544366383261),(1237,851278747542053002),(1238,122606015725596),(1239,139104932995303),(1240,999887088878010507),(1241,1288055334098952214),(1242,36574286084320138514137113),(1243,101167352135815),(1244,116560246309013),(1245,1540347076943732758),(1246,5132056291677862923232846442594336),(1247,1974431),(1248,26599578134303431016529945),(1249,1540278906819895321),(1250,71938244396500788295458962),(1251,7626978369070845925781767211909152),(1252,849303339624973870246088081440),(1253,8191075032088662122631),(1254,8191327264457543041159),(1255,139104395731089),(1256,710650429111635222223405711385),(1257,11806749441829015650333),(1258,10551929449170115747865),(1259,122060555247643),(1260,9335174027360312295618),(1261,999917328870269063),(1262,9335169527061367455956),(1263,3394597262067853819933),(1264,1441187618913452057),(1265,1139516820409286813),(1266,1085473625686147217),(1267,1085498367919333575),(1268,7933018794883762348185),(1269,2908499),(1270,1085498367650832529),(1271,1292599619683541024),(1272,8191029988944757440598),(1273,309521583258879161472656015392),(1274,127005942538390),(1275,103375628089503363965288518),(1276,1071983720075436198),(1277,1950141653927059482),(1278,103366643826845),(1279,13873572905823675138136),(1280,869298093920854161),(1281,1067477921022230682),(1282,4575242941375634227228),(1283,1085473625417711761),(1284,1085473625417687185),(1285,7564079388915934544008),(1286,139104396042441),(1287,1139516821147566234),(1288,2810217875733432409342514072722948476901908512),(1289,9335119975917305544858),(1290,1949911),(1291,14352192925980401221638),(1292,1094492920508293259),(1293,122060555894923),(1294,122060556165259),(1295,71939646596776410427867330),(1296,120960373448843),(1297,534854176828931903333271257224),(1298,103366643761311),(1299,12618099930801560543254),(1300,103373709511025554413051926),(1301,124832142809185222264086550),(1302,1121515617918664857),(1303,1121502421899804825),(1304,139104932995288),(1305,71937949248593409650835594),(1306,11806479192865622130720),(1307,139104395952316),(1308,1139543211641413819),(1309,1139540462862344349),(1310,139103389196475),(1311,1089974476467519658),(1312,1094478076094898346),(1313,1139543761531543739),(1314,309521584144439989845096759330),(1315,842273746773524627),(1316,136904768684215),(1317,7969822190145161576593),(1318,16980516969),(1319,16980517040),(1320,71939314343690258917744775),(1321,9335174031209475358873),(1322,10551785325185745502233),(1323,139104932790485),(1324,87971601793166),(1325,1094478076094898330),(1326,8191264205815952941210),(1327,1139547061341593814),(1328,1288112508703596558),(1329,1139516821147631786),(1330,10551929453568162258958),(1331,121510599155912),(1332,106115489857689),(1333,133603213631627),(1334,8966117537701804040339),(1335,1121529913046376658),(1336,1094496768799236243),(1337,1139547611231740086),(1338,139104396099760),(1339,1121523315976691928),(1340,106113610752145),(1341,9335169527061703000269),(1342,136904701575321),(1343,43221496398194943306489878),(1344,1071957328373358734),(1345,8191178615430451536019),(1346,16926990841650492131713038),(1347,1085498367651061965),(1348,72846562326917117336158402),(1349,76473745654672369502593229),(1350,8781474434035964100750),(1351,9298280542513307263160),(1352,8191178615430451503246),(1353,1612413468148555814),(1354,132507124949168),(1355,8191322730068435910791),(1356,1585333595462623264),(1357,102816283967647),(1358,846779546028163211),(1359,6715331001493094449206),(1360,819742553758736438),(1361,562998336295403549),(1362,41376744821572619949709620148310319191),(1363,102816284008602),(1364,873792346357121158),(1365,12987624799770124148768),(1366,8781519470032237764750),(1367,102816283836555),(1368,102266796220470),(1369,544986136809275417),(1370,123615100291544634567647238),(1371,117269494144196338226946082),(1372,8781672607813335302286),(1373,122105197422654854925770786),(1374,999914579554689183),(1375,139100771664029),(1376,133605831155925),(1377,8781442908838572466311),(1378,103366643802266),(1379,9187451410349575798929),(1380,133606166700245),(1381,87421443268750),(1382,122060556288147),(1383,1094478076094660755),(1384,76472675500278829288685715),(1385,73450582312183234219262006),(1386,127005405601962),(1387,103366643761299),(1388,226513958699040),(1389,22747273274202588201253495161278071349269705785375),(1390,4827785482278861670450123736801302),(1391,8191228173170173534365),(1392,999918428382363802),(1393,6899906535768877908119),(1394,873796744135131270),(1395,8966135548799832473746),(1396,8486502191235264069775),(1397,8486502191235264069766),(1398,8486502191231237513350),(1399,133605831139506),(1400,2028404386888390116771249403281414),(1401,8966135551548611543186),(1402,1040432681274695830),(1403,64684099083895969310842941),(1404,70428415494743934782554306),(1405,130857387704518),(1406,8781668103664690380938),(1407,968376734960574611),(1408,999887088877944971),(1409,8523364152535621886146),(1410,16980517009),(1411,19647258430258388293517350),(1412,8781690634856228503694),(1413,134706416558269),(1414,1017935575335125146),(1415,8781690634858845749391),(1416,116009148244110),(1417,139101778206877),(1418,824246153117778006),(1419,599230082293228958457462407307),(1420,963870386017198219),(1421,2028404386283927224983282201542662),(1422,1089992620221554834),(1423,31133086873864435977625614),(1424,12617969311018801094687),(1425,1080960678330728584),(1426,105563720646689),(1427,8191142586633432514695),(1428,8191142586633432539271),(1429,71938244450550581296488618),(1430,824256600088977543),(1431,1135043461848514738),(1432,1085464278964977830),(1433,7084391984856363483200),(1434,999910180568653971),(1435,8781690634858845749382),(1436,1094505566838505638),(1437,1035945574924869696),(1438,1094505566905884838),(1439,130854300278954),(1440,999886538719502471),(1441,8191322730618527391891),(1442,73450730043779953600913542),(1443,96217938935951),(1444,968374537145409671),(1445,7932924197847889485967),(1446,127558852591782),(1447,968383331963191431),(1448,1094492917286953099),(1449,1139547611231781052),(1450,16175136944),(1451,136902151110816),(1452,1099011912359174291),(1453,549710667370013839713662861458),(1454,1071953480082661511),(1455,139104865853560),(1456,96218677125255),(1457,1071953480082710663),(1458,86745039788352008459059232),(1459,1135044011536875687),(1460,122060555919499),(1461,134705611301043),(1462,1139516821147680944),(1463,1139547611097522352),(1464,1139547607875936432),(1465,136905372844208),(1466,16980582641),(1467,132507124957359),(1468,133051510644766),(1469,139104597450940),(1470,999920077649698973),(1471,132507124990097),(1472,138549068783646),(1473,1089954680358510679),(1474,1071953480082833547),(1475,914317595573796894),(1476,1089973376754573478),(1477,139104127008798),(1478,1818799),(1479,127004197142558),(1480,9187478466036227449016),(1481,1044952773643403353),(1482,58639839069350577686372486),(1483,122056126210131),(1484,112163810410637),(1485,716156463526002742),(1486,12953264273),(1487,16175055023),(1488,1085498367650685073),(1489,235851418894368),(1490,1612345848116207654),(1491,100617260572822),(1492,1135033558256771143),(1493,71937986178116951829774461),(1494,101167351849095),(1495,864776894657339417),(1496,1949855),(1497,8191178615430451511449),(1498,9039904513996642492566),(1499,130302598029450),(1500,878304191180750906),(1501,846779546229465235),(1502,968375087236792473),(1503,16175169712),(1504,9298276039463032807607),(1505,626471715551056933326736081072),(1506,138554908754131),(1507,106115490054319),(1508,136902151209135),(1509,873801694353686703),(1510,1094496769738989703),(1511,123615100178952994481725446),(1512,999920077112828061),(1513,1932092074401251350),(1514,9039899958161688690720),(1515,122059885076619),(1516,8892402596457995296913),(1517,136903694819512),(1518,1094477526137757831),(1519,9335169510015715664027),(1520,1139547609755197624),(1521,11142585547498675355659),(1522,8781474434036232470663),(1523,8781690634858845888646),(1524,1022438075786420378),(1525,133051511185438),(1526,132507124949185),(1527,71938244446040934288015515),(1528,127004197232670),(1529,1135044011537268920),(1530,1135044011537260737),(1531,122608969900166),(1532,101167352111254),(1533,100617059246230),(1534,139104396001450),(1535,963870386016215063),(1536,83572547657757),(1537,7896044219949998620695),(1538,9150620988537844391975),(1539,133605092442262),(1540,1504242962169978911),(1541,12322888959833321889823),(1542,11437373169657520111647),(1543,869298093987979409),(1544,7261929653990899269770839247339551),(1545,8191075032088930541703),(1546,11806208974138932191257),(1547,113652014114619513727549472),(1548,1771099121151472033814),(1549,15975272211790069809183),(1550,138555110088899),(1551,1099011913835569335),(1552,1071953480082636935),(1553,8781523980780100255919),(1554,1950094376806318105),(1555,1824026575273435202),(1556,1441218405574606873),(1557,139104395952245),(1558,139100771704989),(1559,67102541172092063523791005),(1560,1837537374155546690),(1561,1040432681274515591),(1562,837770698042949747),(1563,7896048721899956518998),(1564,55012581810496695578968118),(1565,8191142586633432547473),(1566,1071953480082636939),(1567,138548935262301),(1568,963856090553622614),(1569,53337808931681921906118824081381146656),(1570,102816082411559),(1571,1121530463808970936),(1572,132507124736176),(1573,5903674262249740066958),(1574,9335137999663945719984),(1575,106394770402078996147396640),(1576,106114617417881),(1577,1071953480082833423),(1578,117570471175457090184601610),(1579,136904835776598),(1580,139104396042416),(1581,1693488165703065656),(1582,1837535175132258370),(1583,9335174027910940475545),(1584,1099011914708263090),(1585,1860004240370647054),(1586,15237276345301798739990),(1587,10588723865274101784601),(1588,133055268962363),(1589,9187523495984113320089),(1590,9187564028380759654553),(1591,9335174030111305908377),(1592,19647258425752038678929430),(1593,1433759),(1594,1139547611231649980),(1595,139104395665584),(1596,136905372844081),(1597,9298023807094353002650),(1598,136905372844225),(1599,139102582915121),(1600,76473265800571342513700896),(1601,102816283967627),(1602,8215084017477969459191774877818894),(1603,87421510402190),(1604,10551929453569168900127),(1605,128105454166166),(1606,1089951383434608765),(1607,139104396050625),(1608,8597160120635142447257),(1609,14206428078128464511811598),(1610,3793266213132243371059007497429006),(1611,5132066181898775980164975569346704),(1612,6899852485974870245406),(1613,9187577528183787102361),(1615,75264635376612656943825049),(1616,9187433423991565910169),(1618,103679292556995511779219723847342538329928913448217276317394272287),(1619,1121527161313214513),(1620,13208332681419566800943),(1621,136905372844177),(1622,120960373596314),(1624,1004388487199957022),(1625,130853628944519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576197,get4 s2576197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20d40158221013d 0xb9c0208ac70a8a 0x18541b7895e993b 0x241aa848b106e) (w 0x32742018a2d0a76 0x2edc2b3852301ae 0x12d40a2842b02de 0x15b418083031092)) (q (w 0x150229dc4d307d2 0xcdc3c182c10946 0x204c30685ed03b2 0x168c2d287990c7e) (w 0x1574394808314ca 0x6f4267853b0612 0xc3418c9703ba 0xc0a64ecaa50ada))) (q (q (w 0x2612651c5690856 0x13a2630c51d18c2 0x32be2b684a704e6 0x2c840fb84fd0561) (w 0x29f42518403044e 0xcdc3c182c10082 0x204c30685ed03b2 0x97c40388270c7e)) (q (w 0x1fec2d185a50f32 0x1ca43c580ef14ca 0x318465780830ada 0x2a9464e8ca30612) (w 0xc3418c97037a 0x29f43a64aa58ada 0xc26981d9145a 0x168c31f87470ada)))) (q (q (q (w 0x29942d2860d1026 0x318648c81bd0e3a 0x2a946308caf0e9d 0x15b40018683192e) (w 0x31865ba86ea954b 0x11842b68003154a 0x325e6378cae954b 0x11cc64ec4b70881)) (q (w 0x58c2b383030ad2 0x2afc239c457064a 0x1cb464486ee996b 0x25e416487b2996f) (w 0x32e620386eb0e52 0x17b43cc89790dd5 0xc2439482c9066e 0x10ac65c850f0ace))) (q (q (w 0x1baa65cc461028a 0x9e439482c90d96 0x322437546cb8606 0xb2419b85ed0f32) (w 0x1b2c18487291913 0x1b2e230878d1972 0x14e465dc495067d 0xb2419b85f10f5a)) (q (w 0x1b2a65ec4070ada 0x33063418cbf899e 0x20e415888cb1809 0x1da4651856904f2) (w 0x226c3fd4c058e5a 0x168c4038c050612 0x1bbc65b808301de 0x3016230856d0e5a))))) (q (q (q (q (w 0xb2464083091979 0x2dfc3654c81880e 0x1a0c0de856d1982 0x13d424b829a96ff) (w 0xdbc1ae864713fe 0x2c841f884690792 0x1e643d688270c52 0x3bc53284070b46)) (q (w 0x1b7c48c87530e3a 0x6f45bf874b0e8a 0x7a423086830a9e 0xc5528461196a) (w 0x232464e435d8ada 0x58c2b38c750ad2 0x125e55f8457064a 0x189a552c4ab06d5))) (q (q (w 0xb7c43d8171102e 0x327611b862696ff 0x21ec5bf8305102e 0x326a5bfc4cf05be) (w 0x326e16f8b7f0aba 0xf843e682df1941 0x15a42b2842908a6 0xe5426247cd8ada)) (q (w 0xbec4db86269943 0x15b46504ca382e2 0xbe440b8627196f 0x1bac0418ca3192a) (w 0x32bc64ac2df10f6 0x1a0c0de8c9b0f9a 0xb7c43d849703d2 0x15b400183e906ba)))) (q (q (q (w 0x31be63784e89937 0x4264dc4611935 0xa1c103852706c6 0x189a651c2bb057a) (w 0x15a46518101099e 0x21ec21581710ace 0x32762678c9c9947 0xc0c1438525102e)) (q (w 0x328e43d8ca3060a 0xbf417d89b70d75 0x1aee2b68171086e 0x84c300821500b1) (w 0x2f7415d83070256 0x21ec0de82871332 0xd5c1ca801080b3 0x82423884c91987))) (q (q (w 0x21ec2b682bd102e 0x13d43c24cc585f2 0x14c41f883ef06de 0x22b43c64cc7880e) (w 0x14c2664c471198e 0x1e2c3c68407144e 0x89c24a8cc9093e 0x168c12f87ad104e)) (q (w 0x332604181a50ff6 0x33243008b8b196d 0x36c0958101056e 0xc2423082f9198a) (w 0x6f443d856d0006 0xc1c1098c988257 0x1aec02c812b136e 0x118434181bd1946)))))) (q (q (q (q (q (w 0x16643d856d0006 0x21ec4218817101d 0x32dc267874e8257 0x84c40b82f9101e) (w 0x16436f812b0d76 0x32d40f48683037a 0x11842b680031936 0xd7416d835d10f6)) (q (w 0x4ae18e87fa80b3 0x1641aec45f0d1d 0x326e62b85449933 0x9440d18051045d) (w 0x16ec2c385a903f6 0x98455b863110c2 0x2a8c23482c304be 0x1dbc64d840312d6))) (q (q (w 0x20c3bc844b0df6 0x1c8c37286c905ce 0x2186174845f0e92 0x6f464c81dd03ae) (w 0x223a64dc68300b2 0x6940a3814901d6 0x17b420687990346 0x1b24041892b12d6)) (q (w 0x1de437287770c16 0x1dbc37d87490e46 0x75c22f81478eae 0x6f464d835d03ba) (w 0x1c2206c68300b2 0x167c2f64071864a 0x1dcc3ac8c968b3f 0xcea65bc45f1937)))) (q (q (q (w 0x2f3c62e459f8b3e 0x1e6431681a308d2 0x13b2665c5ed0bea 0x97c666c4cf0ada) (w 0x20c3b9859f199f 0x11243014cd18d06 0x317662e846899a7 0x68c0758bcf19a6)) (q (w 0x17d43cc862d034a 0x334418483370bda 0x182c37286c90106 0x1bec3a487230eee) (w 0x334634187570ede 0x1faa66ac315066d 0x33422edc2510bb6 0x7740eb8cb708be))) (q (q (w 0x1640de840d1932 0x1fd40828c8a881b 0x2f7461b4c8b85be 0x1de43f8848d186f) (w 0x326c0ee82df10f6 0x117c64c840d00b2 0x326602c868e891b 0x36c65bc7c911fd)) (q (w 0xa1c34180830256 0x21ec61b82128257 0x984621892b0582 0x151c3ba82870256) (w 0x1d5c3bc831d0896 0x1a0c3bb86fb0ede 0x15fc3188c5c8257 0xc642cf82c10492))))) (q (q (q (q (w 0x30de0418309062a 0x332c3dc8021049d 0x30dc19c87fb0bda 0x333c3b94c378106) (w 0x1dbc3ab81bd186e 0x1b940ee86c90df6 0x334a621c68303ae 0xc5418c8c5d8afe)) (q (w 0x842be8cd29997 0x68c12780ad0292 0x1fec2f687990f72 0x332e0418ccb0672) (w 0x1b940958c4318fe 0x32640ee81d70d92 0x1dbc37d87490eee 0x1a0c20681bd0eae))) (q (q (w 0xaf202cc48d00b2 0x15b416d827310ea 0x16622f8058881b 0x12362d282ed11e1) (w 0x1cba43ac5490d35 0x21d434348f18a92 0x326623086dc9887 0x1a4a667c4611701)) (q (w 0x183434b81d914e6 0x16942a5863f1026 0x22fc2b68a650b46 0x335e34386850336) (w 0x336662183af037a 0x336466dc4610cfd 0x274a66cc0590d06 0x6943cc84770bda)))) (q (q (q (w 0x3bc041844b063a 0x1c6c36e87430d82 0x1e2424e867293a7 0x18343c781d910b6) (w 0x97c3c9863f1026 0x15242a585a30b4a 0x3bc0418a650ff6 0x21945c08cdd8ada)) (q (w 0x25ca4e9c9d311e2 0x15fc39d8cd30936 0x21cc43581fb0582 0x25ce39c87330dee) (w 0x30340fd89370e75 0x1cf44b9825f0666 0x201c07783150632 0x29943cc86290b46))) (q (q (w 0x101430149378106 0x15fc669846912e7 0x1fec19b82610586 0x1e642f68629126e) (w 0x1b0404180ef14ca 0x1b7437b87330e72 0xbac2ac49378e36 0x15b40ec4cdf85da)) (q (w 0x183440985a30c7e 0x33860418a650b4a 0x1e2a671ca4f0f05 0x33846718a7316de) (w 0x152c66f87fb04be 0x2dbe63080ef0106 0x338612f8a4f0e51 0x68c3cc85ed0672))))))) (q (q (q (q (q (q (w 0x1afc041830d0296 0x274c49b8b6f0db6 0x75c0ee8683037a 0x336602c83af19b2) (w 0x17b434c8cdf105d 0x66c45f8a650f32 0xebc0de86870d0a 0x339623086da99c7)) (q (w 0x1643418ce319b5 0xb244014ce399b2 0x2dc2364803880e 0x1eb441385351642) (w 0x21ac30c85a304c2 0x20c20382c914ca 0x233a236c0ef0e82 0x15243cc87950bda))) (q (q (w 0x11b4432808314ca 0x339e527878c90d7 0x17b412f83370592 0x299466f87990ff6) (w 0x11b44358ce98106 0x98462e486b81de 0xce423482cf19d7 0x1e642f68629066e)) (q (w 0x20c186814b0346 0x1c6c396883b0d7e 0x21ac39286f50e3e 0xe14234486b875e) (w 0x17d42878c890c5a 0x25ac19b881d0de2 0x1b7418684070592 0x21ac35c86ef0db6)))) (q (q (q (w 0x336467181dd03ae 0x1641d78683037a 0x29cc0ec874c870b 0x32261c2868894e7) (w 0x152c3aa8a730ea1 0x18fc2b689190a92 0x169430688130b46 0x1b7c38e814b12f2)) (q (w 0x27fc615874e94e7 0x11242ff864906de 0x101c4af8469088a 0x1d2c5398753003e) (w 0x18a42d187ad0e8a 0x1b0c0a589790f32 0x7740eb86df0e3a 0x6f41c287311912))) (q (q (w 0x7e02c83af0d06 0xe162a284a70e79 0x8ba539c0590d0d 0x9440d180510b7a) (w 0x18c40fb85870b52 0xaf407680e704c2 0x4b44b78aa308d2 0x112c18e83850806)) (q (w 0x1ccc37b82df037a 0x2e221c2c6830106 0x151442085bd8436 0x322616f840312df) (w 0x18b448a8cd308d1 0xc642d34cd98b0a 0x17d419c833b062a 0x1cec0fb8ba499c7))))) (q (q (q (q (w 0x210424a849b1712 0x1cea5d2c2df0a8a 0x311c24a85071526 0x1a8628e87c30d42) (w 0x2344456849b08e1 0x7dc12882290d42 0x2e94096841f057a 0x190c671825f0e7a)) (q (w 0x1d0c6448cd90b92 0x6f408f856d070a 0x1bdc16f852d054a 0x77436087390e66) (w 0x1a0c0eb86dd0106 0x7c02c83af14e6 0xe162538544825b 0x1a8643280830485))) (q (q (w 0x15243c7856d16e5 0x21d40ee86a104be 0x21d634182df037a 0x152c1848c750d2d) (w 0x193c0cd88bf0486 0x6f42b681e908ae 0x21d4341819b05be 0x327a0f4c01f025a)) (q (w 0x210428e842708a6 0x152c184886718ea 0x29ce16f80830486 0x1e2c4208c910f85) (w 0x97c2a58a4f05be 0x21d40f481dd14e6 0x7c02c8683037a 0x21d666d81e9825a)))) (q (q (q (w 0x333c43a81d718c1 0x318a096c12d03d2 0xce444f85ed05ea 0x21d62d48c8483d3) (w 0x36c3dfc7bf08d1 0x7dc2bf82bd19a6 0x93c18a83190582 0x220a18cc3390676)) (q (w 0x3364332856d0666 0x199612f84070106 0x21d623488750c61 0xb3c55d857f19a6) (w 0x98439e8665066e 0x33642fa85c90632 0x20c34381dd0d82 0x1bdc3998739080e))) (q (q (w 0x29ce1d781bd0e82 0x123624682ef0345 0x6f40f4819b117e 0x1a6a549c19b117e) (w 0x97c34a8549149e 0x7c0968a731526 0x1232549c0590d06 0x20c0f44ba58106)) (q (w 0x19c446841e9974a 0x101c04182ef0346 0xc3419986d30d9e 0x13b2338c25f10ca) (w 0x1e342a4879516be 0x31742344ba58ada 0x1e6419b8629059e 0x52c66c81a30bea)))))) (q (q (q (q (q (w 0x1dac3c087030daa 0x293c3674c47880e 0x17fc1a689f698bb 0x318e55b8abb0c26) (w 0x11d623c84750a61 0x7bc0f8814b05ed 0x3174224847518c6 0x18a419b8469059e)) (q (w 0x179c3d688270bda 0x97c2d085a30f32 0x52c62e41f1880e 0x152c62381f10346) (w 0x19c40418ba50a92 0x7740f4825f04c2 0x1a0c0de8a731526 0x4b400f8059075e))) (q (q (w 0x1b740eb868683e3 0x25d40e8867e85ef 0x293414d447983e2 0x17c422487ad0dd6) (w 0xce442586f10a96 0x1b9c18684070a92 0x75c35c86ef0dc2 0xbdc0de847903ba)) (q (w 0x1641d7812d03e2 0x152452786f0825b 0x97c66d81d70dd6 0x7c402c82f7025a) (w 0x7c65298840825b 0x15242a587550ea2 0x1cc43a3801f05be 0x1d3a00fc059025a)))) (q (q (q (w 0x112414d82f7949a 0x1d543d6862908d2 0x15242a585a30f32 0x774361814b0346) (w 0x1d4c20389190d12 0x1a0c0de819b003e 0x1cc43a2874b075e 0x1a2200fc059025a)) (q (w 0x4b400f86df03ae 0x7dc16082bc803f 0x7a02cc24f0676 0x1c942d3401f88be) (w 0x90e0e48242825b 0xa6e1ad83550915 0xc7a23cc81f1819 0x15544f9423d847a))) (q (q (w 0x15a4148853a8917 0xa1c3f8453b98ea 0x4e41ef89b88b4f 0x88405245e78282) (w 0x2b6c077872e8dcf 0x129c277825f0ff6 0x20c0cd856d0d2a 0x207e0e481630d06)) (q (w 0x8a44bac5590d09 0xc24181830504f2 0x58c0e48683103e 0xb2430c481f8d1e) (w 0x29941648b649373 0x72420386850d36 0x27ce34780830d32 0x1c240fc683103e))))) (q (q (q (q (w 0x1c60b18cb508ae 0x1c440f82e713e5 0x129c3c140718d06 0x7dc0fd82270946) (w 0x207c4768250903f 0x204c2f687d704be 0x168c2d28799100e 0x23b60e480ef14ca)) (q (w 0x4b24f9c56d194d 0x167c44f82990636 0x1bd40e483050452 0x68c0288574825b) (w 0x39c526c5ed0f32 0x14b44f9812c94a7 0x3b4529412d8e5e 0x72444f87fb0672))) (q (q (w 0x4b418489f314a7 0x10447686f50e3e 0x5d404182e9023e 0x12641b949f382c6) (w 0x15d415480530752 0x7cc0d181a5015a 0x192c31f85850c1e 0x17142e486390c0a)) (q (w 0x167c44f824d125a 0xaa604182e90392 0x15b412f8b730ee5 0x8a427982a886e7) (w 0x1a0c18183050522 0x2932154c013000e 0x227c3fd833901ca 0x72400982a90612)))) (q (q (q (w 0xaa6341808305d2 0x4e402380d10ffd 0x16140d280db18aa 0x93418d85c90aee) (w 0x167c11482c3113e 0x1dbc3ab81c9060a 0x3ac52644998df6 0x227c3fd833901ca)) (q (w 0xdcc15484990612 0x1bec39187790082 0x7244f987570ede 0x5d4341808305d2) (w 0x396173852d02c6 0x115c24b80d115a1 0x7fc12040e581ca 0x1c043ca82c314a6))) (q (q (w 0x18642ac87670efe 0x20c0e48a651372 0x15545d185c881d7 0x7fe0e48a53049a) (w 0xccc2aa85530cbd 0x15d40298c0a8553 0x68c0d281ed015a 0x161c2d4860904a2)) (q (w 0x16dc23486310c52 0x72455d8ab7184e 0x145c40e41ed8106 0xaa40f68373859e) (w 0x1cbc41d872d03fe 0x3ac39286f50e3e 0x9e4148822909e6 0xba40e48303060a)))))))) (q (q (q (q (q (q (q (w 0x58c0ba86830106 0x3ae0098007196a 0x2aec2a38c270481 0xb0c3bf87010f2a) (w 0x17b42cd83370592 0x1fec2d18799104e 0x20c0e480ef14ca 0x18c402887d283ff)) (q (w 0x309c2dd8469045e 0x72455d8ab703da 0xdcc0f6c2610106 0x1cbc41d872d14a6) (w 0x7fc39286f50e3e 0x72400980eb0612 0x5d4341808305d2 0xccc30c40eb996a))) (q (q (w 0x17b418187d704f2 0x16943cc83091026 0x20c0e48a6503fe 0xc0c36c87e68483) (w 0x309c07687be8933 0x20c0e48abb03da 0xc24529837303db 0x151c3958c1d0932)) (q (w 0x1c7c397883b0e5a 0x3ac12087250dea 0x1a0c04182e90392 0x39465a816302ea) (w 0x34c43e842081d7 0x1dcc06d81390282 0x167c13c825f1252 0x9060e4856d0606)))) (q (q (q (w 0x504201848b08d1 0x1e6431681a501b6 0xc2419b85ed0bea 0x182c3bc80410482) (w 0x72407587230eee 0x32d40b186830106 0x39600f807101ca 0x88c10e856d112d)) (q (w 0x7c03880e501d6 0x1a0450b863480e3 0x69405680ed0d16 0x17242f185850346) (w 0x227c126829905a6 0xa9404181c90b3e 0x205c075c64f01cb 0x47c2b683050452))) (q (q (w 0x58c16f887b0a5a 0x31e452942418d06 0xc2434586810d2a 0x20c174856d0482) (w 0x906347868302ea 0x11c0298c0b0c29 0x2b406d815113ea 0x178c0d181a50b2e)) (q (w 0x172414c82d30b0a 0x227c126859f0c22 0x20c17481c90492 0x129c5474151854a) (w 0x97c442862707ca 0x47c182822902a2 0x84c143887b0a5a 0x54602081c905be))))) (q (q (q (q (w 0x189a121c0830485 0x292169c56d16e6 0x97c16983e580d6 0x205c43d83090486) (w 0x272169c04105be 0x1ffc035842180be 0x104169830502a2 0x21ec24b8241102e)) (q (w 0x58c0ba868305be 0x15b412f8baa82a3 0x18c42aa8aaa8483 0x1a6c12082490486) (w 0x1a0c04181c905b6 0x1c40a8868f196a 0x2a643c84241803e 0x90c31885470aaa))) (q (q (w 0x92604181c90492 0x92412f88851919 0x92436c880c8493 0x7241098287060a) (w 0x97c1f28c8c8493 0xb4c1f2880c85a7 0x924184824304be 0x205c43d8213050e)) (q (w 0x1a0c0e4804105b6 0x84a124ccb502c6 0x1de416d81c90b4e 0x54465a82410492) (w 0x1a0c00f816300e2 0x112c18e847680e3 0x724342867d01de 0x544532868482a3)))) (q (q (q (w 0x227a0a8c0830392 0x90604181c912ea 0x9262b484cf0d29 0xb4e12f8a4f0d29) (w 0x17b412483090672 0x10ac0d187990d36 0x1a0c04181c9028a 0xf962b6864e8493)) (q (w 0xc1413c82290481 0x91c3fd42418606 0x9241f282410612 0x724341808302a2) (w 0x546038868f05ce 0x15b42a785e91949 0x119440642418392 0x10d40e4856d0e5e))) (q (q (w 0x66c29d816f02e2 0x904020816f0856 0x131a120c1710392 0x5f2123c6cf099e) (w 0xa042bd8cd30096 0x1dec3c581f50afe 0x7bc0048013192e 0x4e41b180d68097)) (q (w 0xac20bec8350022 0x2464b875f0096 0x3bc161881f04a2 0x5f40048c970e52) (w 0x97c13087f7048e 0xbf41978339066e 0x104120830905f6 0x167440388130bda)))))) (q (q (q (q (q (w 0x16842d185a50f32 0x5c421b816f0346 0x72400f8145086a 0x1c40cd86830106) (w 0x23b4096404b82a2 0x47c2a780830082 0x1cba096c54f065e 0x23420bec1c90c7a)) (q (w 0x23b439485ef04e6 0x12c096817d0082 0x54403886830106 0x326c430404b85ce) (w 0x7240cd81510096 0x15a2025c0710d06 0x1a62096c683197e 0x4b20a8c1c9105e))) (q (q (w 0x17b421581510612 0x68c3cc8629189e 0x7243418083028a 0xc743ca412d8d0a) (w 0x15b450881ff0da6 0x30120bec1c90336 0x5f466086cb1902 0x226a0bec1c90d06)) (q (w 0x284465c8ccb1982 0x1afc41d872d08d2 0x5f439286f50e3e 0x68c3cc8629025a) (w 0x20c0e4856d028a 0x12c038819b0d06 0x1a443328698825b 0x54433e86950d02)))) (q (q (q (w 0x204c2f6859b0fae 0x168c2d28799104e 0x20c0e480ef14ca 0x1b2a0a8c6850d06) (w 0x172466087d71136 0x1cb466c8a110bea 0x1bd438f86bf1076 0x4b40a8817d0e4a)) (q (w 0x1a0c04181c90ada 0x4b602580710336 0x12c0968cd1028d 0x1c434181c90336) (w 0xaf401385e68097 0x18d2096c101136e 0x15b4075414782e2 0x14b40a383050452))) (q (q (w 0x31ba075c32f0d06 0x1a5431a84a7001a 0x15b4072815184be 0x21ec2968683023e) (w 0x396182822905be 0x39418481510485 0x47c2b6814701d6 0xb7c096887b0d06)) (q (w 0x39600f80710096 0x3ae2a387f91019 0x17ac49286250c4e 0x15b421a8171086e) (w 0x1174220414790f6 0xd641b1835706c2 0x5f637f801082a3 0x4b40a3887b02a2))))) (q (q (q (q (w 0x2dfc3e641ef85be 0x26c5db8cae83eb 0x150a0ffc0970c4e 0x325c64a855d18be) (w 0x10412f81ff001a 0x7bc0fa83090486 0xb7c43d812d01ca 0x66c34181c9003e)) (q (w 0x51a072c04b00e2 0x24ac3ca4147825a 0x51c16085570da6 0x1e642f6819b0ada) (w 0x51e0e481450346 0xb6c0b786bb1945 0x1a0c041801f028e 0x21ec096817c828f))) (q (q (w 0x3940a38151003e 0x1f820a8c0710096 0x15b40a88c7b050e 0x12c07281470392) (w 0x14920a8c19b00e2 0x4b443d8305193a 0x7243418213050e 0xc24169824282fb)) (q (w 0x33220bec68302fa 0x331406d82b70082 0x5f4651830905f2 0x7242b68213050e) (w 0x33642fa417d8d06 0x54416d817c83df 0x1c400f80e5028e 0x1fc43bc40e58096)))) (q (q (q (w 0x1a3c64b8772828f 0x5c41098287028e 0xb7c43d812d0ffe 0x30da0a8c7590392) (w 0x1ddc63f81c91996 0x1dbc37d86c902a2 0x1b240a8812b0eae 0x7c038804b01ca)) (q (w 0x1cf2025c1c90d06 0x2a92038c78f0a92 0x3962a285430a46 0x152c408412b945a) (w 0xc3c66e41518c4a 0x24243880d106e 0x1d0a0bec1c90336 0xce423482ed0aaa))) (q (q (w 0x50412f8403049a 0x25c01c802b014a 0x20c0e4819b0cb2 0x9441a41f58d06) (w 0x60c516813d0286 0x7c0fa413d80de 0x17b42d288131886 0x5140d187990c52)) (q (w 0x12c0e486830106 0x12942a241f582c2 0x7d20ffca2d06d6 0x5840ae817d027a) (w 0x12c1d78c430336 0x4f6173801f0d06 0xd6c006835715f9 0x65a0fac56d02fb))))))) (q (q (q (q (q (q (w 0x7fc03842418656 0xcac0ca80d303ff 0x7fa123c24100de 0xb9c123845508a2) (w 0x7d400f8c43027a 0x72466b413d8096 0x91e2b684c483ff 0x134c124c2e70255)) (q (w 0x58421b8239048e 0x4dc373424783ea 0x32b209bc7c31082 0x1bc0c381370786) (w 0x4de22b812b06d2 0x1040378a2d0285 0x115c09b80d10326 0x4f40ff824705ce))) (q (q (w 0xebc341801f03ea 0xb7c63641378096 0x61e2b688e6827b 0xdac06983e10329) (w 0xcac2a285430956 0x4aa0fac2df145a 0x86c3e1412b85be 0x4a415d82bd0526)) (q (w 0x205c008806d0326 0x4a622d82df12de 0x3dc15e82190271 0x542094c12901a2) (w 0x546004800d001e 0x203209ec13d0d29 0x3400788110a92 0x4f609e81938012)))) (q (q (q (w 0x9041d081870d29 0x205c404813d08aa 0x1154120413d8326 0x202409e81f500de) (w 0x4a209ec193102e 0x4ac40b880905be 0x15b409b813d02fa 0x274a094c04b003e)) (q (w 0xebc0e486830336 0x16146708ce2826f 0x1bd435f814b0346 0x20c49b8b6f0e4a) (w 0x1a0c0cd811f026e 0x14b402583af0392 0x151c39f41378252 0x90c63c873c827b))) (q (q (w 0x15b43a186c1063a 0x1e3a0c3c2df0d06 0x1a8412f854916e6 0x724341856d030e) (w 0xca42b4418785be 0x4ae095845309aa 0x1cf4095800d1771 0x1114194856683eb)) (q (w 0x1e64201862908d2 0x1e2c0d1851d1082 0x7fe0e4819b0232 0x152c0ff817d0255) (w 0x4b40c381f50106 0x15b4094813705be 0x4a60258683003e 0x4ae0e4846d0e35))))) (q (q (q (q (w 0x17b43ca8cdf119d 0x20c53287990a92 0x1a0c09588f10392 0x3bc6744137875e) (w 0x39c58d417d8392 0x1fec44f82cf01da 0x15a42878309103a 0x72439484cf1166)) (q (w 0x20ec38f86f50e4a 0x5f467080830e5a 0xebc341812b08ae 0x724341886b026e) (w 0x4de460833a8257 0x1620bec06b0135 0x17dc2c385a914c2 0x294c2aa84690c62))) (q (q (w 0x16604181c91546 0x61e20381c90551 0x7b455d844b10e9 0x61c1b980830392) (w 0x72420382a500b2 0x161c18c823c80b3 0x1cf20c3c1c90bee 0x11142b481ed899e)) (q (w 0xb3c0c3863108d2 0x1bdc0e48309026e 0x1d0c04187390e66 0x294c0f78338830f) (w 0x7240418407030e 0x1bdc399873900b2 0x16a4530840c830f 0xc7c14f85350cce)))) (q (q (q (w 0x1bdc0e486650666 0x101c04187390e66 0x7be343873d04c2 0x39c15e8be30af5) (w 0x68c0d280db01da 0x14c20fac5870b52 0x13bc2ff8495079a 0x7d4318866708d2)) (q (w 0x15b416082cf1576 0x97c0e48083080e 0x17c43d6888283ff 0x7bc0ffc1ff066e) (w 0x1640c3825f0e7a 0x1ccc39c8741080e 0x1660e4856d0dee 0x90a0c3c1c90919))) (q (q (w 0x1a0c041818705b6 0x15246738794830f 0x1a0c02c818704be 0x7240f48682830f) (w 0x8f61e68a0483df 0x18a429a88af08d1 0x68c2d187990f5a 0x16b432a854b05de)) (q (w 0x90620387030f02 0xbbc28787b30345 0xccc12084570ace 0xc24338830b061e) (w 0x20c13084070392 0x1dac0ff878e8483 0x7242b687030f02 0x27fa0ffc25f080e)))))) (q (q (q (q (q (w 0xf241e683ed06de 0x199c2348cd3089a 0x7d432386210c62 0x2aec2c5857f0bfa) (w 0x98420382c1059e 0x11a20fac1c90106 0x17d43168cd9047a 0x101c0fa8337103a)) (q (w 0x1bf20fac1c90106 0x293c3af423d949e 0x7d4527877a8487 0x15240ff823d0486) (w 0x61c0f7825f0482 0xebc094812b00b2 0x292a025c6830096 0x15b4431405985b6))) (q (q (w 0x12e22f804a8253 0x4ae42489b70021 0xac20c3c4cf0a49 0x15b460841ef911a) (w 0x7fe50f8a7683eb 0x32aa11ec0410271 0x22fc37582418ada 0x7ec474424388c2)) (q (w 0x9e41148bf10dd2 0x1ae40b18303060a 0x1bc437784071546 0x118437286dd0db6) (w 0x32ec24142438486 0x171433f86eb0c7e 0x1ba40fd836f049e 0x1b9436d86f117e2)))) (q (q (q (w 0x1a0c121856d08c2 0x15b458742438096 0x1ae40e68136848f 0x1bbc65a84070592) (w 0xa7e1cf809c826f 0x33943728c61026d 0x19f209bc04b08c2 0x4dc64c42a9839a)) (q (w 0x4aa09bc04b0486 0xb7c43d86e30f3e 0x205c008412b88c2 0x1b640b18303050a) (w 0x1bbc2038aa30d72 0x4ac37286e30de2 0x210c300412b88c2 0xb7c43d8497025a))) (q (q (w 0x40407b8600825b 0x29041438237174e 0x90c5c585248487 0x12c230812b025a) (w 0x12c09b8c99003e 0xb9c1c2412b88be 0x4de2b68c48825b 0x4dc3718a2d0259)) (q (w 0x1f12169c04b026f 0x1ba41b781fb1102 0x1bbc164840717e2 0x15b437882d30617) (w 0x1a0c37586db0dca 0x1bac527825f0096 0x4ae025812b04be 0xb4e16484070a71))))) (q (q (q (q (w 0x25aa187c5b3156d 0x2240d84319839a 0xcbe313831f81f6 0x2faa095c4610255) (w 0x118436e86f10486 0x61a199c12b0096 0x1b743758c610486 0x12c095833308c2)) (q (w 0x9cc33f412b88be 0x61e02586eb026e 0x1744078804f0af5 0xabc3d085f3015e) (w 0xde437481fb0fd6 0x14d444c85150dda 0x17b42f8881b0f5a 0x1bbc1648407066a))) (q (q (w 0x1b5c1848683030e 0x1b9436d86f10dc2 0x4dc375404f8096 0xc2c027825f0096) (w 0x1bc4027825f0dd6 0x1a0c2b686e50db6 0x1b4a027c12b0096 0x118402740f1927e)) (q (w 0x4de23086ea809f 0x1bbc0e68cbd0cfd 0x118437286db0d72 0xc24025813716ea) (w 0x1545db4243864a 0xc2e27680a50146 0x90c64c43338082 0x117c027812b0096)))) (q (q (q (w 0x90e02586ea809f 0x107410a85290571 0x129c09684ef0a82 0x13c12182df0ada) (w 0x25245f5412d88c2 0x21ec0b186010de2 0x1f2121c2db102e 0x1ae40e6896b0582)) (q (w 0x1bbc20386f10ada 0x1184372867f0486 0x13e027804b025a 0x19fc37582730665) (w 0x13c23083250ada 0x3264095801f0096 0x1f1a00fc45f0096 0x13e37e877b0ebe))) (q (q (w 0x11840258b81003d 0x1bb45c58b5280fb 0x277c35c412b8a96 0x133c2b4844508ae) (w 0x1baa096c4070dd6 0x1bbc096825f199a 0xba41d7804b0256 0x4ae230807d003e)) (q (w 0x97c3d082f1160d 0x1f1424a86eb11a2 0xde437481fb06de 0x1b6c164854b0dda) (w 0x2e1a096c6ef080e 0x202415d844101ee 0xb6c40b8b6b09fe 0x15b422b84c11166))))))))) (q (q (q (q (q (q (q (q (w 0xca426783790dc6 0x152c37682e90dd6 0x12c3418187025a 0xc2400f82e9075e) (w 0x117c230807d0256 0x126c2b681fe803f 0x1f625387c28097 0x1d3a025c04b0e9d)) (q (w 0x2f4c2ef412b935e 0x15b448c81d8825b 0x22b43a741878dbe 0x1d1c12441d98ada) (w 0x1834320818683ff 0x61e310861d0b0e 0x7fe2b6894103fd 0x210432282c11835))) (q (q (w 0x7fc23584711952 0xfc420184070ea6 0x1d340fd8b3b030e 0x1c7436f80ef07d2) (w 0x90e22f874883ff 0x19040fa41ff83fe 0x7bc2ee82290c1a 0x7d607781fb0562)) (q (w 0x10140fa80b711a9 0x3bc59d83f107e6 0x117c3a48919030e 0x1d2c0ff87550a8e) (w 0x1c2423086df0e8a 0x2de00f871d0e9a 0x7c3a3845f0096 0xdb42b68afa8097)))) (q (q (q (w 0x9e415841878752 0x4ac3aa41f58602 0x12c23787510a8e 0x14c2025c01f016e) (w 0xfbc27a812b85ee 0x29942d187ad104e 0x1b0c07784070386 0x1cc422f8cb50e92)) (q (w 0x1d3a0ffc7530a96 0x7fc3a882e90996 0x1c7436f87091232 0xfc41d281868493) (w 0x168c2d288270c1a 0x32d436181c3122a 0x101c12487310a9a 0x11bc22f874901de))) (q (q (w 0x1be42a781ff0ea2 0x246436f871d0e8a 0x12720c3c7530e12 0x7fe2b689f9042a) (w 0x15b40ff849f0ce5 0x1d443a7845f08de 0x12c0c387550a8e 0x12e05b801f08c2)) (q (w 0x251a05bc4611231 0x205c43d880f046e 0x15b42a5873105b6 0x7c02584710ea2) (w 0x21ec535880e830f 0x1d542a4873117ba 0xb7c3a381f103ff 0x1d3a0f8c04b003e))))) (q (q (q (q (w 0x3dc40783950ff2 0x762124c56d0202 0x76640982510452 0xeac283850f0255) (w 0x764331861d07da 0xdbc12482bd03ee 0x1d3a095c4070e9a 0x187432081d991ae)) (q (w 0x9263a6836f07e2 0x93c12f8a4f0e9d 0x7dc24286450b0e 0x11ac12480db057a) (w 0x101c3a6836f0256 0x2dc3a982db03fe 0x1c24025818703e2 0x2de00f8243003e))) (q (q (w 0x3062095c1c30d85 0x824248418784be 0x12c05b856d0936 0x7c645837d0e9e) (w 0x2dc16f8c330bb2 0x209c4dd41f18096 0x6942b085a31442 0x8dc06d81c3098e)) (q (w 0x27d436183951086 0x1d5443d8cb5101e 0x30cc2a585470e62 0x101c3a880b70096) (w 0x1b7c0f887530e92 0x7c38484611232 0x7c62a58730803f 0x117c02582db003d)))) (q (q (q (w 0x15b46198be6803f 0x2dc00f846f0096 0x2de2a48730803f 0x117c02582db003d) (w 0x12e0af880e803f 0x68a0ffc1c30d81 0xb8432942498296 0xcce0e1867c85ef)) (q (w 0xcd63a085490f29 0xd860828a231779 0x19fa1b9c1e3140d 0x20c36e43338666) (w 0xe1617b801e86f3 0xe1434a8a79003d 0xe860e1893c870b 0xe1403481e31885))) (q (q (w 0xe140f18695003e 0x15243c94385803e 0x4f43a143e18a96 0x77c1a3413d87c2) (w 0x15b463e43e18642 0xc5ce835c87cb 0xb84527856d0692 0xe1c2801f04e2)) (q (w 0x7c0018b9d0d29 0x26dc07b80108007 0x73c3a7401f8576 0x71c35343858d62) (w 0x73c34f44058392 0x9bc0f2440d8392 0x71c0e1869c83cb 0x1a7c0e586b8883b)))))) (q (q (q (q (q (w 0x2ce43c1441d883a 0xdb41b7878b0fca 0x1cf408c86510a96 0xc35882a50ada) (w 0xc8c0348773048a 0x1cf42a5878a886b 0xd140f2834288a3 0x7961228003086a)) (q (w 0x160c21ac36f0f05 0x792232c08308b7 0x1baa0f2c45f05aa 0x7960f2806980d2) (w 0x1a52236c4110e81 0xd0c0f0847784e2 0x79419382d5068a 0x120e2b688dc83cb))) (q (q (w 0x90a243c21d0446 0x2812246c5a913aa 0x4a4254836b078a 0x1d3c34482730906) (w 0x1d2c3a2854f08d2 0xc36f84050e8e 0x4a420482428253 0x1a9c0ba848d0c62)) (q (w 0xc0f286df080a 0x8941854129848a 0x1d3c34482730906 0x79409481e70ada) (w 0x259a094c2450006 0x300433e41e583b6 0x4a623081288617 0xaf40d681af0145)))) (q (q (q (w 0x9cc241821b044a 0x1a92241c74f0d12 0x2754378446d88da 0x117c4aa448d8d6e) (w 0x117c6208778892f 0x32c44ea869c898b 0x914001848d0896 0x145622586d28997)) (q (w 0x148e3c7844b0d9d 0x14a6352854b0d65 0xb541a1826f08ed 0x1adc204877888ef) (w 0x145628a87948a77 0x1dca2aac0830345 0x2d5a2abc6b10812 0x1a522acc26f03c2))) (q (q (w 0x162e2ac856d18fa 0x14c42cbc5490e81 0x110425985070a1e 0x1eb441383ef0756) (w 0x1a6c06d81a50b46 0xaf45c488bf06ba 0x125410d817f03c2 0x9c427684ef0692)) (q (w 0x11dc19082d50ada 0x162c24b8469088a 0xd221aec2450006 0x1a52298c26f03c2) (w 0xd7616a853106ba 0xaf40fb82f504a1 0x6940d180db1806 0xd7431885870b52))))) (q (q (q (q (w 0x11dc19082450006 0x117c16a8531117e 0xd7616a85310cfe 0x162e23483e50a45) (w 0x1de2265c4cb0989 0x2d9c15e448d891a 0x84c0d2828701b6 0x16a42aa81450106)) (q (w 0x261c16a858b0c62 0x162e23b835d065a 0x162c5c984a70aad 0xb54122800308be) (w 0x266406d8cc68b17 0x125410d849f057a 0x148c16a856d13da 0x313c2d187ad104e))) (q (q (w 0x11a426285150996 0x125c23b835d065a 0x125e12280030b16 0xa1c3ba89d50d65) (w 0x123416a85470426 0x16a42aa814508be 0xcb44c384970c62 0x914001847706ba)) (q (w 0xd763d184688427 0x123633f81c70cf5 0xb54109841d0a62 0x84e23082450006) (w 0x125e35881cb0d9d 0x1d52262c0b70ea9 0x127c3da44cb8a92 0x1d3c1b68b3b0ea2)))) (q (q (q (w 0xfa448c85830a8e 0x1a9c3aa86df0812 0x4a410986df080a 0x84c12182450006) (w 0x121c24142438252 0x4a609482130486 0x210456084ab0845 0x12ec49242138f86)) (q (w 0x90e33580c11266 0x2f742b782bb022e 0x4a44be4483850e 0x71c23244878662) (w 0x133c26044658812 0xac47f452389b2 0x162e0418b1e8a63 0x166e19881291321))) (q (q (w 0x15bc4c884df08c9 0x2baa232c3310252 0x167615e8401006a 0x11140d087bd06b9) (w 0xd76221843b028a 0x63421e83bb0d1d 0xd0c1968a0902fe 0x63616a82710692)) (q (w 0xcc409484650ee6 0x1e6456c87968b3f 0x11145c881a106fe 0x238421d835d028a) (w 0x36c089810b1986 0x16861dd897d0b3a 0xcc409485a785aa 0xcc4094818d0b3e))))))) (q (q (q (q (q (q (w 0x63623281c7023e 0xb544c885a70905 0x47c1988129031a 0x151c3c5418d838e) (w 0x166c0c684838f1e 0x167e2a38778831b 0x1dca2d3c3bb0b39 0x168619881290b42)) (q (w 0xeec57784b906b9 0x36c0e3811f0ee6 0x47c2d082d9056a 0x15bc2cd8465038e) (w 0x1dca2d0c3310252 0x169e19881290b4e 0x169a2d6c9170e79 0x1684243859b08ca))) (q (q (w 0x10041c084248b43 0xb542d0438187fa 0x17402b809e884b 0x8540088cc3087e) (w 0x206414982b90432 0x1e643148469088a 0x44c08586951366 0x15e198812901b6)) (q (w 0xaec2ce866b0525 0xb54198812900ae 0x16f433c40578ee6 0x15c20187a305b2) (w 0x166c23281c7023e 0x149a02bc487084a 0x1e42212c8bb176a 0x9bc34a44658a96)))) (q (q (q (w 0x15c2cd82d516da 0x26443754057831a 0x15e02b83310252 0x63635285490d6d) (w 0x1ac2243c59b0d29 0x259a02bc0570b36 0x15c16b869503c6 0x11943a040578b36)) (q (w 0x11965bc86dc85af 0x131a2cdc7ed0499 0x794243459d8862 0x214580405780ae) (w 0x168608689ca890f 0x169e5a581110371 0x2b022d9c16b180d 0xeec5e68381133e))) (q (q (w 0x15e16a80568b6f 0x222a2dec45f1799 0x13745ec45d9854a 0x127626d849c8bc7) (w 0x29420e8c1d11895 0x74c47e45e78ada 0x121e23084868bd3 0x2cfa2f7c0c31775)) (q (w 0x138c13d45f389c2 0xa862b682a084f7 0x29722d3c4630b4d 0x7544a245fd91a6) (w 0x18d627086748c0b 0x4231ec061162d 0x2522083c10d020e 0x16dc575464782d2))))) (q (q (q (q (w 0xeec4ed45b78776 0x193e005863c8c97 0x1ba2329c163134d 0xdbc39d465586de) (w 0x198e2a586dc8cb3 0x1a1a332c0830b05 0x19ce34b86718a96 0x24f233ac54b0d49)) (q (w 0xd64283467981c2 0x804270884e8d03 0x1aee14280108d43 0x1a0a365c4070e6d) (w 0x1b6602b86d7971a 0x83c271886904f5 0x1bfe02b86828dcf 0x1a0a261c4e10985))) (q (q (w 0x101c3bc473789c2 0x1e862a3878e8f3f 0x1b423d9c3bb0875 0x18da3dec6b3037e) (w 0x152c39d47bf85aa 0x1f362a5873c8f8f 0x1f4e3c684070ee5 0x1b2a3ebc54b0e81)) (q (w 0x1f8616b840718d2 0xd223f2c6cb0e81 0xe541ae47ed84c6 0x8045c247f18776) (w 0x9644e28b509013 0x21c61e481f80ce 0x142c1ee8380906b 0xefc53682890216)))) (q (q (q (w 0x101420686de9077 0x1cc40e786a490c3 0x21ae1438cb690c7 0x90c3138647022d) (w 0x1c4241856f10d6 0x131c58684d68907 0x11c40b88395046e 0xa1408587ca89af)) (q (w 0x135e26b86268c8f 0x189a43ac4830c8e 0x120c43a883b14d6 0x1b7c4328ab290eb) (w 0x58422286dd0d3e 0x444470843b06ba 0x189c2db839501b6 0x1b6450a83bb1076))) (q (q (w 0xd7643a8483027a 0x23cc08889b110dd 0x1b641ae81bd10c2 0x85c523435d8906) (w 0x135c241c0f710f6 0x75c41f44d786ba 0x1bac0ab8bb28b6f 0x20ee0e681c90d9e)) (q (w 0x120c53585eb1781 0x250a1aec35d09ae 0x17a431344d7811a 0xd761ae8070907f) (w 0x1f2614287c9148d 0x12a437c2311905 0x1b7c0e186c302b6 0xc94617404b9666)))))) (q (q (q (q (q (w 0x8a4184889e90eb 0x2c5a440c3070606 0x2524441c00b072a 0x111450e4885820a) (w 0x223635d83029117 0x225e0b281570c5d 0xc14184888b1565 0x1b643a786b1046e)) (q (w 0xd8448584149117 0x8dc55f8aeb0766 0x220c15e8219001a 0x222c44282db10d6) (w 0x12dc2b1436186ba 0x11142878885887e 0x222e1688ab3103a 0xc2444584830d61))) (q (q (w 0x191c44683070fa6 0xd84313800f050a 0xd7636c874f06ba 0xd860b8816f0c4d) (w 0x20ec1c2435d86ba 0x1b643a7835d037a 0xeac222897a86bb 0x4e2241c443087e)) (q (w 0xeba323c0d103ba 0x20ee201840707fa 0x1552095c12b0dbd 0x155619c85ed0f32) (w 0x41434f87f10a51 0x20b438c47f181b6 0xeac22284690c52 0x110c21f83af0fa6)))) (q (q (q (w 0x152c3c5839511c2 0x222e3c1835d0e7a 0x1bf42aa8ceb08d1 0x18a4186877b0ebe) (w 0x155604181a30f32 0x1f4c3f885ad15d5 0xcdc61482cf0aaa 0x20c0d187990bda)) (q (w 0x58437586cf061a 0x1a0c445814502d6 0xd7439e86d90e9e 0x155625c856e82c3) (w 0xa241e0850d0886 0x189c39e854b0f16 0xc343e8881c8fe3 0x57428586cf0a1e))) (q (q (w 0x32441d854b0f16 0x189c3f880c70182 0x1cf436c874f02c2 0x2a0c41f416186ba) (w 0x72436786950dd6 0x1d3c0b081bd039a 0x8d44a341618db2 0x5821aec4e1061b)) (q (w 0xa141834161971a 0x72435c47d18466 0x10f2095c12b039a 0x72430046b988ae) (w 0x4ac025815b0fe3 0x1fc63f8880e9077 0x20d241fc0410c8d 0x5843c6483589c2))))) (q (q (q (q (w 0x13241ab801082c3 0x20223e8c7d10466 0x80412b480984ce 0x226626e82671117) (w 0xca2456ca9d1119 0x152432c417582ea 0x32428646599752 0x111421d40c9818e)) (q (w 0x26440b048af8756 0x230604183989177 0x225a467c1cf0cf5 0x12e0258169039a) (w 0x20ee095815f1075 0x1d4244bc1cd0c5d 0x1a22468c7310a96 0x42c60348d58552))) (q (q (w 0x237610e825a91af 0x2c5a0ccc1630331 0xfea473c00b02e2 0x2bb2474c35906aa) (w 0x5c421f48ed8216 0xef446148f18726 0x8e2ec802291fb 0x286a2ecc10f1395)) (q (w 0x1cc04e492b82d6 0x5940b48626926f 0xd640078ae682cb 0x216438e493f86b6) (w 0xbc01583fe90b3 0x251e0878ae49287 0x1e724b5c2cb15b9 0x2d5a4b7cc1501be)))) (q (q (q (w 0xc2b7497584e2 0x267e26c8b7292f7 0x1f8a3f6c2e10fd9 0x9b412d49a786ee) (w 0x26e641281a09363 0x8b224ec26d0939 0x3e409d422d8ada 0x44c4e649bb81a2)) (q (w 0x272e2678994938b 0x1a22116c4cf0459 0x1f7c3a749cd919e 0x274e379833a8fbf) (w 0x2a524edc26f16ad 0x84456149df89b6 0x2226231888893e7 0x22224fac26d0d0d))) (q (q (w 0x217c2e0488982ae 0x281e2f488f493f3 0x1af627182050d79 0x56e0af815b0021) (w 0x95a504c0df1365 0xc245954a118442 0x25c250bc33704be 0x1ca21eac3d507b6)) (q (w 0x1cf24b8c78303f6 0x8b40014a1b89e2 0x209641289b29447 0x1b3a50bca170675) (w 0x72436d4a47839a 0x29360ed86949497 0x29021b8c21d06e1 0x1fea520ca5b00c6)))))))) (q (q (q (q (q (q (w 0x2cfc15e4a518612 0x29762b68a538402 0xadc008802b04b9 0xac5f24a61850a) (w 0x29ce12c868294db 0x1b6a340c35b0d01 0x7ba011cbff0046 0x20a41f941ef83f6)) (q (w 0x1ba430c872694ef 0x20544694a798ee2 0x2a3e10d8b30902b 0xcda207c40f0c05) (w 0x2b8c12a45998b32 0x23b2301c23102e2 0x87431b48ed88be 0x6de0db81a49527))) (q (q (w 0xf3e1e780a9111d 0x2b4028802115e1 0x6940d1824f049a 0x8614c85a90b0e) (w 0x2baa028c4db1269 0x6d2056c0070cd6 0xce2126c15703a6 0x862fb833b0042)) (q (w 0x37409080a90341 0x3765fa87848153 0x2aba11ec2e10479 0x22c4475429982d2) (w 0x168c3cc87ad0bda 0x17b44e3488f85a2 0x22c62d187990f5a 0xa0a49ac3910825)))) (q (q (q (w 0x1cfa28dc51b0ba6 0x171c3c245d38466 0x6941f8807506de 0x18c431485a9105a) (w 0x1e2c13386a0938f 0x1894238830c952b 0x15b43ec887b15ea 0x2a8e06d8bfa953b)) (q (w 0x2a562a78a950279 0x2a96119856d167d 0xc243a8825f14fd 0xc14507827b0b8e) (w 0x36c186817108e2 0x1f6443d8a9d0c4a 0x8cc2b68765154a 0x17fa13dc4610dda))) (q (q (w 0x3844e389110892 0x1b4413d86b31706 0x2afc2d887750dda 0x1d8c3be845f08c2) (w 0x8cc1748a950f26 0x1d444ad83e084f7 0x70c0e486b30da2 0x1184376827b038e)) (q (w 0x1b444f1875084f7 0xc360de81c30392 0x1e44070888f0349 0xb6c16e80750d66) (w 0x1d44100863704b6 0x1dd42b684570f7e 0x1184376830d08be 0x16621f0c27b027a))))) (q (q (q (q (w 0x18dc12d82c100ea 0x1d44433856d0402 0x52c09e830d0f7e 0x1bb439f83e10da2) (w 0x9ec549827b08c2 0xc360b6843e84f7 0x1a221f0c4611105 0x30418345998116)) (q (w 0xa1415d85b1850a 0x124e27184928ec7 0xaea3bec2311189 0x56c24c47bf85ba) (w 0x126653b81a682b7 0xfd625383f509dd 0x1a0a433cb750ddd 0x2014128488384ba))) (q (q (w 0x126c26d829a900b 0x21663798858938f 0xc424f1c1c513a9 0x7144b74311899e) (w 0x29fe10082a092df 0x3841f74a9385ba 0x91c5844a958816 0x15b443b42478ada)) (q (w 0x1eac0e2892290ef 0x7142fb85a9066e 0x2a7616a8bc68f57 0x1512500c3211401) (w 0x1ffa483c2bd120e 0xc5a085e90b6e 0x1b240e586ac9557 0xd1c1a4832105c2)))) (q (q (q (w 0x2abe0de83af04de 0x2ade55781cd0e91 0x74407d877d0ffd 0x2004046856d0362) (w 0x1ab43728aab02ae 0x2adc36481cf0392 0x6f455783af0e92 0x1df6190830483a3)) (q (w 0x25820e8c1d10d1d 0x6f447d480185c2 0x1ea63d481a292c3 0x35a555c21d0149) (w 0xc21140d787c6 0x2ade0658290955f 0x19742408a450a65 0x29162ee881b0c82))) (q (q (w 0x285e11984e1142d 0x214e269839110a5 0x1ec2561c23317f9 0x13b4273825f092a) (w 0x224e44985f08f63 0x51e3b989cb028d 0x6c1918c770685 0x142a568c77304e2)) (q (w 0x1a3a217c8db085e 0x8c43ff8c210116 0x1d645ac82671656 0x99c5e148db89ba) (w 0x99c276875909ba 0x137400d814711b6 0x22cc3b948db8ee6 0x1dcc13384dd189a)))))) (q (q (q (q (w 0x13a4449833695b3 0x14742ae87770c16 0xc241338ad90a1e 0x1dcc0e884dd11b6) (w 0x13a65688749028e 0x25523d8c1d10f61 0x14d4449c56f0006 0x1ddc28785f10f5a)) (q (w 0xdac25482a70a3a 0x1ddc30587b109aa 0x1d64287851d0a42 0x1d240a3877303a2) (w 0xa9a26ac4e915a2 0x224c23442a783a2 0x12a415385f50c5a 0x11140e8875906d6))) (q (q (w 0x14b42b28567073a 0x1dda153c567089e 0xb24153439d87ea 0x170435642a7873a) (w 0x118437280030106 0x17b43cc870f0ade 0x1dcc1538309066e 0x2b443a481d10e46)) (q (w 0xb0403e860a854f 0x51c3b984d5054e 0x1dcc26c84e915a2 0x7cc2ea85ce80fb) (w 0xabc24080af0506 0x1a3a057c1fb0556 0x1ddc16586ad06e6 0x1c8c3b98223094e)))) (q (q (q (w 0x14cc28b80ae854f 0xe763d688070c7e 0x7440f189550865 0xa9c1ce862b0d1e) (w 0x51c27982e90e46 0x1ddc24a807d0ef2 0x6c1118349094e 0x1dcc24f877104e2)) (q (w 0x2a3a153c3210d92 0x1a0c1fac23304ce 0x1dcc24f8770889f 0xcdc1ce85f08903) (w 0x1c8c0e887490c16 0x1de40a384f305d2 0xe763bb801b00fa 0xc2424a801b054e))) (q (q (w 0x113c3b984a70902 0x2ba153c01b0ee6 0xc5c2a98a450f4a 0x1c3c0fd839d0636) (w 0x1d2430584d91846 0x127c11187710686 0x1d6437d876f0eee 0x51c27982e90e46)) (w 0x6c3b9807d0ef2 0xdc2a7092a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14966702233),(13,9150634516933074354262),(15,7158165463548002771082),(16,71946493676246668789299004826024402958),(17,963870386419859479),(27,1121530463943147702),(31,122406174417886809864421391),(36,26296534923593984359268377),(37,7084391984856363483169),(39,131947032903724),(40,136905372786864),(43,12953509935),(44,7969817686545534206097),(50,7490215850328657715346),(51,133605092581515),(52,139101174218782),(56,16913399994),(84,708186330525489717430808944659),(86,8486502191233452130451),(90,34457485285851971472023562),(91,105565599539264),(92,8892402621749917139120),(93,14832328853),(100,133605830647955),(107,121506505072786),(110,9298280542510689173606),(114,9335174016365195968696),(117,596759038360658491652330012787),(120,9150404801458388541468),(121,1288055334031802390),(131,873798943695364234),(140,1080966175754780699),(148,122607827943471),(149,105563720744993),(150,1400667318371532822),(155,16107954206),(158,16913416378),(168,16241942714),(173,8965991421517195616390),(176,9150666050929243381894),(178,1080966725577695366),(185,837756402579759239),(186,105565801365533),(190,53198639728292136364368008),(192,9187577548526832779416),(195,6530359092168536350742),(198,138550948593688),(201,16913031354),(204,8117414171977022865548),(213,1292624905967648790),(219,14508844018487257410486286),(232,14362001441),(236,108208195772758368050528320),(242,106115221414033),(244,2398342468351690014751),(246,139104127238202),(247,31131869222130632009891854),(248,105565599457344),(249,23757471843),(250,93698687838172068329078806),(252,138549069242398),(254,886453927976544622506295017478),(255,837755296490463263),(265,76473745663672971284643992),(277,87971601760398),(278,1139543211842592913),(279,1342104577746755594),(286,7121163872514973270161),(288,136905372721297),(289,8966194082950402990227),(291,8523413698179507806374),(292,10551803340134145040398),(294,8191196629279070929041),(317,1089993717652512882),(318,139104395665583),(319,11437499272096421175318),(321,11289920815357093109778),(332,102816283877515),(333,130857454854339),(335,8154384206473894936712),(336,67404772608979124358602918),(337,124523639335178673135697940),(340,85771571175457),(361,13872496536164938293303),(363,136355683713144),(370,1121523865061171353),(379,132504104468633),(389,85772108693537),(390,999920077112828063),(391,107295856132375647535620130),(392,9335174030110567760066),(393,7084252354570109820987),(396,562998336295469085),(399,5903674260600472608903),(407,594259581756525371023258951818),(409,86871888756769),(410,138555109621880),(414,1400667318371409945),(415,132507124957329),(430,15168037003),(432,131953945960582),(440,139104933011633),(441,1085473625417654417),(442,1040449725516693654),(444,837756396002205711),(446,117661167575174),(447,126457260597382),(448,74961592138866218084008086),(449,133606300901530),(450,131954281480225),(453,972888033719689352),(455,22146539530),(460,138550948642846),(464,1288061931101593622),(465,1062970472096981131),(471,14362820694),(472,1522279351851835410),(474,1139544311555875029),(481,1089988771796639890),(487,247616117817505450069944516614),(490,69521425977623634031214786),(496,8929188004810689036427),(498,136905372721345),(506,132506789044399),(514,105563317084191),(518,86871619674145),(519,1837523629521780761),(521,1121515618656944322),(522,977399330331181209),(526,86871888822305),(528,6309507128873035325576),(530,9150688575524450263190),(535,76473561196214090435281051),(537,1585335794216992797),(538,131956831084615),(540,160949132097932079029763121166),(552,16242311354),(557,594280735338629160863854174222),(562,133053390503966),(566,1116994972370542650),(568,16242229475),(569,1139547057717338269),(570,206716307021912),(571,12953551031),(572,11843201539279130247199),(577,67102836166820424820457494),(579,87971601719435),(581,37783396393906147640672288),(582,86871620321313),(585,1040455772025512102),(587,131951865561121),(588,26297162157915291007500302),(590,1085494517279613073),(598,15906660574),(600,1139547611231699126),(608,1071986468854382766),(609,129757540114602),(610,138551351525440),(611,133056746307754),(613,138551350526011),(614,9298262516566905512115),(619,8191142586083274047633),(632,139104932995265),(636,7626953570371634206016490371997718),(640,10552181672741024563231),(649,13872496542212319518776),(650,1135043456009175133),(652,9298023807094151676058),(653,307044495029234019142147137554),(657,1139543212044009646),(658,1139547061408858300),(660,133053390454808),(664,8965959893569615552647),(669,1135024764043100249),(678,224308694499386),(682,15235530955),(683,131955757875289),(684,136902150955153),(696,14351864145614343323654),(697,4464580488031405129753),(698,163425615864559321056148537350),(699,1747451634491162658),(700,282280554242613596177798807570),(701,14942159955973048975366),(702,15089733908562725388294),(703,1842027226665943074),(704,7084342434813826048031),(705,26599578080260235488075790),(706,3514655),(707,3547439),(708,750248187656341085507639566350),(709,31133086873872682381991961),(710,1612380482799722566),(711,16980516913),(712,3449113),(713,3514649),(714,3547417),(715,136351925117048),(716,864787345320239168),(717,14508844018487257410519054),(718,1090000867028189339),(719,138552827338838),(720,8191178615430451437703),(723,7932924198398517723281),(724,3547423),(725,132507124736170),(726,131955825467578),(727,219910647988282),(728,842273747041968275),(729,1094492917622554763),(730,87971601784979),(731,8191196629278802469009),(733,3186987),(734,133605160050823),(735,218259769688130),(736,1288059732078305294),(737,139104060145821),(739,1040432130981970062),(741,2810191),(742,3186995),(744,1819518576525467666),(745,1089967328567640122),(746,3285347),(747,1589801458478759958),(748,8191322730618527293575),(749,299601136580997818180438376462),(752,3547447),(753,1085463728873529489),(754,213311967363138),(755,8228076619823022727303),(756,999886538987937931),(757,124804368777350),(759,103366643605651),(761,12416573610),(763,3547457),(764,133605830877331),(765,513465339746091074),(766,999910181373714586),(767,222657816199234),(768,711649014735487006),(769,56524034368044643432644747),(770,106113543676046),(772,3383631),(774,3481935),(775,3514703),(777,3187027),(778,1035908187906162790),(780,26296202859679909463449614),(781,74959009283906837427200087),(783,3514711),(786,1089951383434608754),(787,131951194357894),(790,3514721),(791,702641815480746012),(793,1116972981198831736),(794,842269348726972551),(795,1089973376754573487),(797,3383655),(798,599230082293161386320573096075),(799,3449191),(800,3481959),(803,55616380669045303061651592),(805,1094496769671291015),(806,8892402627248079315142),(807,73148203404926927041061003),(808,391851652568793113),(809,106115422896285),(810,1035914781552861214),(811,9335052415876453646490),(812,1135033562417520711),(813,16175087821),(815,4464634533977927385120),(816,11806208973589243494429),(817,102265185525790),(818,26599578080268481892442137),(820,7896026202252887867535),(821,14161469587),(822,282270278373146871828672757766),(823,4464634531228745654297),(824,12483428467),(825,16241868944),(826,102264782872600),(827,188571210792974),(828,86441406101644783734988825),(832,16376553667),(833,1425454),(848,102816619561135),(860,1139532765609566362),(861,7158178974346951868550),(862,136904701427887),(866,819741997224288271),(867,133605831188693),(869,963872582959571002),(875,1818670),(876,14899749047),(883,1040432681274704047),(889,1116992773347090489),(895,12953510062),(899,63475173277808086433841299),(902,8929224051753341321418),(904,9335147008512400974026),(905,139104933011672),(907,9335137990867450216649),(908,1540287703315832914),(923,1957934),(945,842274297670353043),(958,869297543829495962),(971,133605160050886),(972,3383583),(973,2629919),(974,1445673074652561430),(975,1135024762164027481),(976,16913399923),(977,136355549216857),(979,2941215),(980,19647110820264355939172366),(981,1072112597870639041122626953241),(982,3449209),(983,626470506440229363530265460768),(985,1094496770007425226),(986,133606233923782),(987,8781690611216795689130),(988,3383599),(989,138555110080632),(990,8928926776787827171359),(991,136901480038550),(992,3088695),(993,1139547611231748280),(994,36573843430029008950460454),(995,126456320385126),(996,102816619348115),(997,12282380438),(998,16107651187),(999,15973843139),(1000,589327769908555775917138460806),(1001,136355549724761),(1002,102816082608270),(1003,136351925076083),(1004,828762948495417479),(1005,8929066404872709161106),(1006,1292558934397468686),(1007,1080969474154668091),(1008,1117025762857664601),(1009,8191322754810400415879),(1010,1117010367815032890),(1011,8965991420966902775942),(1012,968374535870169230),(1013,11437526296992653131814),(1014,106114617442457),(1015,5132066197919072488653884682371286),(1016,7084261373319203307553),(1017,16980517096),(1018,1121523864993988761),(1019,1139547611231568050),(1020,1139543212849643722),(1021,19647258394216945615552526),(1022,851266649557827642),(1023,963850593868234838),(1024,106115422724249),(1025,36573400636101000828477472),(1026,1508731716511252494),(1027,3449143),(1028,1085498364362350731),(1029,86322065752122),(1030,1134987379708313724),(1031,864771402066083904),(1032,837749804301860922),(1033,3481903),(1034,999906332143501468),(1035,12282175623),(1036,14899970243),(1037,3383607),(1038,36574286084320138514333728),(1039,601710798111935630828454953099),(1040,19647073926779507122053142),(1041,12323506031598225670158),(1042,16926990828142991851642902),(1043,3449175),(1044,2810143),(1045,1292581477405999126),(1046,3383639),(1047,11806461178467179749408),(1048,10588822942266880737311),(1049,1292563332980850710),(1050,96768768483467),(1051,819735405792378934),(1052,139103053611202),(1053,7084391984306607669281),(1054,2892119),(1055,6789108968389319221393),(1056,1139547611231617208),(1057,12617998475),(1058,136903694680231),(1059,1139516821147631770),(1060,103366643826827),(1061,3394597262067920928800),(1062,999901932284985486),(1063,1071959527463968934),(1064,122060220686486),(1065,139101979762863),(1066,133606502359210),(1067,118208238706835),(1068,1116998272919207993),(1069,1135044010932404326),(1070,1139547611231748312),(1071,2744607),(1072,105563720712225),(1073,864793393237540897),(1074,1134992872366907451),(1075,1139543207480066078),(1076,130857387450534),(1077,133603213631638),(1078,783706608773414958),(1079,102816284008587),(1080,8781492448984833335435),(1081,14508844000472858901004302),(1082,76472749318795165126877341),(1083,1004408831521112206),(1084,1071962826468614286),(1085,842274297670213779),(1086,1085498366644265136),(1087,102815478431790),(1088,463043377573595008880301309966),(1089,1071950180943773742),(1090,9335151501666667552922),(1091,8191070527389791625366),(1092,968376734893449369),(1093,1071957328440713386),(1094,58639839069354975732777094),(1095,710654055225011278907630157849),(1096,247607957051759257103510880262),(1098,1693419988129865753),(1099,5756041752418271633441),(1100,132503433502890),(1101,132507124990001),(1102,1071980969685639343),(1103,19647258394225192691040270),(1104,1116976274834137143),(1105,1139543211440177346),(1106,999920077649698975),(1107,13872496542762075086873),(1108,13208332681418425950255),(1109,130857051480203),(1110,58639839069354977142194310),(1111,122059347435603),(1112,710654055225011279457386168352),(1113,139104597450972),(1114,7084261359569871495198),(1115,9335052415876587913410),(1116,999917328333758611),(1117,1117019166324744326),(1118,19647258430258388293386262),(1119,86871082655759),(1120,1135009371282333711),(1121,999920077649698963),(1122,130853629149326),(1123,2730433392477196206094),(1124,1103514963975757970),(1125,132506990731465),(1126,1135039063466459306),(1127,83572547919905),(1128,133053793386560),(1129,14899765402),(1130,105563586428961),(1131,1094492919233200275),(1132,138548666589208),(1134,1071958427885158542),(1135,1000285777286411089550051131417),(1136,133605092835482),(1137,999917328870465671),(1138,8191349782456284315798),(1139,8929224048454000926859),(1140,122060287959235),(1141,13872496542762007986201),(1142,1035946124077326470),(1143,16712106200),(1144,999920077314154635),(1145,999899733328912531),(1146,684627416971264024),(1147,151046518514938761147261861910),(1148,136355885326525),(1149,12953551008),(1150,999920077985243283),(1151,1094477526070509718),(1152,1094477526070542490),(1153,132506990731457),(1154,136905573990601),(1155,75264192524140601371189414),(1156,1094496769738989718),(1157,139103120760986),(1158,16175128798),(1159,1094498969164882074),(1160,1585317652208025625),(1161,999917328870744214),(1162,8296213655892576140887563882962958),(1163,131955825467451),(1164,864777994169081871),(1165,26599578134303431016529942),(1166,157786093322272),(1167,122059885224090),(1168,6973675491067398676618),(1169,10551929440923711389721),(1170,1094498968359362743),(1171,134156727935186),(1172,16926990841650492131688462),(1173,122060555935883),(1174,15089999657227778498594),(1175,1022428728394137754),(1176,1022432576684834975),(1177,1094477525197996179),(1178,1121515618656936130),(1179,61661120461090940959932552),(1180,1139516820946133145),(1181,7626978365444732549724533231452185),(1182,10551803340134145040406),(1183,133603750527158),(1184,139104194674893),(1185,999917878961627271),(1186,87971601817742),(1187,7932973748439779303562),(1188,1094477526070411403),(1189,1544765462205054998),(1190,102815746965565),(1191,1396214294534086678),(1192,1292563883072307222),(1193,16926990841650492131721238),(1194,136353804386393),(1195,106114684551321),(1196,26599578134303431016497166),(1197,1089968428347703360),(1198,26599578080260235488083990),(1199,26599578080272879938953242),(1200,12953550881),(1201,1589788262728417302),(1202,15906619595),(1203,106115221422225),(1204,5903665248452677296264),(1205,4827785482278861670450123669446678),(1206,999917878962176135),(1207,2398346975798534291481),(1208,1080990366620311591),(1209,1837523629521952834),(1210,136905372475552),(1211,100617193570454),(1212,10551929453568162258970),(1213,15973335193),(1214,1892574),(1215,1121527164602958040),(1216,117657945710681),(1217,106115154436256),(1218,1139547611231781084),(1219,869298644481982494),(1220,122060556353741),(1221,9298276039463033012434),(1222,1094477526137757873),(1223,1121529912039489715),(1224,1974494),(1225,16712081644),(1226,1974508),(1227,9335174031209475530946),(1228,1094477526137757862),(1229,121509458231453),(1230,138554573168861),(1231,16712081584),(1232,999914579554689163),(1233,11437373169657520209951),(1234,139104530301141),(1235,8191322754810601742471),(1236,869297544366383261),(1237,851278747542053002),(1238,122606015725596),(1239,139104932995303),(1240,8892402596457726746766),(1241,1288055334098952214),(1242,36574286084320138514137113),(1243,101167352135815),(1244,16926990787607296603275286),(1245,65289927079803932852248712),(1246,5132056291677862923232846442594336),(1247,1974431),(1248,26599578134303431016529945),(1249,1540278906819895321),(1250,8191327264457543311495),(1251,136905372786883),(1252,849303339624973870246088081440),(1253,2072817),(1254,105563317993505),(1255,139104395731089),(1256,710650429111635222223405711385),(1257,96723215973969593341706272),(1258,10551929449170115747865),(1259,122060555247643),(1260,9335174027360312295618),(1261,136902150979729),(1262,9335169527061367455956),(1263,16175128752),(1264,1441187618913452057),(1265,10551929459066727030809),(1266,1085473625686147217),(1267,1085498367919333575),(1268,7933018794883762348185),(1269,2908499),(1270,1085498367650832529),(1271,1292599619683541024),(1272,8191029988944757440598),(1273,8781690607368437637255),(1274,1085469776657375290),(1275,103375628089503363965288518),(1276,1508736113819459598),(1277,1950141653927059482),(1278,103366643826845),(1279,13873572905823675138136),(1280,869297544165040273),(1281,1067477921022230682),(1282,4575242941375634227228),(1283,549693438037000790127145959448),(1284,10551785333982039891993),(1285,7564079388915934544008),(1286,139104396042441),(1287,1139516821147566234),(1288,1071984816164257958),(1289,9335119975917305544858),(1290,1949911),(1291,96721223748140275230769184),(1292,1094492920508293259),(1293,1139547607875928122),(1294,122060556165259),(1295,71939646596776410427867330),(1296,120960373448843),(1297,1139543211842412689),(1298,103366643761311),(1299,12618099930801560543254),(1300,103373709511025554413051926),(1301,124832142809185222264086550),(1302,1121515617918664857),(1303,1121502421899804825),(1304,139104932995288),(1305,71937949248593409650835594),(1306,11806479192865622130720),(1307,139104395952316),(1308,1139543211641413819),(1309,1139540462862344349),(1310,139103389196475),(1311,1089974476467519658),(1312,1094478076094898315),(1313,1139543761531543739),(1315,131951864848417),(1316,136904768684215),(1317,819741997962543137),(1318,131954348662943),(1319,16980517040),(1320,57124143269711187126960142),(1321,1071957328373563542),(1322,10551785325185745502233),(1323,139104932790485),(1324,87971601793166),(1325,1094478076094898330),(1326,1004403333963006102),(1327,1139547061341593814),(1328,4827693862928374670001550256169098),(1329,1139516821147631786),(1330,10551929453568162258958),(1331,121510599155912),(1332,106115489857689),(1333,133603213631627),(1334,8781474434036232544391),(1335,1121529913046376658),(1336,1094496768799236243),(1337,1071953479747092526),(1338,139104396099760),(1339,1292580927314640918),(1340,4665484102188652763256395961466894),(1341,9335169527061703000269),(1342,136904701575321),(1343,8228121656369522016431),(1344,1071957328373358734),(1345,8191178615430451536019),(1346,16926990841650492131713038),(1347,1085498367651061965),(1348,72846562326917117336158402),(1349,76473745654672369502593229),(1350,8781474434035964100750),(1352,8191178615430451503246),(1353,9187482958089170583727),(1354,12618117929806504124441),(1355,8191322730068435910791),(1356,1585333595462623264),(1357,102816283967647),(1358,106115490046127),(1359,6715331001493094449206),(1360,819742553758736438),(1361,100617059246103),(1362,122608097370287),(1363,102816284008602),(1364,873792346357121158),(1365,833253901725696136),(1366,8781519470032237764750),(1367,8228225255655572308142),(1368,102266796220470),(1369,544986136809275417),(1370,123615100291544634567647238),(1371,133055068422323),(1372,8781672607813335302286),(1373,122105197422654854925770786),(1374,999914579554689183),(1375,139100771664029),(1376,133605831155925),(1377,1139543212044017839),(1378,103366643802266),(1379,9187451410349575798929),(1380,133606166700245),(1381,87421443268750),(1382,122060556288147),(1383,1094478076094660755),(1385,73450582312183234219262006),(1386,127005405601962),(1387,103366643761299),(1390,4827785482278861670450123736801302),(1391,8191228173170173534365),(1392,999918428382363802),(1393,6899906535768877908119),(1394,873796744135131270),(1396,8486502191235264069775),(1397,8486502191235264069766),(1399,133605831139506),(1401,8966135551548611543186),(1403,64684099083895969310842941),(1404,70428415494743934782554306),(1405,130857387704518),(1406,8781668103664690380938),(1407,968376734960574611),(1409,8523364152535621886146),(1410,16980517009),(1413,134706416558269),(1416,116009148244110),(1417,139101778206877),(1418,824246153117778006),(1420,963870386017198219),(1422,1089992620221554834),(1424,12617969311018801094687),(1425,1080960678330728584),(1426,105563720646689),(1427,8191142586633432514695),(1428,8191142586633432539271),(1430,824256600088977543),(1431,1135043461848514738),(1434,999910180568653971),(1435,8781690634858845749382),(1436,1094505566838505638),(1437,1035945574924869696),(1438,1094505566905884838),(1439,130854300278954),(1440,999886538719502471),(1441,8191322730618527391891),(1442,73450730043779953600913542),(1443,96217938935951),(1444,968374537145409671),(1446,127558852591782),(1447,968383331963191431),(1449,1139547611231781052),(1450,16175136944),(1453,549710667370013839713662861458),(1454,1071953480082661511),(1455,139104865853560),(1456,96218677125255),(1457,1071953480082710663),(1459,1135044011536875687),(1460,122060555919499),(1462,1139516821147680944),(1464,1139547607875936432),(1466,16980582641),(1467,132507124957359),(1469,139104597450940),(1470,999920077649698973),(1473,1089954680358510679),(1474,1071953480082833547),(1478,1818799),(1479,127004197142558),(1482,58639839069350577686372486),(1483,122056126210131),(1484,112163810410637),(1485,716156463526002742),(1486,12953264273),(1487,16175055023),(1488,1085498367650685073),(1492,1135033558256771143),(1494,101167351849095),(1495,864776894657339417),(1496,1949855),(1497,8191178615430451511449),(1499,130302598029450),(1503,16175169712),(1506,138554908754131),(1508,136902151209135),(1509,873801694353686703),(1511,123615100178952994481725446),(1512,999920077112828061),(1514,9039899958161688690720),(1515,122059885076619),(1517,136903694819512),(1518,1094477526137757831),(1519,9335169510015715664027),(1520,1139547609755197624),(1524,1022438075786420378),(1526,132507124949185),(1527,71938244446040934288015515),(1529,1135044011537268920),(1531,122608969900166),(1532,101167352111254),(1533,100617059246230),(1534,139104396001450),(1539,133605092442262),(1540,1504242962169978911),(1541,12322888959833321889823),(1542,11437373169657520111647),(1543,869298093987979409),(1545,8191075032088930541703),(1547,113652014114619513727549472),(1548,1771099121151472033814),(1550,138555110088899),(1551,1099011913835569335),(1554,1950094376806318105),(1555,1824026575273435202),(1556,1441218405574606873),(1557,139104395952245),(1558,139100771704989),(1560,1837537374155546690),(1561,1040432681274515591),(1562,837770698042949747),(1564,55012581810496695578968118),(1565,8191142586633432547473),(1567,138548935262301),(1569,16912957584),(1570,102816082411559),(1576,106114617417881),(1577,1071953480082833423),(1579,136904835776598),(1580,139104396042416),(1581,1693488165703065656),(1586,15237276345301798739990),(1587,10588723865274101784601),(1589,9187523495984113320089),(1592,19647258425752038678929430),(1593,1433759),(1594,1139547611231649980),(1603,87421510402190),(1607,139104396050625),(1609,14206428078128464511811598),(1616,130857722790027),(1620,13208332681419566800943),(1625,130853628944519),(1641,1837523629790216221),(1642,11806208971939774726173),(1650,122607760752670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6a03ec39117a1 0x1a3a00dc22118ae 0x1dca057c77304e6 0x6e057801b16aa) (w 0x2be2f6865d1275 0x6d20a3c54b0e35 0xa7444842a7953e 0x2a40908015047e)) (q (w 0x8fe0d281230676 0x19621d80650879 0x1ac43a78a010005 0x71c0e486950d9e) (w 0x5c4313429d8386 0x113e16a82a0873b 0x1206270823314a5 0x1a8211fc23f066d))) (q (q (w 0x1e7419b449f843a 0x127e24f82b88953 0xc1c24f820d0739 0x1a521cec4810b62) (w 0x138412e8a61010e 0x12043b0839d056e 0x97402e8a60873b 0x8cc1ce4481856e)) (q (w 0x42c0898626873b 0x1d041648730893f 0x13a6148829889ab 0x145e33d82cb0d31) (w 0x28c2299c26715a9 0xf1c1d845b19146 0xfca1e3c3f107e6 0x52c36845cf81de)))) (q (q (q (w 0x166c177889e8c17 0x1bee22b8bd08b37 0x1c3e52782730d2d 0x7b42e147238f16) (w 0x158a2e1c7230a96 0x50c294476f87ae 0x143c40e82c105a2 0x228c39e43e787ce)) (q (w 0x19cc01d83e70ee3 0x1f8201dc1c906d2 0xb5c01d840312da 0x5fc232876f1032) (w 0xc244058159030a 0x7b44ec854f0ffa 0xee1b484571032 0x1ae41eb88b30e79))) (q (q (w 0x152c2e184570076 0x40c09c403b8e46 0x2d3429482250446 0x1c6c238896f06f6) (w 0x13845a482031282 0x131c23282930472 0x5740c2817f0e1a 0xe440a2880b02b2)) (q (w 0xec1b584d31216 0x153c2e183090ffa 0x1c8c2a584571032 0x12ac3f9873c8077) (w 0xec1b389dd02ff 0xee391854b08ae 0xf0c06280bf027d 0x11451682e70fea))))) (q (q (q (q (w 0x116255836706ca 0xec391854b03d9 0xc940ea88fa8077 0x7b61638438817f) (w 0x138412c82150fa9 0x71454242938466 0x2f545bd42d7858e 0x13f433743d79472)) (q (w 0xbe42b543e789ee 0x11960f180a48873 0x14a60778a7714c9 0x2edc0398391098d) (w 0x19042fd847e8b87 0x2fcc11086a08bf7 0x2272337c287056a 0xfe455746a189c2))) (q (q (w 0xc22f811687f3 0x17ac35082850e47 0x1dbe142801106ae 0x1dbc3cec9910c4d) (w 0x118455e476f850a 0x441ab83590f4b 0x1f523b7c76f050a 0xad43b78bad056e)) (q (w 0x115c0b181948f63 0x1f8604e8073064a 0x26419284570331 0x26613787e103ce) (w 0x1a0c3f9805704ed 0xd945d682270132 0xa1c1c38bf3070e 0x1ec4012810d056e)))) (q (q (q (w 0x4041b380d5056a 0xad45ed82850ede 0xdbc0e386648133 0x1dd438a8b8301ab) (w 0x6663c286ed0d66 0x6f4246896710c1 0x1e0c2c5877284ef 0x295c20186eb0d62)) (q (w 0x15b43c7894106d6 0x1adc5d486648fc3 0x1996378853b0ef2 0x151c33283110fc1) (w 0x1ec400481990d06 0x43408082770132 0x1dbc0898471056a 0x13340c04099850e))) (q (q (w 0x2642518b4c8333 0xce3b78033056e 0x2f141e183d30a85 0x170c04d86948133) (w 0x2eb402b822103ce 0x2df45f9810d004a 0xa1404c843d05fe 0x4040898199050e)) (q (w 0x264401982b50ede 0x102433d40998066 0x232425785628137 0x110a0ccc43d087e) (w 0x157c1e18305097a 0x6660cc8be10302 0x9de0c0855b0b39 0x9dc2b487ef0acd)))))) (q (q (q (q (q (w 0x2640cc82fb05fe 0xad414282870ade 0x1dbc01981130202 0x1dbc5d682b710fe) (w 0xe6c5cc4033856a 0x104c51681168133 0x9de139809e8333 0xf82188c4611149)) (q (w 0xcc143811102d2 0x157c1fb890482d3 0x19bc21f89a11072 0x34456845f00c2) (w 0xf860198171000a 0x15040cc8b0b11e1 0xf8430182210a8a 0xa1c0b8845f115a))) (q (q (w 0xcc0068005050a 0x1408b82b502d2 0x1a0c14281690066 0x140b888ac87c3) (w 0x13363418033001a 0x8c412e856d123d 0xe8c15b803305f6 0x6644648b0b0aba)) (q (w 0xa1c11085450a82 0x4140068005050a 0x133401982b507c2 0x9760b486830cde) (w 0x974549863d04a9 0xa1414384cd05f6 0xf84082800d056e 0x8c634180330462)))) (q (q (q (w 0xca12ac3f71341 0x954473425d9086 0xf6c1c3839707f2 0x2c2c2a185410332) (w 0x28720ccc00d000a 0x9740cc80050e46 0xcc0b48231048a 0xce15a8287050a)) (q (w 0x5a64d9885f1811 0x66601982dd0579 0xa1c0cc82b316cd 0x15b4131888a8333) (w 0x8c623b82f90dfe 0x21b212ac2330985 0xaec42485ef00ae 0x324a02bc231136e))) (q (q (w 0xace114825d8106 0x1a0c4c387230ec6 0x8541a481bd035a 0x7dc4db820100ae) (w 0x8c415d80db0572 0x804227405785aa 0x1f3c15041ad84c6 0x15b4131820105aa)) (q (w 0x18dc34082a08463 0x1574131820105aa 0xd6c1ab84c8856b 0x15c15a8a9c856f) (w 0x307415043a38462 0x98c10082d50c6e 0x1cec2a4878885ab 0x15c1d182d487c3))))) (q (q (q (q (w 0x3c0ef811685ab 0xcb42f382bd035e 0x21e411881ad056a 0xb6454e82630402) (w 0x15b44c1845f05aa 0x1d8202bc6ff00ae 0x38c1f841ad938e 0xae2118c409035f)) (q (w 0xad65fc80330402 0x14c2019c0330579 0xd6449242d5805a 0x17bc16cc0110bd6) (w 0x90e121886a865b 0x1b7c35389c10e91 0x13742538b768747 0x113e13389de87f3))) (q (q (w 0x8223bc1e70149 0xcc15c40218106 0x13364168a268067 0x14c61b584131389) (w 0x81c2adc2dd0065 0x167623087228abf 0x45a196ca410659 0x15d22e1c3c10776)) (q (w 0x540bb86f70e66 0x48c09082ef009a 0x165419b81a50152 0xfbc31085f70b52) (w 0x5de07081c51236 0xea22f3c6b90255 0xc944fe45ef93ae 0x18de23088f28c07)))) (q (q (q (w 0x1eca31ec4dd1011 0x1474283466f88be 0xc36230830c8dff 0x23f2391c4df1679) (w 0x47c202476f88be 0x1ece5af87ba8f63 0x2fb20dfc1bf0cf1 0x1c47644db89b6)) (q (w 0x138e27189f28cf3 0x269a2d5c4d90b55 0x7140f647cf86ca 0xa6e14d8a1e83db) (w 0x1f423f0c8e915f1 0xd9c1ea47d189c2 0xf5617f848086cf 0x13a2240c00d103d))) (q (q (w 0x138412c44e98016 0x14b445d47ef8466 0xd8e1b183668a5b 0x193a022c35f0089) (w 0x2c240436782e2 0x2b608580ac8903 0x299220dc41b0b79 0x142a327c575009a)) (q (w 0x2ac28d47f591f2 0x484156829707a2 0x102c07182cb114e 0x197431085e10b2a) (w 0x56444340ab905a 0x27241f7429788c2 0xc8c217830287a3 0x146e203865e885f))))))) (q (q (q (q (q (q (w 0x1b6a0bbc40b02ed 0x97c6294809916a 0x207e165865e9017 0x5a202bc0570db1) (w 0x8544ef46d986de 0x1a9416887409087 0x217e10a89769093 0x21b6003800b0125)) (q (w 0x1baa336c2950cd9 0x2024377429d853a 0x135626a871a9013 0x1ca43a782c90f19) (w 0x21fe04f869490f3 0x221e132856d16b9 0x26ea323c0f90c8d 0x20c375488b882a))) (q (q (w 0x224e03a82929123 0x1d0a44ec1a50d06 0xc7643286c1063a 0x1682432c2c91179) (w 0x2c7422148a583a6 0x4b415848ad887e 0x1c9c07786e8825b 0xda435e8aae8dd3)) (q (w 0x114c54546bd86ca 0x4f43b284d91146 0xec19448b58f16 0x242c263856900c6) (w 0x4f41c884d308a6 0x152c39a813d0ee2 0x286c09e48c9916a 0x115c5b4803a91b7)))) (q (q (q (w 0x8e4263403b827a 0x232211cc39109a6 0x232645a854b11b6 0x152c39a87710279) (w 0x221c3394771916a 0x2abc23886bd06fa 0x1dc41b283691282 0x4f4464856d08be)) (q (w 0x18c5c682388ce7 0x4f426984c71216 0xbc51940638722 0x8745a6837d000a) (w 0x11c42518545042e 0x18c2b6845f1282 0xd941c884d3098e 0xfba031c673027a))) (q (q (w 0x16c4228423989fa 0x18e09e806302a2 0xd7c03188a310b9 0x1cba1afc4a506ca) (w 0x129419f43659562 0x2a1c22e437d89b2 0x13641ed8a8888a3 0x266c28f845087b7)) (q (w 0x136403183db0a7e 0x1a0441c43db894e 0x19ce03184518a3a 0x12c235ec71300c5) (w 0x105c0c082dd095a 0x18c28e86bd083e 0x1af60318b530ce6 0x1dc617184570651))))) (q (q (q (q (w 0xe1c42046bd8d7a 0x18c33986bd0f86 0x119e23383f08ce7 0x1af63c085490e71) (w 0x1c23c0c3951431 0x1cf2339c6731322 0x1cf2420c68706fa 0x210639a884107b6)) (q (w 0x18c420817f08a1 0x2d4c5db8b2282ff 0x1dc41b881e70016 0x60417182dd051a) (w 0x117c3898a2d0712 0x114c22b851d0d02 0x1fdc228835f08c2 0x6060318673084e))) (q (q (w 0x19644cd84a10f69 0xe841f886d506da 0x18c431485a9105a 0x14ec07081c708d2) (w 0x117c1d78445031a 0x5fc2a4819300c6 0x60433984610732 0x64c25283da82ff)) (q (w 0xb9c2a280710302 0x1c21afc17f0302 0x5fc1af841f07b6 0x264a0bfc1810326) (w 0x64c516807109a2 0x194463983988303 0x264c038435f828a 0x6341af84410966)))) (q (q (q (w 0x2b2432c83b714de 0x5fc0c083e90846 0x155421d435f80c6 0x1a0c06a839908c2) (w 0x29bc56483e106be 0x6342018423076e 0x18c0bf818107d2 0x1c41be8c428303)) (q (w 0x19ba0c0c18106bf 0x18c0c083af126a 0x16320c0c19302fe 0x129c0384371892a) (w 0x1b042a486d486fb 0x134428f836a87b7 0x1c426c84e70a7e 0xd7c0c0819300c6))) (q (q (w 0x31c220418186fa 0xac43f435f851a 0xca4220859d0312 0xd7c02b8289057a) (w 0x12cc25a87f704ae 0x894211821307a6 0xe1c29e82210436 0x133c22f856d18ea)) (q (w 0x23bc4c284d3145a 0x60428e868102fe 0xd7c3fb418980c6 0x261416e84b10966) (w 0x6040bf81890f86 0xcdc3a7422580c6 0x8c1f786210bee 0x8941d5846110c2)))))) (q (q (q (q (q (w 0x1f0c16082e305ba 0x133c2698a2d0312 0x1a0463a8309130a 0x23bc201845f075e) (w 0x18c0c0851d02fe 0x1884612869e8313 0xeac1f7891b0746 0x10ec4308023028a)) (q (w 0x12c42598b13087e 0xb0417182dd0652 0x100c0c48c750612 0x23bc20983af145a) (w 0x1474340898509a6 0x8960c0817f00c6 0x104c11284ad0425 0x147434088ef145a))) (q (q (w 0x6044c284d30312 0x1ba2031c17f00c6 0x5fe1f783ed06de 0x29fa0c0cc3108d1) (w 0x16f41d7418984ce 0x2272109c403080e 0x20c539422593aa 0x2ba171c56d00ea)) (q (w 0x2a0434140af8816 0x1c7448c86890653 0xc9c47d435f80ea 0x1bac0e086ce86fb) (w 0x1c22f8b44870f 0x285c11982b68747 0x11bc06442b789c2 0x1a740e686a687a7)))) (q (q (q (w 0x1d46228730883f 0x740268574884f 0x68405482af04fe 0x16a42ca85e10b82) (w 0x144421985350cce 0x1be43a287f30eaa 0x114606f87b10822 0x1704157827f084d)) (q (w 0x9fe06f85a90bc2 0x14e424a84510e9d 0x104413f86310cce 0x1a9c42c871d0ea6) (w 0x1d543f9874e84ff 0x225429c8511092a 0xf3a213c4110cce 0x484157801d00ee))) (q (q (w 0x16542f085c10342 0x1d2c23484270b52 0x1ec420886f90e8a 0xfc2e8401d81be) (w 0x2a415688950a26 0x16542f087ad0b82 0x74318862b0b52 0x1ec406f827f0d06)) (q (w 0x1a9c20886f90e8a 0x7642c871d0ea6 0xfe07c8103101d 0x178c59480f51551) (w 0x2cea03bc4d71876 0x9fe1d4874f141a 0x100c213c7130ea5 0x182431484691532))))) (q (q (q (q (w 0x143213fc3e904fe 0x1d3a228c7e71262 0x1cc42a48755160a 0x21440783c108a2) (w 0x12863a386890112 0x1602252c4df1671 0x117c32544ad84be 0x100c05d8ac689af)) (q (w 0x111454c84690ea6 0x18a05dc4430876 0x101c38e875311fe 0x2ec1d587190a52) (w 0x19441c686a70006 0x1a2404586831816 0x1e64413860d0c52 0x1d40d185a30b4a))) (q (q (w 0x1d2425086df0056 0x129426b8b3b0e9a 0x1c6205dc02d005e 0x181c4b9838f0cee) (w 0x23fc3988ab5029e 0x1d143a585290e3a 0xfac23445118df2 0x18242d48629034a)) (q (w 0xe3422283a90c22 0xfae1d58443087a 0x18c00186350d11 0x101c20487530d4e) (w 0x1a9c2cc80028a27 0x14441f585130b06 0x4c03a80bb028a 0x1d2425086df0056)))) (q (q (q (w 0x129426b8b3b0e9a 0x69a05dc02d005e 0x18742d4860d0bde 0x1d521f5c3f10c42) (w 0x1524031874f14be 0x3bc38e88ff0e62 0x2cec3a4840307d6 0x3bc02c871c8a23)) (q (w 0x109c0de840707d6 0x1c741d585ce80b3 0x135c3a482d516fa 0x1d2402c8755016e) (w 0xc2888b3b0256 0x218436f8b250116 0xb401784a509ae 0x2ec25080750056))) (q (q (w 0x1c445e884c480b3 0xea43a7838d0876 0x4ac02c861d0c1a 0x2c9404580031676) (w 0x129426b80bb10c2 0x1d4016802f0942 0x4b4029866c80b3 0x7ec1d581a7181a)) (q (w 0x58c38e844301de 0x15241c6873105aa 0x16a42f0860d0752 0x13cc03a86210c3a) (w 0x135c3a480130e8a 0x1d5447f80b680a7 0x3bc233412d88ae 0x14c096871d05ab)))))))) (q (q (q (q (q (q (q (w 0xc02c84570eaa 0x21840458b3b0d06 0x1d2405d8b250256 0x1d3425086df09ae) (w 0xac016802f094a 0x1740ae880e805f 0x1663f38aa680a7 0xbc3a38097016e)) (q (w 0x18435c87550177 0xbc02984a10886 0x7ec256824e825b 0x21c02185870d06) (w 0xfcc59288610c42 0x15403a80ef0a52 0x22ec4a4806280ab 0xbc59d80550e3a))) (q (q (w 0x17f423d83e90dbe 0xeac1e0880f00c2 0x12840178053025a 0x52c1c788c680ab) (w 0x3b42be86070256 0x1d140a5849901ce 0x3b636186df0df2 0x240438e812b0a51)) (q (w 0xeac59d80ed0e62 0x11c02f80610886 0xfa425086df00ea 0x9fa023c05508f6) (w 0x2ec3aa88390256 0x10f42218445071a 0x1d4023880f0782 0x154250802f0e8e)))) (q (q (q (w 0x111454c8752808f 0xe343148acd00c6 0x1cc412488c70f32 0x1b7c03a8b3b0256) (w 0x203c361847b07d2 0x51402e880f02de 0x12840178055008e 0x1cc452784ca808f)) (q (w 0x24c3a7816f04da 0x128402e880f012e 0x293c3aa4055805e 0xc344854904da) (w 0x52c32886a70e9e 0x17e1f4847b1676 0x168c0f9863f03b1 0x15342d789150baa))) (q (q (w 0x2cec37c87450eaa 0x16205dc3e908f6 0x1a9c3448003010e 0x1d1c3cc86291222) (w 0x36c43540ed805e 0x4b653281a50e3a 0x4b405d844b01d9 0x4ac02a805f0e62)) (q (w 0x1b7c27980750d86 0x1a2202fc0470942 0x17ec3a78495067e 0x1ff42d280ed088e) (w 0x1d4398815b025a 0x1d143a5874709e6 0x11ec59d856d005e 0x272c3a740bb87d2))))) (q (q (q (q (w 0x4b62a4875501db 0x11c25086df0176 0x2ee017805f00a6 0x21c02c812d0e61) (w 0x2ec59288610006 0x1d1c023805f00a6 0x25a023c4a1005e 0x11bc4558b37040a)) (q (w 0xfa4023874d09be 0x197a023c4a1005e 0x1d4c42c841110c2 0x1a9c28580630a1e) (w 0xfc572805911ae 0x1842228097101e 0x15460388e1087a 0x11c3a4845f0776))) (q (q (w 0xbe01787470942 0xfe04480fb0365 0x5642308c131289 0x14e20383ec808f) (w 0x4aa02ac9811369 0xdb4118405f80ae 0x3ee243862e8177 0x6ca096c28d0fe9)) (q (w 0x5560e98155010a 0x7540adc4631685 0x92613187ee83b3 0x1b4213fc45f1321) (w 0x26fc3c5433f8396 0x3760fd80dc871f 0x8f210fc21f0691 0x20c2e0423d83c6)))) (q (q (q (w 0xab42ef858507d7 0x2db406e442781be 0x168c403826f0562 0xb04165879107d6) (w 0x8f435980df084e 0x1c5406180bd0d2e 0x1bb413c80570e56 0x101c21940dd871e)) (q (w 0x15c06e8290847b 0x2954165895081bb 0x9fc3ba438f81be 0x15bc26c878a87d7) (w 0x3bc3ba44278006 0x119e32987bc888f 0x119c37689a9067d 0x2e0c1f5433f8d66))) (q (q (w 0xc1c25b890287d7 0x5b42308785157a 0x270c376836f0756 0x16a441689d50462) (w 0x9fc31886290eea 0x119e02b872b08d2 0x11142258a390f25 0x1e2c35983eb08ce)) (q (w 0x1c5406e8427067e 0x37606e86530da2 0x4f43c589cf0d2d 0x78447d40dd81ba) (w 0x26f4459433f864e 0x11142458793099e 0x154c5bd879287d7 0x197c559850f0612)))))) (q (q (q (q (q (w 0xb44208878b07d6 0x3743a886b3039e 0x7dc0c38050884f 0x1e141b6849b169a) (w 0x38404180d50b06 0x11843ba86ed0812 0x1e2c4c884d9142a 0x3743a881cf0e2a)) (q (w 0x37621387910d66 0x61e1b7840707e1 0x1e2c06e80031321 0x109e562873e81bb) (w 0x26c2233c4b70ad1 0x9b43c5449989ba 0xac3ea449b8d2e 0xb2c15744a18062))) (q (q (w 0x6be20581ae895b 0x102e2a4870f0f25 0x18a265c2df0575 0x111c395451185d2) (w 0x111e06e827b08be 0x102e39f840b0f15 0x1e2a289c0dd0466 0x37228ec0dd0a66)) (q (w 0x1e2a294c56d167e 0x231c2a282e309ca 0x1e444af838d0806 0x61c1b784c904aa) (w 0x14a428e878508e2 0x1cac0d085a3104e 0x15b406e827b088e 0x117c3ba42558a26)))) (q (q (q (w 0x255a12ac40b04aa 0x724359875112b6 0x102e06e81bd038e 0x9e41798aa70e7d) (w 0x168c39588070562 0x7dc22381a504f6 0x37412c825700ea 0x102c12a81450ada)) (q (w 0xbbc417879084b3 0x8cc2f6873f00c6 0x69415087990e56 0x3743b2807504a6) (w 0x1e42129c40b04aa 0x18c17782f310ca 0x9ec3f7872b0e7e 0x1d4412c825301ba))) (q (q (w 0x102c12a81dd12ae 0xbcc2e941dd888e 0x2cfc12d80751252 0x111c16d872b042e) (w 0x15b406e81dd0582 0x77634b840b04aa 0x1cfc06e82330a51 0x94e20582550296)) (q (w 0x95c13c81ab0349 0x1fbc1198aa700ea 0x21ec39580ef0357 0x21c40a288870c4a) (w 0x117c3ba856d01ba 0x102c12a814b0e7e 0x1a5c0ee86d104a6 0x94e24d80dc83bb))))) (q (q (q (q (w 0xbbc21341dd83ba 0x966184814501ba 0x1cfa05ac04d0169 0xcfc3a842a18c16) (w 0xbcc36880490d2e 0x1dd4562873f0296 0x37413d845f0e56 0x1acc2058255028a)) (q (w 0x170403a887684f7 0x15c1a1872b042e 0x77413d433f81ba 0x966205825504b2) (w 0x22f40318279154d 0x2a4c39580df058e 0x9540a280dd0eca 0x94c0ee86b30816))) (q (q (w 0x10441f5878a84f7 0x9ec3c88ab305a2 0xc240ee86b30816 0xc9c15043eb84b2) (w 0x9641f587510646 0x4f412cc40b04aa 0x18c42d482248543 0x117c3ba8b830866)) (q (w 0x102c15083210da2 0x1cac06f82590f26 0xa860ee86b300ae 0x10443d68629182d) (w 0xb043c885a30f32 0xa841a18bc9067e 0x774359840b01ba 0x94e12c879304a6)))) (q (q (q (w 0x51406e8ac50279 0x95612c840b04aa 0x2acc16884110915 0x954184827b0f22) (w 0x9643c982530ea2 0x77620581dd0d66 0x15bc0ee84610dd9 0x834107852c83bb)) (q (w 0x37427081dc84a7 0x77630b83c681bb 0x15c11985330e9d 0x88411186e684ab) (w 0x954468820f0e46 0x1b9a12ac0570e12 0x193c0d0425984ce 0xdb425280dc84f7))) (q (q (w 0xcfe230840c8543 0x17a42ec815b11e9 0xfae58c8154878f 0x102e2d08a83140d) (w 0x632213c4b101b9 0x1aac2a380dd08a2 0x23d406286b90d6e 0x233c20583eb008e)) (q (w 0x10340ac81bd036a 0xf1c198841f067e 0x233c206841f067e 0x37219fc1bd0662) (w 0x9bc1a343c795de 0x1a9a1f5c1bd064e 0x632205c33f12c2 0x1a9c1f5840b0642))))))) (q (q (q (q (q (q (w 0x23d21f5c67b067e 0xc2c24385d910ae 0x6f422f83eb083a 0x102e1918bca87d7) (w 0x168c23e87ad0a6d 0x1b8c0cf895f1372 0x1d40d4875d0a1e 0xbfc12d8493085e)) (q (w 0xd1c0de82c1042e 0x3430d876906aa 0xd6c1ac86ff0012 0xb8435580e3001e) (w 0x1c8400d83230686 0x67e0a280570816 0x9e45428b470dc5 0x67c12d884700ea))) (q (q (w 0xb843558b3f042e 0xd1c0de83430582 0x15c390800f0646 0x13743b0419f8816) (w 0x67e131840b033e 0x6a61ad83570d41 0x67c02b8233147d 0x1f044d1419f8646)) (q (w 0x13c434a425b8a6a 0x7d217fcb7104de 0x324c2d18229100e 0x23ea0fac1fb034a) (w 0x20c49443478646 0x1a5413783430582 0xc8c13c87290dd6 0x1a0c0118347037a)))) (q (q (q (w 0x2572205c057033e 0x102c1818145086a 0x255419180230dd6 0x6c17f8347037a) (w 0x38c394440b80ae 0x2934205440d8d62 0x76c33d440b868e 0x107e1a380570046)) (q (w 0x6c20f80e30d09 0xd1c02b802303b6 0x1e1c16583d6883f 0xb2c43343d78646) (w 0x16a42f08a09055e 0x7ec1b783f10c42 0x102c34181bd07ae 0x6c17f8955068e))) (q (q (w 0xf5e20f819f00ae 0x18842f08517055d 0x102e0fd836f07e2 0x6c17f89550d06) (w 0x76c20f819f00ae 0x76c349834707ae 0x102a1ebc34707ae 0xf5c357841f03b6)) (q (w 0xbfc4aa83470d06 0x102e0cf80570036 0x102c34f808303e9 0x6f419183d70d5e) (w 0x107c0cf83470d06 0x1a0c06a86da83eb 0xbfc0cf801b12aa 0x15c0fa87270d46))))) (q (q (q (q (w 0xf5c0ed868487af 0x7d602b834703ea 0x15c1a3c4db0e51 0x1bba205c1f507af) (w 0x5144bc869f07ce 0x178415682790606 0xdb41f886210b52 0x28fc29284b5091e)) (q (w 0x88c26f872301ba 0x9bc1a182c1042e 0x255401180570646 0x15c17f801b03b6) (w 0xbfe0de840b03ea 0x1a520fac4db03e9 0xc8c47d81f505fe 0x7d40cf897a83eb))) (q (q (w 0xd140f18694833f 0x7d419182ff85c2 0x3720cfc19f09b2 0x82c00841f58a1a) (w 0x102e3fb80dc868b 0x1e32072c41301c9 0x99c3c6441f8a66 0x21c434c442f84ae)) (q (w 0x856270842f042a 0x8543f38b610d31 0x1e3210ac769060e 0x1c10a82911132) (w 0x10bc56b8632885f 0x3bc13281aa888f 0xa4c37780930eee 0x1d4c188876f039a)))) (q (q (q (w 0x2afc50785610da6 0x11c43dd84c309c2 0xa1439680cb042a 0xd74223842f0c66) (w 0x107c183821508e2 0x5bc31941ab8466 0x6ac02e86990116 0x107e49980dc842b)) (q (w 0x334a1d1c3a301b9 0x1a9a217c07f179e 0x15642464447867e 0x9a45174451883a) (w 0x123e2b687b688fb 0x1b8a249c85501b9 0xeec06e449b8106 0x129628480dc8777))) (q (q (w 0x372258c50701b9 0x11bc06e44b58a16 0x130e279852688df 0x37226dc7e701b9) (w 0x13fc06e44e58a0a 0xa46279829089e3 0x37227fc52101b9 0x13cc1e143b7876e)) (q (w 0xf061e080dc8787 0x3721dfc3bf01b9 0xa1c06e45038a06 0xa3e279828e850f) (w 0x372282c51f01b9 0xa2406e428b8516 0x141e47080dc8513 0x372238c4f308e1)))))) (q (q (q (q (q (w 0x243c06e4509924a 0x14364c580dc8a17 0x372289c94901b9 0x1b1c06e43b5876a) (w 0x14764d280dc8a2f 0x37228fc79701b9 0x13cc3864521932e 0x14a62798a428a4f)) (q (w 0x29ea299ca7101b9 0x2b0406e453789e6 0x14fe57980dc8a7b 0x1f6a01bc03701b9) (w 0x2b4c06e455589e6 0x16062798b0a8ab3 0x3722c6cacf01b9 0x16f406e4599965e))) (q (q (w 0x16be4c680dc8b3b 0x3722decbdd01b9 0x307406e45cf9332 0x149627985248ba3) (w 0x3722e9cc1f01b9 0xe0c06e406780ce 0x175660380dc8707 0x1eca263c4f3098d)) (q (w 0x13cc51f45ef89e6 0x109627984248bf7 0x4f22fec92701b9 0x16cc06e413d89e6) (w 0xd9e27983668b67 0x372303c86b01b9 0x120406e45f98bf2 0x32606480dc8903)))) (q (q (q (w 0x372305c66f01b9 0x24fc06e46179482 0x18964c780dc8c37 0x37231ac90101b9) (w 0x296c06e464b8e46 0x13a627984e88c9f 0x372022c4f30089 0xcb406e42d985b2)) (q (w 0x106e20d80dc865b 0x372121c24301b9 0x29bc06e45c38b86 0x19be27988ac8cdb) (w 0x37201dc4f30075 0x1e0406e42138426 0x54627981508ce7 0x3721e9c3d301b9))) (q (q (w 0x4b406e402f805e 0x16602c80dc825b 0x37233bca6b01b9 0x13cc55b46819212) (w 0x37626b80dc89e7 0x16226bc7df0e79 0x1a2611981a90aaa 0x4d41ef818b01b1)) (q (w 0x16341df83fd019a 0x118c0848aff0516 0x23c11a88c4819b 0x20cc0d3408f89c2) (w 0x4d65cd82a681b3 0x1ca20c5c5470e5d 0x1c8422982a79146 0x117c29443bf8316))))) (q (q (q (q (w 0xf7e0c587210826 0xa9a34bc45f12f9 0x14dc39442a78e42 0xf7c2a3872f054e) (w 0x51a1dfc147077e 0x297a1efc3bf033e 0x13645454537877e 0x1c8439485371146)) (q (w 0x121c41b4537888a 0x1a8c3428b410b6a 0x149a359c6db19ca 0xda61b4839108a6) (w 0xa9a293c3bf054e 0x1a8a361c14710a6 0x1b0c341800313aa 0x18c42d4852719ca))) (q (q (w 0xf7c38e81cd08d2 0xefc00d86bf0806 0xa9a0c5c18b0a6e 0x151c0b1872f1216) (w 0x7920c5c18b0076 0x1ac5cd41e585c2 0x29a20d9c1b3013a 0x6f4525871d064e)) (q (w 0x2e6c10e8138854f 0x2740d9806b0306 0x22409a43bf8146 0x2e6a09ac3bf010a) (w 0x2340d8826502fa 0x5f44438a9e82fb 0xa9c02081350006 0x79436d4135837a)))) (q (q (q (w 0x1afc0e681c30e3a 0x72c35f4135826a 0x303a0bec1350d46 0x1c720d8c32704de) (w 0x4d435181b1039e 0x71c36d417d82fa 0x1a1409a86a302fa 0x72c0e186b2826b)) (q (w 0x1c720bec6bf037a 0x2e6c0d8ca4b04de 0x1c720f2c1bd0272 0x60c13781b31496) (w 0x274051806b03ca 0x292a0d9c17d037a 0xd0441b871d007e 0x6f40c7818301a2))) (q (q (w 0x20da0f2c17d00d6 0x1c72153c0850112 0x4e45cd8a4b173a 0x62c28343bf837a) (w 0x214030805d023a 0x4e401583bf0016 0x1760d981bd0286 0x1740de81e50149)) (q (w 0x17406882a70362 0x2aaa02ec17d0366 0x9341b240a5837a 0x5f409a871d1496) (w 0x174170805d0266 0x60c01f88368267 0x6f45cd813b01a2 0x292c0be806b0266))))))))) (q (q (q (q (q (q (q (q (w 0x29402e82e10e3a 0xfe342804100ba 0x339202ec1bd0fd9 0xc02e871d0392) (w 0xc841b2403f807e 0x73c38e81bd11f6 0x4d40be803f0d46 0x1c7442c823e807f)) (q (w 0x1c7442c8a34814b 0xc8447d4133807e 0xfea09cc1e1026b 0x734360417d88be) (w 0x279c32641838e62 0x2400687f08317 0x6ce007888a8363 0x7860068b0315f5))) (q (q (w 0x56c2f485d9101d 0x73c5d741e588c6 0xefe22b82a7888e 0x72c0cf854b0d81) (w 0x176442b862e87bf 0x6f4243846107be 0x72c1df8457083a 0xfac0cf867487bf)) (q (w 0x115c18583bf07be 0xeec38b8728877f 0x17521efc7211072 0x14fc1e380c90186) (w 0x1ca413b86848193 0x182c4b2856884ef 0x32421e83c705f6 0x10ca17dc3bb08be)))) (q (q (q (w 0x1b6c17d872f12c6 0x10f418886bf028a 0x100406d803f16fa 0x147c20183bb08be) (w 0x2f5c41b42fb8192 0x1c8448f84130b3a 0xf1c14583bb08be 0x9bc0f343c78192)) (q (w 0x1a1404e83fb813e 0x36c03a84010052 0x1b6c01f81a10346 0x11a4314816d0f32) (w 0xe7c2ce841b0806 0x58c0b8845d0ab2 0xfc28683c7028a 0x111406483bb08be))) (q (q (w 0x27ec472439f8a2e 0xe7c23484530c62 0x156436d859d0806 0x117c01f817102da) (w 0xe7e22280c90776 0xf1c286845f07bd 0xe7a1e3c3bb0a2e 0x9da1cfc3c7028a)) (q (w 0xa429e836b0736 0x156406e859d06ee 0x182c21e82fb02e2 0x117c39080c9073e) (w 0x265439442778776 0xbee30582770966 0x36c472845306c9 0x5144df86db0342))))) (q (q (q (q (w 0x18c42d483bb08be 0x1114201803f08d2 0x4cc397439b85f6 0x1afc342845713da) (w 0x1b6a099c03f127a 0x104c20a81331762 0xe0c2ea891f01b6 0xeec22f871b0736)) (q (w 0x11a431885a90bee 0x1114201803f0e42 0x4ce39484d905f6 0x13434289ed0149) (w 0x36c35181a1034a 0xe0c2ea8413082a 0x1bd43928431072e 0x16542d485f70e3e))) (q (q (w 0xfc39084690c62 0x1b6c17d84450806 0x29639484d91762 0x1a1436289b10e09) (w 0x17ac0d180dd11c6 0x141c29989a1028a 0x4cc5d886db014a 0xeec22f872909b2)) (q (w 0x11a431885a904ee 0xbec2228403007e 0x1cbc3f98728814b 0x20dc5eb871b0a92) (w 0x1f84340859d0182 0x117c052827708de 0x15f420741338776 0xea4234807f00f2)))) (q (q (q (w 0x16943cc860d0c52 0x1afc22b83648707 0x1c1402c871b127a 0x1bd439283831366) (w 0xbec222803f0e3e 0xe3428f80db06da 0x1b6c07c86a3014e 0xe5413b85eb0212)) (q (w 0x1a0439081330a0e 0x296052859d08be 0x133c28e818b06d5 0x1c12099c46f0cb6) (w 0x9d4136871d03d2 0xd94527868504be 0x62e38d803f0e52 0x1a6c42d8ba10f1d))) (q (q (w 0x9d644b880e83d3 0x1d5213bc12904a9 0x213217dc31d0626 0x7243a7431388c2) (w 0xe5e3cf87948707 0xbee17d831d0e61 0xc7636e81c70d49 0xf8c295828d0969)) (q (w 0x11920c8c1970322 0x1b4146c69504de 0x4740068131082a 0x1b602b8005022a) (w 0x45409781df043d 0x50a097c057000a 0x4540ef812f05c2 0x4be0368057000a)))))) (q (q (q (q (q (w 0x1ae402d82e50321 0xeec28380670efa 0xea02dc1df00ae 0x88402d82910ca6) (w 0x49c1a082630006 0x1b408e805703be 0x15c0028115025e 0x16c0c7828c80b7)) (q (w 0x1408a812f024a 0x87c0a1405b80ae 0xbfc0ef818505c2 0x1408a806d00b6) (w 0x77c17b405b80ae 0x15c002811500b6 0x16e2098b5a800b 0x482036c0e30959))) (q (q (w 0x143c44a4125879e 0x30244fc86a8824f 0x113c38580030106 0xcea097c34f069a) (w 0x2642098c2c90b1e 0x210c325412f825e 0x1b84230890c8287 0xcec3a2412f825e)) (q (w 0x1254277825f04d6 0x20b42fb865d0a72 0xd3420383ed0c42 0x15243b5418586a2) (w 0x12543ea87f30e66 0x121423f81f700ea 0x187430686410752 0x63e1a9834f069a)))) (q (q (q (w 0xfb420383f90ecd 0x1d5c1a68351031e 0x136450a812f0eb6 0x1dac2c7824a8323) (w 0x77e399854905e2 0x1d460483130dc1 0xd3c1d4834f069a 0xabc06d86430c1e)) (q (w 0x161c2f082ab03be 0xd341a984850c8a 0x1d6c0c8870b03f6 0x31ac3544191825e) (w 0x1d1416482c70ece 0x13bc273826b09a2 0x64416084d90696 0x2ec437041df87ea))) (q (q (w 0x1214321860f1812 0xd340ef870b03f6 0x4bc3ad8353069e 0x18c3b3412f89b2) (w 0x273c34541df8592 0x77c2a487450ed6 0x1d7c0c8812f0e66 0xd441a68052825f)) (q (w 0x64613f875e80a7 0x1d7a0efc4611255 0x26443af421f937e 0xd2c1338a928443) (w 0x5a2125c12f0e3e 0x1c2c00186a901c2 0x884125834f069a 0x1c7c02b87450392))))) (q (q (q (q (w 0x87c370875f025e 0x612110c1910eae 0x63c3ad418589ba 0x1d7c0c282c104b2) (w 0x6443ab80530392 0x15c3a2821f0dc2 0x1c2a097c12f0e3e 0x1874306812f1812)) (q (w 0x1d5c1a7834d00a6 0x14e10f86e10322 0x14e02982210ecd 0x692097c0751289) (w 0x17dc2d4833b1016 0x1f440b78010830b 0x63e106835d0352 0x2bea0c8c45f1719))) (q (q (w 0x15f40ee421f89be 0x88613282e283bb 0x92e1ee84590ad5 0x253212cc39d0e79) (w 0xae415e833907aa 0x1ea43cc82c10bda 0x95c03a825f0346 0x91412a82330faa)) (q (w 0x956270820f10d2 0x2264146c54b04b1 0x9b433842ab8466 0x4f414684cf09da) (w 0x15a2155c4e10556 0xce418488cb1072 0x17b439e84cf1136 0x5441bc81a30f32)))) (q (q (q (w 0x152c0cd81f1027a 0x137c155868300ae 0x2efc05785ee82a3 0x293c3bc88d900a2) (w 0x91400184df0a8e 0xc5406782a28557 0xf240278a05059a 0x3844ac84f509fa)) (q (w 0x155c3b986b108d2 0x18a42a382ab0ef6 0x13e02982450006 0x33e0e282c71049) (w 0xdd2151c27f0f41 0x2b605683bd0216 0xaae1d983630879 0xae60e28c671411))) (q (q (w 0x197c23484f70bad 0xb2c06f81c705c7 0xbde0b68a9685cb 0x43c0ddc0890375) (w 0x151c34d42ff82da 0x43c084880c862b 0x21344c8873c8683 0xd2e03a845f0a96)) (q (w 0x1a0a1a6c42d11c9 0x6460c8854b06f2 0x20c300434f8696 0x27641ff837706a3) (w 0x1dbc2b184250826 0x15bc1a68683095e 0xd2c151845f171a 0xd361c88357069e))))))) (q (q (q (q (q (q (w 0x1d445f83fb126d 0x844238435380e6 0x6a43ea80110d42 0x1f8c0f389368423) (w 0xdac1d988b68737 0x1f3c01e8352873f 0x24294839f117e 0x22e410886830696)) (q (w 0xd3c1a686fb00ea 0x1a0c1a8845f0546 0xd3c1a688b90422 0x84603a845f0696) (w 0xd360b688d30021 0x1114172c41105c9 0x10f40a386dd0cea 0x304085810901f2))) (q (q (w 0x18c3eb8811077a 0xc1a085c45f0a96 0x5bc45c80c3097a 0xd3c1a68600869f) (w 0x285427086830106 0x42e108845f0216 0x155425e86fb06a5 0x1a0c0818025000e)) (q (w 0x42c089810f0942 0xa8c22f85290422 0xd340b18352869b 0x94151845f0a52) (w 0x43c25086830206 0x131a012c2110216 0x28521a6c4d30722 0xa041c74025804a)))) (q (q (q (w 0xa060298bcf0afa 0xa040298cd305c9 0x1b7433a86c100f2 0x1bdc39c803b028e) (w 0x40c01280630fae 0x42c0098113021e 0x9622f854b0422 0x51c165846d05c5)) (q (w 0x36c33a8445077e 0xd2c07f81df0fd2 0x18c3eb819102d6 0x9403a82a30a96) (w 0x64650984c68217 0x42c11b8171143a 0xa8c22f8025072a 0x42e2188568804b))) (q (q (w 0x8460e9815b0b4d 0x213a140c4a30c95 0x129c0a142e38ada 0x6c600781b08287) (w 0xd2e3718a650e41 0xb7410489070921 0x25fa104c4a30ada 0x28442a2434f88de)) (q (w 0x15b45528233108a 0xd4e237859886a3 0x2ea41d485cb035d 0x314221897d071a) (w 0x11c0da87950236 0x2b7c0ac807500c6 0x47c152876d0c0a 0x71c378411b8ef2))))) (q (q (q (q (w 0x1d540de811b023f 0x72c36a411b839e 0x118408f411b8236 0x374042880c871f) (w 0x1a6c3aa860503b2 0x47c0e581cf0daa 0x46e1c7811b0546 0x11bc3258c5b0949)) (q (w 0xab4157827903ee 0x15c208fc8070f5a 0x1ee029808100f6 0x18a040c23717f9) (w 0x766201800306a2 0x15b433881331885 0x2a8c34243518d1a 0x1a4c1b7895f12ba))) (q (q (w 0x1a1c33f814b06a2 0xebc34c84070cfa 0xc230833308be 0x27fa1a8c0630d2a) (w 0xebc34c81871856 0x11242ff864900c6 0x18a42348445187e 0x1e6434a87ad104e)) (q (w 0x19f407081bf0b46 0x19ec343867f0d22 0x118419983510136 0x26e029845f075e) (w 0xca0dfc1e308f9 0xcce16e8a490436 0x15b403a80830651 0xd464498a648653)))) (q (q (q (w 0xfa420685570905 0x136c1e081f4873f 0x11bc140820b0c4e 0x82e03182370ec2) (w 0x10e2140c4451531 0x8dc57143bf896e 0x5821e3c7cd02e2 0x117c1e3867700c6)) (q (w 0x12a21e3c49f0226 0x19cc16884d70232 0x1bac0e280630f1a 0x51425443cf8e9e) (w 0x173c28983090582 0x127c06d83cf0c2e 0x1d3c08886eb038a 0x41608286b100ae))) (q (q (w 0xe5450e82370321 0x4463d087cd02e2 0x444082897d078d 0x181c082c49f08be) (w 0x188c0ba844c8323 0x15ac18485bf1566 0x14f41ee86b10966 0xe441b58415078a)) (q (w 0x1a044898839116e 0x1c42d6878d0a92 0x1dec0c880630e7a 0x15c3a7845f0ec2) (w 0x231a0bac053020a 0x2df40a2838d00be 0x195c45b836d0dd6 0x244c20083131072)))))) (q (q (q (q (q (w 0x11da02fc76115d2 0x64634a807305fe 0xe241df821d157e 0x14c44e287cf084a) (w 0x41402b839106d6 0x4443b086bb0f42 0x7160ba87cd08be 0x10fc490855f17bd)) (q (w 0x1aec0e286fb061a 0x17c1d981110ec2 0x4143d087cd004a 0x64202fc17508be) (w 0x27143e78389043a 0x1d8422b883908a6 0x1a5c02f419180ae 0x1e8408282bd0322))) (q (q (w 0x117c08887610d76 0x1aec10381750f9a 0x1f3422f81110ec2 0xd341cd405f82ea) (w 0x162412886950452 0xb418986eb070e 0x15c3a78027006a 0x1a0c22f8111004a)) (q (w 0x7dc3d08603073a 0x17c15d82c1057e 0x9e08281750f9a 0x9c008816f0159) (w 0x1d840ba87cd0222 0x37c067402788be 0x134c1da81e0805b 0x17e26f849308de)))) (q (q (q (w 0x2332056c2690e9d 0x33e11b84df08de 0x1f32082c4350ca1 0x3043e5411182de) (w 0x3041d140c7818e 0x1e403f81dc82eb 0x25e42d18827086a 0x29c0ba877301de)) (q (w 0x59c37581450dfa 0x14c08880c70e52 0x71607781868323 0x1e340e283a30ee5) (w 0x68c2d1882700c6 0x5bc06081450322 0x1ca43c181670dd6 0x1baa063c111018e))) (q (q (w 0x31c088c6cf0386 0x1f341e9815d02ce 0x71c32f40c782de 0x100c20b878d0596) (w 0x1e8c32f4167888a 0x1e3416584450f1a 0x71c37541918d62 0x70c03181908387)) (q (w 0x30c35884b50a1e 0x10f42ea810901f2 0x1c20c8c3c1018e 0x7161e080c70d72) (w 0x1b3c08889ef1279 0x31c21e8445038a 0x3bc3c6873d0782 0x7160c887730dd6))))) (q (q (q (q (w 0x8c403a8acb0d61 0xe344be84351046 0x1dcc06383c10886 0x18a441686090322) (w 0x31c21e84451532 0x7143c687730782 0x64603187290322 0x16d403886b9092d)) (q (w 0x6f40e283c1018e 0x1ca403182a50322 0x102c23781608323 0xa242fc800700e2) (w 0x7d20c8c3c10322 0x3c00384db125e 0x31c1e084430322 0x155c2c141918016))) (q (q (w 0x1a0c00188910d62 0x1dcc1058aa7086a 0xa7420f86eb08be 0x2c26d80c708c2) (w 0x7160c8800f000e 0x7140eec8f917d1 0x7d420f858d096a 0x2c007800709b6)) (q (w 0x26a0e2c3c1018e 0x1ac449c809b973a 0x1e3416088790596 0xa24394825b0e52) (w 0x1184375877304f2 0x117c03187d30f1a 0x714038850f0322 0x1ac4628887883c3)))) (q (q (q (w 0x229c29a86cf0d06 0x190432e83a11952 0x188430e882d0b52 0x1e3415280ef030e) (w 0x7c358420788d6 0x2c00782c105a2 0x15a200fc0570e9e 0x146c18484451406)) (q (w 0x1d3c0e4801f103a 0x1e0c103872900ae 0x143c0f081f508de 0x1bac3b983c1018e) (w 0x1e34038873d08c2 0x117c0e280630fa6 0x14bc23f401f8322 0x18742f086411346))) (q (q (w 0x3bc10381870c42 0x11ac3c184350e52 0x12c42fe82790512 0x1e343e9801f096a) (w 0x1bac0e2873d00c6 0x64422f84610ee6 0x67c3d0401f8782 0xa3c22f801f0323)) (q (w 0x716152801f10f2 0x197459084f50a69 0x268c2ef881b0c3e 0x7c3c687d3038a) (w 0x1dcc23086eb04f2 0xe9c11841c588be 0x161437586b10b82 0x1fbc3e641e18c3e)))))))) (q (q (q (q (q (q (w 0x26cc12f80750d06 0x7c0e4833b0c32 0x17b42ef858501de 0x118437589a31036) (w 0x1a52103c45f0ee6 0x1d3c0f08003037e 0x1bac4d185df040e 0x78622f877308c2)) (q (w 0xd320c8c1910f99 0x1ac400187a10466 0x117c0c8874f058e 0x9e40e281e1003e) (w 0xb1c3588a2d051e 0xb042a181910e9e 0x3c15281c503c2 0x81e22f8279003e))) (q (q (w 0x81c39486bb0f99 0x1c005800f003e 0x82e3e6801e840f 0x239212dc1c90dd5) (w 0x2b9446180c7123e 0x32c0058007001e 0x2b1a134c20b040e 0x200c358878d145a)) (q (w 0x1ca42fd83090092 0xbe425b85648093 0x110c48f82790092 0x1b3c3a781cd088a) (w 0x67c34a87a10d72 0xa1413487730f42 0x32c103820b1186 0x3c00380bd15ca)))) (q (q (q (w 0x12600f80c70016 0xc1c05ec4bd0add 0x81e02480c70886 0x200c394897d0a59) (w 0x1143df839e8417 0xc24216820b0f1a 0x12400f8007110a 0xdac1de8773018a)) (q (w 0x31c485800f0772 0x82c22288848417 0x1d3c02483070606 0x31c10383bd033e) (w 0x1d3a103c01f0f42 0x81c4238603148e 0x7c3d08049018e 0x1e640278434840f))) (q (q (w 0x278c2c1825f04c2 0x1ac42ab874f1102 0x22443b9829d0dd6 0x117c2308003108e) (w 0x1e845538683040e 0x13e024801f018e 0x4440e486530e9d 0x3e447242078dd6)) (q (w 0x31c05e84428417 0xd0c3a740bd8196 0x6dc16082d704be 0x224401181e10d62) (w 0x714001829d0dd6 0x2c446872908c2 0x8a413c8007001e 0x2f40638683060a))))) (q (q (q (q (w 0x2baa05ec0c7060a 0x3c572845f06ea 0x6de06580070016 0x31c0db8ac50179) (w 0x1a5205ec0c70606 0x264440825f0142 0xc04b889103ce 0x10f41888441040e)) (q (w 0xc8c2c086830e9e 0x1e840278aa7064a 0x2f400f800b000e 0xae43944097818e) (w 0x1a0c00187cb0d62 0x1b644be87828133 0xe3402286b101c2 0x2641b4843f06d6))) (q (q (w 0x11655386830ee6 0xe344b888051045 0x25f43df80750452 0x11845888a9b061a) (w 0x16041de8773018a 0x25c1dc804f0986 0x7c0638aa70d06 0x4440224099817a)) (q (w 0x130c3a780990dd6 0x13c19283230b02 0x7c063800f0f42 0xef406280bd0612) (w 0x1ac2022c0970772 0x12ac1638545145a 0xc8c2ae89d90e9e 0x78416087a1069a)))) (q (q (q (w 0x1604394843d038a 0x32c02486bb05f2 0x1c05e804504f2 0x7c063800b001e) (w 0x7e00f87cd008b 0x2992024c1fb00d9 0x15ba027c82f0f36 0x14c2bd40978486)) (q (w 0x2860298a048133 0x179205ec0530bfd 0x14c55a40c780a6 0x6de0298bce8197) (w 0x15d20e2c053184d 0x14c20741e180a6 0x81e029823e83cf 0x602010c0530041))) (q (q (w 0x14c13d418180a6 0x90e029842e847f 0x18d2029c0530249 0xe4c4d0412582c6) (w 0x33c11b805e84d3 0x1d841bd801100bf 0xfdc13440cf8516 0xc1a134c761082a)) (q (w 0x5f41b08067019e 0x2c08a82690776 0x189a005c05708be 0x2e00580cf803e) (w 0x33c1b08067060d 0x7c02f862684d3 0x283c1b1845c80bf 0x9ee033843d123e)))))) (q (q (q (q (q (w 0x594313805f0776 0x117c3b0801f15be 0xeec1b0827a80bf 0x9a4067828b000a) (w 0x1622f805f0016 0x14005c3610ba9 0x282c14f860a800b 0x1d8420a869503c6)) (q (w 0x1004014859d01ba 0xe02014c45f0776 0xc8c290856709fe 0x10cc234878f088a) (w 0x100c1dd845f0ec2 0x1e6431480050b3a 0x1ca401486b114aa 0x1e32014c00500ae))) (q (q (w 0xc8c2908567024e 0x10cc234878f088a 0x168c3cc87ad0c52 0x36c08181a10d62) (w 0x167408884030052 0x15c39487610d9e 0x58c0cd8145000a 0xa40b686ea8053)) (q (w 0x12d42f0894e8053 0x59c234850f0c62 0x1bac3c681c30596 0x1114533805b0d62) (w 0x100c06d8103021e 0x110c2ea843d123e 0x1c01483bb0b3a 0x1d8402b8729000a)))) (q (q (q (w 0x1340d0400588be 0x16a42ca82070b82 0x11a445086310bee 0x111402d87290d62) (w 0x247c06d81130206 0x1bf43bd85d5087a 0x7c1dd845f0ec2 0x7240cd859d0806)) (q (w 0x4840bd84688053 0x168c3cc85910c52 0xb1c06f896f14aa 0x44c15f405b8392) (w 0xe4445b405f850e 0x105443c83190f1e 0x16c35887cf0836 0xa40a281630d9e))) (q (q (w 0x100c002874f0ec2 0x238c02f87290b3a 0x1baa014c45f0776 0x117c06e802905ee) (w 0x9e41848c708053 0x2a6c51286b1070a 0x36c002874f01fe 0x19c31a87290016)) (q (w 0xa41b0801f0c4e 0x994270848080b7 0x5f41b681690d06 0x96c08a84150d2a) (w 0xe3431a805b0dd6 0x110c48f80db00ce 0xa41b0800b0c4e 0x143a7845f0ec2))))) (w 0x2c01f0776 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14966702233),(2,131955825270898),(13,14362787926),(14,74960485185570016082788383),(15,1966227),(16,1072086299564922611997169942559),(17,963870386419859479),(18,14429347855),(19,16107888823),(22,2398324453402820730905),(23,105562713768000),(25,1121499123901980838),(27,1121530462801936498),(29,122058274218099),(31,12214255649),(34,16107659411),(35,87971601817735),(36,93696215596118192817561625),(37,7084391984856363483169),(39,299607786041985620508739362830),(40,136905372786864),(41,3122240456195116056904715727660354541403062278),(42,529884280459922632698105167897),(43,1581239),(44,58639802121807688792850546),(46,106114617384993),(49,2039994),(50,67103500501862538332569746),(52,139101174218782),(54,11437526309087280939033),(56,16913399994),(59,596754201476666822926271717521),(61,1751926095852224527),(62,999920077314154653),(64,1139543212044017803),(71,11745353867),(75,999901933895573618),(76,1823976541990764550),(77,1004408832259227801),(80,558501335617142812),(82,118209714733110),(84,708186330525489717430808944659),(85,6957173539756478022558477596229657),(86,1080961229093216320),(87,1020135438932980290398430953497),(90,34457485285851971472023567),(91,105565599539264),(92,8892402621749917139120),(93,1540340479806595097),(94,27179909204),(95,1139516821147476125),(99,26039058516),(100,1017931725769457778),(101,15089702383366206349318),(102,7932942212246935855218),(103,16107257990),(106,3800425643783286415385),(107,121506505072786),(108,16624574865262352122691598),(110,118207097659506),(114,9335174015815440154808),(117,596759038360658491652330012787),(118,16980115520),(120,9150404801458388541468),(121,1288055334031802390),(125,48362899551842422576168988),(130,8855473031125716385817),(131,873798943695364234),(133,1139540461721452699),(140,1080966175754780699),(141,1134975279509544985),(143,127247965455200005283831830),(146,842273747042017394),(148,122607827943471),(149,105563720744993),(150,614085060385566118166249226354),(151,87971601817615),(152,96723400707105666021908512),(153,9335137999664616849522),(154,106115422748829),(155,16107954206),(156,106115422724241),(158,16912957555),(161,136905372786802),(163,102266796138550),(168,69822329095762210667618330),(170,8191070527389523124363),(173,968361891486474387),(176,9150666050929243381894),(178,1080966725577695366),(185,837756402579759239),(186,1035946122198278258),(187,460550267830307604527801688089),(191,103371643899066700337438802),(192,15054128499942016876576),(193,864793393505976353),(194,8782872670736502354517274006904854),(195,1540297599927115798),(196,8892335052909884924079),(197,102266795638815),(198,138550948593688),(199,1017916332405285031),(200,131955758211187),(201,16913031354),(204,1135044007845879987),(207,139102583791803),(212,13087760559),(213,1116995523670392952),(214,16711999683),(215,12618117929805699014681),(216,107215269904417),(217,64987289796530653948436616),(219,15089589791726120427526),(221,8191070525740255682695),(223,1121502421832638609),(226,222659494051933),(232,14362001441),(236,136904164188249),(238,74962440743135703331070106),(239,14765252747),(240,17530678889124769464139782),(242,64986847074673984699244608),(243,224307083681817),(244,9298280540310458040422),(246,2398324453952106733582),(247,31131869222130632009891854),(248,105565599457344),(249,23757471843),(250,124258908258418),(252,138549069242398),(254,886453927976544622506295017478),(255,837755296490463263),(260,1121523315775291575),(261,67103537417881881115041939),(264,968374535870193809),(265,837743755846893657),(266,1116995523670302840),(271,15503999174),(272,8228036080277469257743),(274,86445095576560315211653142),(277,87971601760398),(278,1139543211842592913),(279,1342104577746755594),(280,1540278906014588953),(284,12618090908758831423510),(286,12987070844371237863453),(287,389297484288523703855386854194951345029126),(288,136905372721297),(289,30226576737902871051460623),(291,8523413698179507806374),(292,106115422871694),(293,9335115470120399896733),(294,8191196629279070929041),(297,999899734335611001),(298,69822365989283343435554842),(300,131953677688890),(302,1734183115005916078102),(314,7084252366119948566561),(315,127008559784000),(318,139104395665583),(319,1974487),(320,1585388572990169120),(321,11289920815357093109778),(323,102816619585650),(325,102816350888050),(326,131953677688947),(328,100067571810419),(329,12550791310),(331,87421711753366),(332,102816283877515),(333,8781695141208057913558),(336,127004734013511),(337,16913195123),(339,105563586494497),(340,85771571175457),(341,1035949974516048026),(345,6308998163284021731350),(346,1121499123901980847),(347,11806758476516061282336),(361,13872496536164938293303),(362,12617964798071512768543),(364,6899906522572792053874),(369,1004405533053411494),(370,4464630030376085217305),(381,1135012671697158205),(383,8191322745461934268551),(389,85772108693537),(391,107295856132375647535620130),(392,120960373448863),(394,16912613491),(396,562998336295469085),(398,837756402310529057),(399,5903674260600472608903),(404,1004403331948601359),(406,6936818045460558168178),(407,594259581756525371023258951818),(409,136903694704823),(410,138555109621880),(414,1400667318371409945),(415,83567246057496),(416,9298127374490807648380),(418,1040438177758855306),(419,127006546509878),(421,86445391152376732155379726),(423,1121527164602876018),(424,86445095972907320600690719),(425,1135043461042815090),(430,15168037003),(431,8781514957079915708431),(434,138550948839478),(435,8191318241861233107059),(440,1612416770911297606),(441,1085473625417654417),(444,837756396002205711),(446,139101174235293),(447,126457260597382),(449,131954280505375),(450,131954281480225),(453,972888033719689352),(455,1135029709965631513),(459,1135043459901522009),(460,138550948642846),(465,1035946121862733938),(471,14362820694),(472,1522279351851835410),(475,14295916658),(477,14430134386),(480,14161174642),(481,963886882650996851),(488,42041297796418856933272514776873041942),(491,15503728694),(493,138550948626460),(496,138553901662310),(498,136905372721345),(499,4464630027627306311705),(501,118207700803608),(508,16712081583),(514,105563317084191),(518,1080963976328306711),(521,1121515618656944322),(522,977399330331181209),(526,86871888822305),(527,842266599142613106),(528,6309507128873035325576),(531,1139547610090487922),(538,131956831084615),(547,105563317084184),(551,16175128751),(552,1121502420691779617),(557,594280735338629160863854174222),(563,1139531665628430507),(566,1116994972370542650),(567,15504007282),(568,15436898419),(569,1139547057717338269),(570,206716307021912),(572,11843201539279130247199),(577,67102836166820424820457494),(579,87971601719435),(581,37783396393906147640672288),(582,86871620321313),(583,8523400165387843002538),(588,1085463728604979342),(589,107212987293711),(590,1085494517279613073),(596,19647258430245742634549270),(608,1071986468854382766),(610,138551351525440),(611,129755929460851),(613,1121496924475826326),(614,15237537589268316872726),(618,9150449853955188408377),(621,7158178972145177116786),(625,1040428282691068039),(626,124808731189362),(628,842273196547858547),(632,134705409843314),(633,116010692010099),(636,7626953570371634206016490371997718),(640,10552181672741024563231),(641,134704335839346),(642,136905641074802),(643,118211057238130),(644,1017928977057505394),(645,1017935575871864946),(646,9298276030116244635762),(648,2039867),(650,1135043456009175133),(652,9298023807094151676058),(653,4464634533977860276256),(657,1139543212044009646),(658,1139547061005811827),(662,1035949972367917177),(665,999910180501217394),(669,1135024764043100249),(678,224308694499386),(682,6899902032168378056819),(683,131955757875289),(685,136901748514982),(687,136901748514951),(697,4464580488031405129753),(699,1747451634491162658),(700,282280554242613596177798807570),(703,1842027226665943074),(705,26599578080260235488075790),(706,3514655),(707,3547439),(709,31133086873872682381991961),(711,16980516913),(713,3514649),(714,3547417),(715,136351925117048),(716,1135043460707270770),(717,160950038534037874867708354574),(718,118761685311602),(719,138552827338838),(720,8191178615430451437703),(724,3547423),(725,16174915754),(727,842274297670410354),(728,1139547611097301186),(729,968361341126533234),(730,87971601784979),(731,8191196629278802469009),(733,3186987),(734,842274297670066290),(736,1288059732078305294),(737,7785237651419573567602),(739,1040432130981970062),(741,2810191),(742,3186995),(743,842274297670320242),(744,138555109695602),(745,1098993770350174322),(746,118207835979890),(748,8191322730618527293575),(749,299601136580997818180438376462),(752,3547447),(753,1085463728873529489),(755,76472749390855507809615905),(756,999886538987937931),(757,124804368777350),(761,12416573610),(763,3547457),(766,134155922456690),(768,711649014735487006),(770,106113543676046),(771,102816619348082),(773,120960709116018),(774,3481935),(777,3187027),(778,1035908187906162790),(780,26296202859679909463449614),(781,107214867447922),(783,3514711),(786,1121512317907263602),(787,131951194357894),(790,3514721),(793,1116972981198831736),(795,100616052662419),(797,3383655),(798,132503433502859),(799,3449191),(800,3481959),(803,64986551913254707258335368),(807,846779546565034098),(809,106115422896285),(810,1035914781552861214),(811,9335052415876453646490),(812,1135033562417520711),(813,16175087821),(815,4464634533977927385120),(816,11806208973589243494429),(817,102265185525790),(818,623991300930377615586722439200),(820,7896026202252887867535),(821,14161469587),(822,1121520566325100658),(823,8191318250108308570227),(824,12483428467),(825,118208037216370),(827,102816619257970),(828,126458267099283),(832,999917878961684594),(833,1425454),(836,56523997470041351178502278),(848,124258371461295),(860,1139532765609566362),(861,7158178974346951868550),(862,16912957541),(866,819741997224288271),(869,963872582959571002),(875,1818670),(889,1116992773347090489),(893,1139532765072941213),(899,63475173277808086433841299),(907,9335137990867450216649),(908,1540287703315832914),(923,1957934),(945,842274297670353043),(972,3383583),(974,122055589707910),(976,16913399923),(978,115462278439071),(979,2941215),(981,1072112597870639041122626953241),(982,3449209),(983,626470506440229363530265460768),(988,3383599),(991,136901480038550),(994,36573843430029008950460454),(995,126456320385126),(996,102816619348115),(997,12282380438),(998,16107651187),(999,999917328266371207),(1001,136355549724761),(1002,102816082608270),(1003,136351925076083),(1004,828762948495417479),(1006,1292558934397468686),(1007,1080969474154668091),(1010,1117010367815032890),(1013,11437526296992653131814),(1014,106114617442457),(1015,102816149790862),(1016,7084261373319203307553),(1017,16980517096),(1020,1139543212849643722),(1021,19647258394216945615552526),(1023,963850593868234838),(1024,106115422724249),(1025,36573400636101000828477472),(1027,3449143),(1028,9150449851754554531870),(1030,1134987379708313724),(1032,837749804301860922),(1033,3481903),(1034,999906332143501468),(1035,12282175623),(1036,14899970243),(1037,3383607),(1038,36574286084320138514333728),(1039,36574286102347181071794201),(1040,19647073926779507122053142),(1041,12323506031598225670158),(1042,16926990828142991851642902),(1043,3449175),(1044,2810143),(1045,1292581477405999126),(1046,3383639),(1047,11806461178467179749408),(1048,10588822942266880737311),(1050,96768768483467),(1051,819735405792378934),(1052,139103053611202),(1053,7084391984306607669281),(1054,2892119),(1055,6789108968389319221393),(1059,1139516821147631770),(1060,9150422813657874776121),(1061,3394597262067920928800),(1064,122060220686486),(1065,139101979762863),(1067,118208238706835),(1068,1116998272919207993),(1069,1135044010932404326),(1071,12282372246),(1072,105563720712225),(1073,864793393237540897),(1078,86871284777103),(1079,102816284008587),(1080,8781492448984833335435),(1081,14508844000472858901004302),(1082,76472749318795165126877341),(1084,1117024661869609017),(1085,842274297670213779),(1086,1085498366644265136),(1089,1071950180943773742),(1091,122607291736199),(1092,968376734893449369),(1095,710654055225011278907630157849),(1096,131951998918671),(1097,12550791183),(1100,132503433502890),(1103,19647258394225192691040270),(1105,1139543211440177346),(1106,8191178614880561406087),(1107,13872496542762075086873),(1108,13208332681418425950255),(1111,122059347435603),(1112,710654055225011279457386168352),(1113,139104597450972),(1115,9335052415876587913410),(1118,19647258430258388293386262),(1119,86871082655759),(1120,1135009371282333711),(1123,2730433392477196206094),(1129,14899765402),(1130,105563586428961),(1132,138548666589208),(1134,1071958427885158542),(1135,1000285777286411089550051131417),(1137,999917328870465671),(1141,13872496542762007986201),(1146,684627416971264024),(1147,151046518514938761147261861910),(1149,12953551008),(1157,139103120760986),(1160,1585317652208025625),(1161,999917328870744214),(1163,131955825467451),(1166,157786093322272),(1167,122059885224090),(1169,10551929440923711389721),(1172,16926990841650492131688462),(1174,15089999657227778498594),(1176,1022432576684834975),(1185,999917878961627271),(1187,7932973748439779303562),(1189,1544765462205054998),(1193,16926990841650492131721238),(1194,136353804386393),(1195,106114684551321),(1196,26599578134303431016497166),(1198,26599578080260235488083990),(1199,26599578080272879938953242),(1204,5903665248452677296264),(1205,4827785482278861670450123669446678),(1208,1080990366620311591),(1210,136905372475552),(1212,10551929453568162258970),(1214,1892574),(1220,122060556353741),(1224,1974494),(1229,121509458231453),(1230,138554573168861),(1231,16712081584),(1233,11437373169657520209951),(1237,851278747542053002),(1238,122606015725596),(1239,139104932995303),(1241,1288055334098952214),(1252,849303339624973870246088081440),(1253,2072817),(1254,105563317993505),(1255,139104395731089),(1256,710650429111635222223405711385),(1257,96723215973969593341706272),(1258,10551929449170115747865),(1261,136902150979729),(1264,1441187618913452057),(1266,1085473625686147217),(1268,7933018794883762348185),(1269,2908499),(1272,8191029988944757440598),(1274,1085469776657375290),(1275,103375628089503363965288518),(1285,7564079388915934544008),(1290,1949911),(1294,122060556165259),(1296,120960373448843),(1297,1139543211842412689),(1300,103373709511025554413051926),(1301,124832142809185222264086550),(1302,1121515617918664857),(1307,139104395952316),(1308,1139543211641413819),(1309,1139540462862344349),(1310,139103389196475),(1315,131951864848417),(1318,131954348662943),(1319,16980517040),(1320,57124143269711187126960142),(1324,87971601793166),(1326,1004403333963006102),(1329,1139516821147631786),(1330,10551929453568162258958),(1334,8781474434036232544391),(1338,139104396099760),(1340,4665484102188652763256395961466894),(1342,136904701575321),(1350,8781474434035964100750),(1352,8191178615430451503246),(1354,12618117929806504124441),(1356,1585333595462623264),(1357,102816283967647),(1360,819742553758736438),(1361,100617059246103),(1363,102816284008602),(1365,833253901725696136),(1366,8781519470032237764750),(1369,544986136809275417),(1372,8781672607813335302286),(1373,122105197422654854925770786),(1375,139100771664029),(1377,1139543212044017839),(1378,103366643802266),(1390,4827785482278861670450123736801302),(1391,8191228173170173534365),(1392,999918428382363802),(1394,873796744135131270),(1397,8486502191235264069766),(1403,64684099083895969310842941),(1406,8781668103664690380938),(1407,968376734960574611),(1410,16980517009),(1418,824246153117778006),(1420,963870386017198219),(1426,105563720646689),(1427,8191142586633432514695),(1428,8191142586633432539271),(1430,824256600088977543),(1434,999910180568653971),(1437,1035945574924869696),(1439,130854300278954),(1440,999886538719502471),(1447,968383331963191431),(1455,139104865853560),(1457,1071953480082710663),(1466,16980582641),(1474,1071953480082833547),(1478,1818799),(1479,127004197142558),(1482,58639839069350577686372486),(1483,122056126210131),(1486,12953264273),(1487,16175055023),(1492,1135033558256771143),(1496,1949855),(1497,8191178615430451511449),(1499,130302598029450),(1515,122059885076619),(1527,71938244446040934288015515),(1531,122608969900166),(1533,100617059246230),(1534,139104396001450),(1540,1504242962169978911),(1541,12322888959833321889823),(1548,1771099121151472033814),(1556,1441218405574606873),(1558,139100771704989),(1561,1040432681274515591),(1562,837770698042949747),(1564,55012581810496695578968118),(1569,16912957584),(1576,106114617417881),(1580,139104396042416),(1586,15237276345301798739990),(1603,87421510402190),(1607,139104396050625),(1609,14206428078128464511811598),(1616,130857722790027),(1620,13208332681419566800943),(1625,130853628944519),(1642,11806208971939774726173),(1650,122607760752670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576197 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1762005c45f0d01 0x12c41d402988c6 0x16e20480d48097 0x89202fc45f0555) (w 0x624038406781c2 0x1adc17480030eda 0xb0402b875505a2 0x274451580ae81ab)) (q (w 0x18c057c0e10f2a 0x1d540e4856d0f1e 0xebc35b853b00ae 0x664437411185d2) (w 0xb7c3ec887b0022 0x14443a141158006 0x1d5208ac76d022a 0x72434d86b7037e))) (q (q (w 0x7dc60c4121838e 0x216c028849104be 0x19941b6836f0f1e 0x1adc29d81c70b06) (w 0x15b434180030106 0x1de4378872f01de 0x11ec2b681e880a3 0x2ea44498582824f)) (q (w 0x1adc29d812702cf 0x49e37881210ef2 0xfc431085a906a1 0x4845d481d901de) (w 0x11ec0f441218e5e 0x18c02881270242 0x1bc422f87790ada 0x83c2ad405188c2)))) (q (q (q (w 0x1992090c77902ce 0x1d0c09086830412 0x101435b853b0222 0x117c0288057022a) (w 0x1e3a028c4610de2 0x15b400186b7015e 0x4560e483970ef2 0x1adc08880af04b1)) (q (w 0x1d540e487790ada 0xe5c5fd80af80ae 0x14402b8755022a 0x44622f84610de2) (w 0x1e544168aa3030d 0x15c3aa8115015e 0x11843788051072e 0x48622f87790f12))) (q (q (w 0x1d0c07b88710021 0xb0406a81110fb2 0x9b427784950a72 0x15b43b6865d0d36) (w 0x1d5408a80af0f2a 0x1bc4028839700ae 0x48422f878f08c2 0x2e14136869a81ab)) (q (w 0x2fec07b8101101a 0x2bc3c780d5041e 0x15b402b8755022a 0x1441cb84610de2) (w 0x61433340af88be 0x125456e82d30912 0x127427184ef17ee 0xe5c2b6869b04da))))) (q (q (q (q (w 0x72422f877901de 0x1cbc16484610de2 0x3560288795015e 0x44634d82e106e5) (w 0x7dc2d485010931 0x125429c85730cce 0x71c165869b09de 0x1d5413581110d6e)) (q (w 0x1bc43bc856d01aa 0x1441cb879508c2 0x356057872f08be 0x256430c84fd023d) (w 0x17040e382cb0b46 0x1a0c00180830d6e 0x2e743aa411181de 0x72408ac69b0d6e))) (q (q (w 0x1e3a090c6f1038e 0x1bc43bc811101aa 0x117c02883970f2a 0x35623080af0e5e) (w 0x9b424c837109dd 0x26cc532868300ea 0x1a6c2d486410f1e 0x2ea40c386210c3a)) (q (w 0x3bc09080d50f12 0x1443ca80af0e5e 0x117c23087790de2 0xeec21e40518ada) (w 0x3561658052815f 0x2642088c0391415 0x17ca093c78f00a2 0xcb415d41678466)))) (q (q (q (w 0x13e20b4c2870b7a 0x22c24c417b8592 0xfbc5cb846882fb 0x17b42fa882d0c5a) (w 0xfc400c823e8313 0x161430f81230152 0x37c4d185df0b26 0x2a400a81e08033)) (q (w 0x2b200ac04d0246 0xe0c375404d84da 0x1cc40e486dc8153 0x1bc40e48754815b) (w 0x17ac1aa821e8333 0x15b43ce41bf8022 0xd5c2f580ea8387 0x3ae00881c30c4e))) (q (q (w 0x7861b784090b05 0x7a61b782d50695 0x7d406d827903dd 0xc0f487ff10a2) (w 0x209c2c285c10d56 0x126c12885c50b92 0x7ec1ac85eb0c02 0x189a0f4c683106e)) (q (w 0x1e940f442078ff2 0x2bf416c83590452 0x17ac00883570386 0x3ae0df861501d6) (w 0x6fe1ab85eb040d 0x7a640c84571029 0x64c00881c3037d 0x3ac00881a90022)))))) (q (q (q (q (q (w 0x1ac421a81ae81d7 0x6fe11a8ca08327 0x254a0e1c00f01d5 0x1a92103c2cb01be) (w 0x8263a0846d103e 0xe620ffc1ff0db9 0x2794375420f8272 0x87e0e3848d037a)) (q (w 0x87c19083270731 0x17aa10fc1c7083a 0x2b7c22180c900c2 0x117c0ac8605008e) (w 0x11e42b83bb00ae 0x11c185802901f5 0x72c0de88570ba2 0x215c07d4225843e))) (q (q (w 0x6f407dc30b0052 0x11a11ac21f0396 0x89411a80bf0c36 0x11e10f8057037a) (w 0x11c15181bd06f9 0x72c0de821f01f6 0x2fe0de89db008f 0x11c05f89750d29)) (q (w 0x251a023c3eb037a 0x2e7402340bf91a6 0x117c01d80c881f7 0x11c0de8956843f) (w 0x11e07d869504e2 0xa5a07dc4150015 0x11c04488d5021e 0x43c0de845f0372)))) (q (q (q (w 0x11c04489cc844b 0x6f422f81b9044a 0x44420a41b9821e 0x6f43058861164a) (w 0x16740dc8009008e 0x106443040dd81ba 0x4ac2ce80dd1336 0x3760dc8009008e)) (q (w 0x218409587cf1335 0x6e4004804708be 0x117c0b1803a8223 0x6e4023812b01ba) (w 0x4ac22f807c81bb 0xcaa03ec0470372 0x3740cb807d1216 0x6f422f841500de))) (q (q (w 0x2c9409581110012 0x1f602381b910c2 0x1bc1b583770715 0x250c04e40dd8012) (w 0x4ec0a080d301ba 0x2c94081803900fa 0x6f422f88610256 0x48203ec1b9008e)) (q (w 0x117c1de815d0bce 0x9d204ec0470256 0x244c1b540d382b2 0x1a0a06ec45f10a2) (w 0x70436e41118bc6 0x11c43041218d82 0x3e607c83a28277 0x46a0a0c26d0d05))))) (q (q (q (q (w 0x1524057803f08ae 0x218c0ac82110076 0x4ec22389cd054e 0x34a08dc04708be) (w 0x6f442b85d50b66 0x46c07f807d008e 0xec2a5818281a7 0x34e023845f01a6)) (q (w 0xec2a5812103e1 0x27433987f08237 0x46c09580ad0a92 0x1f4023845f01a6) (w 0x10c0308968813b 0x247c105899b0fe2 0x58c1dd80af0a0e 0x218403e81bd08be))) (q (q (w 0x11c0d88b250256 0xc1404e4043813a 0x18419282a280c3 0x11c095815f0086) (w 0x6f40208421013a 0x10e0238b2510c2 0x1fc40208aab0c8d 0x218403e81bd0086)) (q (w 0x10e0238b250256 0x1bc3f880410365 0x4ac592804300d6 0x1f402381bd10c2) (w 0x3fc02581b48083 0x11c0de845f054e 0x10e04e804100fa 0x111c4e681cf03c9)))) (q (q (q (w 0x27402080431112 0x2a6a020c1bd008e 0x55c021c45f017e 0x43c0e98aff01d6) (w 0x11e22f85e9049a 0x17a4025c5eb043d 0x74c22f802902b6 0xff2014c0470422)) (q (w 0x229a023c3bd0212 0x9042ab40618aa2 0x1ae22f89550cf6 0x1be00d8333075d) (w 0x117c4aa806b0812 0x151c028406b8806 0x2762b6834e80fb 0x16a405fc9b30d05))) (q (q (w 0x11a41848631158a 0x34e222842b1566 0x1a0c34782330441 0x34c45889b3034a) (w 0x118422f86e5075e 0x31643b9411b85a2 0x1de408d80db10be 0x117c3bb80570e92)) (q (w 0x15a44d587ca8243 0x2045fe8ac30852 0x11c43b987f9099e 0x1de408d80db0242) (w 0x1ddc1d787490a8e 0x20602b845f0ada 0x6aa08dc9cb0f19 0x27544918683028a))))))) (q (q (q (q (q (q (w 0x4ee08d80508243 0x5e405041578a8e 0xeb427a80550cbe 0x198c39c815102ee) (w 0x286168854b0a8e 0x34c44789c91451 0x546168854700a2 0x244428d84cd0c51)) (q (w 0xc2451b86ea82b7 0x11141e884f500aa 0x1ac22f815102b6 0xb442a3805108c2) (w 0x9dc0ab80a102a3 0x286230845f00d6 0x1e1c090836f1055 0x27220abc6ef0e82))) (q (q (w 0x21240c3815b088a 0x152c03581f10f8e 0x152c0a8815682bb 0x1d3a0afc06b08c2) (w 0x57c09486831586 0x284238815702ba 0x152c02b846100d6 0x1baa050c54700a2)) (q (w 0x384230885f149e 0x151c02880a101b6 0xab2040c06b0102 0x216440388270472) (w 0x1cb4090819f0b46 0x8c00d86ef0e82 0x90c49440a18a96 0xb941658019040e)))) (q (q (q (w 0x198c37b873907ce 0x1b7a0aec54b028e 0x5740cf8151003a 0x8c2a380510142) (w 0x117c03580810036 0x67c18e401d88c2 0x21842a3854b071e 0x7622f8461003a)) (q (w 0x11a2040c56d0f5d 0x9e400c405380a6 0x28616880808033 0x23ac28783ab0ba5) (w 0x1eac3108667152a 0x1e320a8c2d1050e 0x1da42b6815d8266 0x1a0c116878c82bf))) (q (q (w 0x57c3c3805b0d32 0x117c3bb84610dde 0x1420c1c01d02bf 0x60e3a081830a92) (w 0xca43fd88df13c1 0x8cc32786830612 0x71434c812502c6 0x17b431484690a2a)) (q (w 0x1c043bf81210f32 0x1bbc07080570ea6 0x14422f877708c2 0x74035818302be) (w 0x1542a88ab2824b 0xc64364816315ee 0x1ac3b980a100a2 0xb4400e83af050e))))) (q (q (q (q (w 0x49422f80570e92 0xbbc0bc80b48143 0xf242d48923034a 0x14d402a865f0cce) (w 0x5dc1d585fd0a1e 0x2e3c02ac0e105a2 0x2d6035845f04ee 0x4641f884571391)) (q (w 0xb442308435020a 0x118405a810581c2 0x49405082d10102 0x204375806b003a) (w 0x1184092806b05a2 0x2cec1af85828233 0x117c2b681190dbe 0x2d402b82a500d6))) (q (q (w 0x7423081250142 0x2acc2a9851a816b 0x2dc08cc2d10916 0x15c03580b500a2) (w 0x1baa05ac0a1024a 0x4640a881270f5e 0x49e230856d05a2 0xbc0a8c2930d05)) (q (w 0x1ac05a81270252 0x2840928057003a 0x2d623088608143 0x252a050c0570142) (w 0xdb44bc823105e6 0x11bc08f896b0b46 0x49616580e30ada 0x19742f08c650559)))) (q (q (q (w 0x11bc56e41278cce 0x11a400b80d48253 0x17843148123055e 0x1884416814f0b2a) (w 0x4a200bc23112be 0x252c11840d58ada 0x3542cc836d04f2 0x48e16580e308de)) (q (w 0x412094c1d50269 0x1bcc1b280550102 0x117c00d801d00d6 0x4d60508ce50e5a) (w 0x1c7434289cf0e51 0x4d60508365026a 0x4ee3a085490275 0x20422f80550209))) (q (q (w 0x1bac035811900a2 0x4ec08c80510102 0x6c00e806b0de6 0x156050845f08c2) (w 0x14434c89cf0f19 0x4163a987410a92 0x49406a80ab0175 0x2cec00b40bb8596)) (q (w 0xb2c37c874b0e62 0x2ac0c3873a824b 0x10d437e80168277 0x14e424a8c8f0596) (w 0x49409d812708ea 0x153c165845f0176 0x5c03486de802f 0x165400a401788c2)))))) (q (q (q (q (q (w 0x257c2c1823d0c42 0xdb42d1862b0462 0x152416580d5023e 0x16543148052802b) (w 0x1884416807900fe 0x1964118895f0b06 0x1af42a486f7002a 0xb2c00b80510732)) (q (w 0x6c0358055020a 0x7422f84610046 0x19a00ac1350142 0x34c08c8051111e) (w 0x1184011801b00d6 0x5e672872d08be 0x1d4341804d0fdd 0x1c9c0f0858b0d0a))) (q (q (w 0x5400b871d068e 0x117c050801b19ca 0x9943f7401780d6 0x2ec3b4815c809b) (w 0x62029c56d0a9e 0x48c1a983190e02 0x66174805300a2 0x14405580810325)) (q (w 0x1bcc00c81570232 0x8c00d801d00d6 0xba4050845f08c2 0x14a00cc017002a) (w 0x8c00d801d00d6 0x5c050845f08c2 0x8c40fb82a080a7 0x168c40388270562)))) (q (q (q (w 0x48c1a9812104f2 0x6c00e806b00a6 0x28422f84610046 0x8c2029c017002a) (w 0x153c0cf80ab1676 0x162c0a8405585d2 0x1b2034c02f0e9a 0x95c2d181f7100e)) (q (w 0x15b4119826b06a2 0x194c11e86cc80db 0x29e43cc82790c52 0x6c04189d500b6) (w 0x1b403a845a80b7 0x1a402d86830492 0x15402882cb08c2 0x14c0ab845f0036))) (q (q (w 0x6c00e806b0032 0x28422f84610046 0x6600b801505d2 0x18a432e806108d1) (w 0x1954118882d0156 0x1ac00c86ef171e 0x117c230801b003a 0x5c00a82e90142)) (q (w 0x5e1a880be802b 0x2184246837d041d 0x71c0de8461135a 0x1ac200ac0150396) (w 0xfba00cc0151396 0x1eb4403882702f6 0x5400c88d8803b 0x26cc0a08a4e80a7))))) (q (q (q (q (w 0x188433d85a90d62 0x4cc3584055830e 0x15b402ac0550d5e 0x1ad422f86ad0d56) (w 0x7743b1405b802a 0x23d428485d30182 0x16f40b482bb0b86 0x18633b8287002a)) (q (w 0x1abc234883d030d 0x18416083530916 0x16c028818d050e 0x117c35686b500d6) (w 0x14c00a833f0d3e 0x156355805480b7 0x634245891d002d 0x1a8c42c805500a2))) (q (q (w 0x1ac2b6805300b6 0x1a7c22f86ad0d6a 0x14e00a86a7067e 0x63202ac01511b1) (w 0x8c00c80550c0e 0x5422f805301b6 0x4e433d405388c2 0x1e64314823d0d3a)) (q (w 0x1a8c35a818d002e 0x15634f86b700ae 0x107424681390319 0x1ab4230802300aa) (w 0x64029805708be 0x26bc3b94015802a 0xcca00cc45f002a 0x6c00a8a3d1146)))) (q (q (q (w 0x11c422f8759075e 0x167c22f80190ee6 0x18c00a401988be 0x209c21a83f080a7) (w 0x7c1a240558b46 0x6b425189cb0922 0x208a02dc0150ada 0xe94510805b16ea)) (q (w 0xeac1b68445074e 0x18a41f783f11222 0x16943cc88270c1a 0x38403580670b46) (w 0x1f400c8053002a 0x8cc12e86828033 0x7dc08b87630452 0xb742af80330576))) (q (q (w 0xebc143819b002a 0x181a029c45f0036 0x6c1d7805301b6 0x19b2029c01908be) (w 0x13bc00f405b876e 0x181c2d7821b022e 0xb74031855f0066 0x66c00a845f0ada)) (q (w 0x50c39340338032 0x209c1f8836f0e52 0x5403580670b46 0xa6c04e406181c2) (w 0x117c2b684a308de 0x1a0c45f81ec80db 0x21f412083f904be 0x15042a285050846)))))))) (q (q (q (q (q (q (q (w 0x5422f856d094e 0x15403340798336 0x1ac03c805581c2 0x152033c01500da) (w 0x874111856d09de 0x1b4034806100ce 0x14c00a803300c6 0xaba00cc06b0032)) (q (w 0x31a019c18503ee 0x19fa029c9f70c26 0x18623086eb0482 0x6605a8019002a) (w 0x117c00a819f00c5 0x54036801900fa 0x151c0cf805080cf 0x1ac1f2805480d3))) (q (q (w 0x6402b845f0036 0x156033801500c6 0x19fc375826f133d 0x118400c801500aa) (w 0x64228801480ab 0x236200cc46100aa 0x1ac400a8019135e 0x196c2d840558032)) (q (w 0x6446c80150d56 0x6402a84710d62 0x154036801480ab 0x1d8c06d82b280cf) (w 0x23d43df868303ee 0xa1c15a855f0b9e 0x5416e80630cee 0x111c00c84610d3e)))) (q (q (q (w 0x5a02ac01900aa 0xfc403186210b52 0x154351802300db 0x1a7c03386af06de) (w 0x54035844708c2 0x15600c845f0d5a 0x19c357836f00d9 0x118434f84510046)) (q (w 0x1ac02a80570d46 0x117c00c86ad002a 0x117c22787d2802b 0x294200cc0150006) (w 0x1d406d8b9504be 0x297424781451866 0x9dc12a81670b8e 0x5400182330352))) (q (q (w 0x117c00d83af0dca 0x113c12c402388c2 0x1562a580150006 0x742f881310e79) (w 0x152c0a387d703e2 0xadc2278878803b 0x88434240678bda 0x5e11981a5002e)) (q (w 0x1e64033844f0e9d 0x151c028801d002e 0x3bc2278728803b 0x540018055003a) (w 0x1baa00cc0230032 0xc00c8461089e 0x28b453e4019802a 0x151c0d4805110a6))))) (q (q (q (q (w 0x54001801900c6 0x14461680ac8033 0x6409585470a96 0x6623080150006) (w 0x80400a82db1869 0x29b404987d4803b 0x74119818f17f6 0x761ae80150ada)) (q (w 0x10dc149886d0aa9 0x1a1c011c2330d42 0x66c00e819b08e2 0x3ac264405588e2) (w 0x152007c00f06ae 0x5400180190a96 0x7600e802280ab 0x20fa011ca4f0279))) (q (q (w 0x146434480c3042e 0x2fbc045818f154e 0x6a456187ef05c6 0xd7400a856d0466) (w 0x9b4011806784da 0x54001801908e2 0xa34001402380aa 0x1142aa4055802a)) (q (w 0x1cf411986a1086e 0x15423880150006 0x8e2a580190046 0x15b400f8cb30c4d) (w 0x8c2308662808b 0x19c230801c80ab 0x11c400a800300aa 0x8c09b40198032)))) (q (q (q (w 0x26c00a40198032 0xc00c8c51003b 0x117c00c8069002a 0x8e0f187ec8033) (w 0x18f444c80f701d5 0x15600a8bfb102e 0xce2b685e10065 0x6422f846f048d)) (q (w 0x19e00a8003040a 0x99441a80eb04ad 0x1a5400a80030ada 0x205c02a820101ee) (w 0x15600a800317f6 0x1a52034c0ef0315 0x288c00a406b9396 0x99441a804480db))) (q (q (w 0x54001806b00da 0x18840c383e0808b 0xc2cb82c90066 0x14422f83af002a) (w 0xebc0348365016e 0x14402a806708be 0x1142308399008a 0xcc2a480ac8067)) (q (w 0x18c022805108c2 0x11600c82d88067 0x2cb402280f70c0d 0xc00c828710de) (w 0x22c61c4045802a 0x8540264055809a 0x22c04384da80d7 0x5a036c019009a)))))) (q (q (q (q (q (w 0x5400181871052 0x5e22f80450036 0x8cc02a816f083d 0x1a1400a80030032) (w 0x1a4a02ac033008a 0x13a00bc699002e 0xc0403a802f0612 0x5c036804d00d6)) (q (w 0xc00c81a90466 0x1540778067002a 0x117c01980450036 0x1bac3f98050802f) (w 0x14d454c84950aa2 0x17d43d6862d0a72 0x5400182b70be2 0x11400d840708c2))) (q (q (w 0x1b7c377880908be 0xcc0228461002e 0x1e0c1208692802f 0x209c0ec83f106de) (w 0x5400183510b46 0x154077801700ce 0x117c01980450036 0x16200bc01700c2)) (q (w 0x15b41328871110e 0x4ac0b181b1164a 0x5400180330032 0x299200bc461002e) (w 0x7400b402f9062 0x540118002803b 0x31440014023802e 0x7600e8017002a)))) (q (q (q (w 0x35c4ce80b9027d 0xd740df84e51442 0x8645538093023a 0x21b41718bef0406) (w 0x92459f880104c6 0x118400c856d0466 0x5c22f819f00ae 0x7401180150006)) (q (w 0x7400a80030352 0x25f200acb8d0007 0x79c0c040178006 0x76166857f0033) (w 0x1a0a011c27318b1 0xc2b74033802a 0x13654c878c808b 0x1742027c5d5075d))) (q (q (w 0x1a0a028c00303d2 0x27d45274055973e 0x5c02cc4710a46 0x4f42a5873d0a96) (w 0x19e0018b9e80c3 0x1ae00182530579 0x1b600181130a59 0xeec32b87170e79)) (q (w 0xc3a1814511a6 0x1b040db854c80f3 0xc29680130dee 0x1c642e58c0880fb) (w 0x1ae421f83ab071a 0x514203807d08ae 0x1cec03c83af06de 0xc3a180670d06))))) (q (q (q (q (w 0x1cf400b80610e82 0x101c0c4813080fb 0xebc3a0800301de 0x1e403e873d0e36) (w 0x1e60a280610e86 0x1ae42b184f10981 0x1b4c5af84d908ae 0x1b42ea407d8006)) (q (w 0x227c0ce818880ff 0x163c00181450672 0x14b4109807f075e 0x1a0c17a82ef028a) (w 0x148a040c00300ce 0x1f2043c8b309e2 0x52c0a280670102 0x12540fb822680fb))) (q (q (w 0xcdc23f84850582 0x18a412f85f70c76 0x2a64425803d0c62 0x7f201ec4451336) (w 0x20630686411816 0xeac1c687190c3a 0x7cc01e843d087e 0x196462186390b72)) (q (w 0x84c1d780cb0132 0x234c296807f0026 0xbbc0a6814f028a 0x1b543818789054a) (w 0x1f43ca80030296 0x18740f98080807b 0x26438c86390b72 0x1bf43c184350196)))) (q (q (q (w 0xeac1c6814d029e 0x1b3c22b86b9087e 0x1fc1098013075e 0xa940a581450a5a) (w 0xf43c7878d0006 0xf603c8061002e 0x13e06d80ef009d 0x3c435f807d917a)) (q (w 0x293c13380868103 0x21e00184570d72 0x1e541b282c900f9 0x17dc417872880fb) (w 0x1e34203817f0c42 0x21c05783ab075e 0x20403e84570d72 0x52c17982ef007a))) (q (q (w 0x5c0cd814500f2 0x2a3201ec00300c2 0x1e608984e1041a 0x237203ec0031321) (w 0x1ae001806b04a6 0x12a2040c0830dad 0x92c06e408791ee 0xc2403283910966)) (q (w 0x5d44178839116e 0x3242ea800b1226 0xc0f483bb014a 0x22e4e5873c80cb) (w 0x163c2cd82ed0671 0x1a0c0d187990bda 0x2c1445f409380ce 0x66c03386830126))))))) (q (q (q (q (q (q (w 0xfb2045c03d0116 0xe3421d83ab0fa6 0x1e3414084351046 0x168c4138027075e) (w 0x1e6431485a50c1a 0x202049c0030346 0x5c04580930006 0xe344634081807a)) (q (w 0x10044cd836d0c16 0x1fc03681731226 0xc1dd819b0a5a 0x2a64457871880ff) (w 0x22e001852d0426 0xdbc4638093871a 0x209c314807f075e 0x1e240d185a30f32))) (q (q (w 0x26c46080548137 0x1e543c780030336 0x5c0cd80510102 0x1cf202ac03d00c2) (w 0x19603280db010e 0x1e642f6878d0592 0x206052819b0346 0xb240cd85ed00c9)) (q (w 0xd455c4065814a 0x244c2008aeb116e 0x1943cc81a101b6 0x20c34184e10f1a) (w 0xeec064808100ea 0x196001819b03d2 0x209c08d81870f05 0xebc03481a10b46)))) (q (q (q (w 0x15401e801700ca 0x1982032c9cb00c2 0xf6c31880698bee 0x182c222845508d2) (w 0x2c20184150722 0x3bc06f83af0d6e 0x1cbc164808701b6 0x1943a187950eda)) (q (w 0xf6030803d00aa 0xdfc1bc80790d05 0x1d41dd89130802 0xe5440840558006) (w 0x175428386790226 0x18a404983a880cb 0x16943cc88270c1a 0x205c0c640798b46))) (q (q (w 0x1d043f2852d0232 0x153c0a28065075e 0x15403f40658006 0x1d040cd805100da) (w 0x5c030803d00ca 0x15603c81a280a3 0x230434184e100d5 0x257406d805500ea)) (q (w 0x1cec3a0819b0fca 0x19402883af0cb2 0x18401e854f002e 0x12a028c03d0a92) (w 0x2aca025c10301f2 0x12c0c682090aa6 0x1c6c3a0854f08ba 0x247c1ca805f088a))))) (q (q (q (q (w 0xeec2ea8507015e 0x144030803d002e 0x200a025c003028a 0x156245865f0aa6) (w 0x17e1d787410fca 0x135438d803d0096 0x1674008404b80a2 0x15e429a80a70806)) (q (w 0xc6c2a987ad0ce6 0x254c2d182fb062e 0xf42a781a10952 0x1d0437b87390e6a) (w 0x18402584d50e36 0x1154360404b80a2 0x10541c883190c16 0x37c00586a50806))) (q (q (w 0xf4030804b01b6 0x14426a871b0e6a 0xf438d84d500be 0xf601e854900a2) (w 0x1cc42a489cb0ea9 0xf601e874f007a 0x3b40cc404b8392 0x12c0cd87310a92)) (q (w 0x12e031803d807a 0x19c2028c0031311 0x152c09e873d0046 0x69c17887dc8047) (w 0x115c51d405f81b2 0x1960a2804e80c3 0xbcc04181ef0f05 0x1962a582f500ca)))) (q (q (q (w 0x12cc20a80610d6d 0xeec4cd860b00a2 0x1440b98aea80a3 0x3241dd800b1226) (w 0x5c0cd8057009e 0xebc06d885101be 0x15242a5800301de 0x25c4041805e8017)) (q (w 0x15c032800b0d06 0x1ca400b80150d06 0x5142ea400b80ae 0x2e03e800a802b) (w 0x9ac53a404f8e7a 0x1364238813d0a46 0x8a42d580fa80a3 0x68c2d2881304a2))) (q (q (w 0x2e7c34181fb06f2 0xebc3528051002a 0x66c06d80ef01be 0x1c6c00b873b0e6a) (w 0xc005804f00ae 0x17e033804e802b 0xac411780010505 0x15dc40385bb0b9a)) (q (w 0x324c11d82c50b46 0xde460c88251366 0x14402f868303f6 0x1bdc39c819b002a) (w 0x15c38d80170e76 0x13c00580630e82 0x2cc14a85788003 0x3cc15882af0476)))))) (q (q (q (q (q (w 0x16a42f08251049e 0xde40c386210b0e 0x3bc01d868303f6 0x7440ff831d00ba) (w 0x1ce40cd80010082 0x1c6c00b873b0dee 0x2c031874100ae 0x3400740018006)) (q (w 0x9f41a4400b8012 0x1f3409e852304d6 0x234556400f88e2 0x600086ea802b) (w 0x2007c023001d 0x23ea011c0031322 0x285425c860b025a 0x15c06483bb10ae))) (q (q (w 0xc400a86948077 0x138400f8627164e 0x12200ac003011e 0x64c35886210bc2) (w 0x121c3138b410063 0x1a0c00f87830d2a 0x8c01d83af002a 0x18c3c68003001e)) (q (w 0xc4c8800312fa 0x3e03e80570e52 0x26440078a4d0001 0xc20040018006) (w 0x560018442801f 0x6d2011c0030875 0xc471403b8006 0x13e001890a8093)))) (q (q (q (w 0x2872028c0030a15 0xc299405d8006 0x1860018ae080bf 0x2ca2032c003116d) (w 0xc57540678006 0x1d60018b4080db 0x2f5a03cc00313e1 0xc59a407f8006)) (q (w 0x21e00183668103 0x1682049c0030bd1 0xc296409b8006 0x2860018160813b) (w 0x2eca052c0030905 0xc35c40a78006 0x2be00185b6815b 0x19ba059c0031285))) (q (q (w 0xc45240b58006 0x1de0018076816f 0x2a4205cc00302a9 0xc43a40bb8006) (w 0x30600182fe817f 0x244a065c0030df5 0xc0dd40d38006 0x25e001809681ab)) (q (w 0x11a06bc0030311 0x24434140038006 0x2461228094808f 0x1a0a046c08d0d05) (w 0x2d8c341406780ce 0x1de03b8682812b 0x1a0a06ec4990d05 0x5f4341408f811e))))) (q (q (q (q (w 0x1ae035868281bf 0x386004800d0385 0x2a076c04103a1 0x1f434a400b86b6) (w 0x3ce07a803a81e3 0x6f401d866914b1 0xf437540f58082 0xe644e580f78002)) (q (w 0x1a5201ec001007a 0x97c04a822b03a6 0x1d3a04ac5ed0676 0x1643e640f98002) (w 0x12fc03240598a96 0x43c02480d31106 0x1cdc00589170192 0x1b3a024c0470e7a))) (q (q (w 0x20b42fb80950cc2 0x1a5403a81930c42 0x189c02380490036 0x3e4164873d003e) (w 0xf4152808f00b2 0x16d400840498e6e 0x6f40e7833f00ce 0xf4047804901f2)) (q (w 0x2e3c687370016 0x22a436780690c89 0x11ac030836d02b2 0x1674087800f01a6) (w 0x1cf415289170192 0x1e0a024c01f0c4e 0x6c34a80750062 0x7c16486270092)))) (q (q (q (w 0x6a018c2a50f06 0x115c28387df1006 0x5ac0ef8395088a 0xf4000873d0062) (w 0xa94005805901f2 0x5640ef832e8017 0x7c523869508ae 0x6f401e81cf067e)) (q (w 0x2e3c6800b01f2 0xaa4008815301e5 0x73c19f807700ce 0x272c0054031837a) (w 0xdb406d800e8017 0x16600084c48093 0x162030c00b00e1 0x1b2c02a40598016))) (q (q (w 0x15616482a50036 0x18ec15780491151 0x152024c1fb1036 0x164030874304fe) (w 0x37c62140558016 0xeec007806d006a 0x13aa007c13d0682 0x27c24a81d3176e)) (q (w 0x7dc10c87c50146 0x310c0a0808d01ba 0x3c00d83971752 0x15241f084d9011e) (w 0xbec0148c42801f 0x11ac02485ed105e 0xa9400080c90776 0x14a014c13d0592))))))))) (q (q (q (q (q (q (q (w 0x20742f683cd105a 0xd6164882f1006 0xbb40e9812f0bb5 0x310c01a82fb05d6) (w 0xa400d83971752 0x1542a4800f03f6 0x409e86bd07c2 0x184005803d054a)) (q (w 0x1a32007c0590592 0x23c01880e10222 0xc61e087068053 0x9e406d80b9101a) (w 0x56416487eb055e 0xf2c4f583b0806b 0xfb429a81f301d2 0x187c32e8ca907e2))) (q (q (w 0x17742ef881b0c82 0x2e401888108093 0xd413c80db0a92 0x196402487eb055e) (w 0x310c0fd8159063e 0xa409e83e107b6 0xb240e681cf067e 0x2c01e840700b2)) (q (w 0x3c07681bd00c2 0x2e031800b066a 0x2a007c3ab0045 0x75c58c400b802e) (w 0xf6406883c28047 0xa622b80ad032a 0x1baa018c0bb054d 0x1a5201ac0010096)))) (q (q (q (w 0x30a4358403d80ea 0x1d3c05b80750fbe 0x434023806a8093 0x1e3439b80170142) (w 0x18c01a800b0e52 0x17dc0248694808f 0x2c394873d0002 0xea403d80c68093)) (q (w 0xfb41c680b10792 0x10d40458187009a 0x18c401383af0fa6 0x28402486110c42) (w 0x1dec37e80350f06 0x11c3e6800b0e52 0xd603180170f1a 0x4404280930061))) (q (q (w 0x6f4000809b0c6e 0x2c01a803f01ee 0x63b080630d2a 0x111a005c0bd1575) (w 0x19ac05a4031839e 0x1f40004035802a 0x201fc2e90003 0x8dc000404788e6)) (q (w 0x12e0b880008093 0x2026c16f0001 0x5b4000405382c6 0x166182800080ab) (w 0x2030c3030001 0xc1c0004063864a 0x19e143800080cb 0x2034c28b0001))))) (q (q (q (q (w 0x24c4000406b85fa 0x17602e800080e3 0x202fc05f0001 0x2afc0004077947a) (w 0x1fe03f800080f7 0x2045ca390001 0x298c00040818102 0x21e0438000811b)) (q (w 0x2047c6070001 0x2bc00040938f92 0x26e0b28000812b 0x2050c1290001) (w 0xc4400040a38532 0x2be2748000815b 0x2058c7a50001 0xfc05540b58aaa))) (q (q (w 0x2ae4238000807f 0x205bc6770001 0x2fc00040b9833e 0x2f654d80008177) (w 0x205fc0cd0001 0x157c00040c78d76 0x30606080008193 0x2065c0cb0001)) (q (w 0x140004097812e 0x10e0218000800b 0x119a000c1390001 0x32e03180cb08ae) (w 0x18ca007c38d001d 0xfc0d7409d813a 0x32e065807a807f 0x1ca43a7882f0f19)))) (q (q (q (w 0x34623c8336819b 0x13cc061800700d9 0x1e8405580b90522 0x6c012825080db) (w 0x21e42f680d10f72 0x1ca44b880cd0e9e 0xc24031812b0dd6 0x1492061c2290066)) (q (w 0x1841488081096e 0x2063d0806d0186 0x206040801f0169 0x3bc00d82e701c9) (w 0x22440168c930d62 0x1ca437580810452 0x13c036874f12e2 0x1e8400f80b50066))) (q (q (w 0xa603180288103 0x1040de812b10c2 0x1b404085470332 0x2ea41f9406380fa) (w 0x201c41382b109fa 0x3bc0fd89790b46 0x167c3c486f10e5e 0x51401985470546)) (q (w 0x10c4045406d80c6 0x232040c4d90ff2 0x25c412882290522 0x68c2d288130102) (w 0x11c401980b9004a 0x42a040c04d028a 0x2ff426787f900d6 0x1b43c1806b89b2)))))) (q (q (q (q (q (w 0x32a2045c47100c6 0x22c0fd80d909f6 0x168c31f80ef0066 0x20c031814512f2) (w 0x2cc04f40838066 0xb435884150072 0x1a5412f874f0c4e 0x7ec12780730066)) (q (w 0x68c2d288130116 0x1dc041801b004a 0x134025808100d6 0x514238803300a6) (w 0x1baa012c06d00c6 0x1b4031847100d6 0x11c40354025804a 0x18c03680250e52))) (q (q (w 0x1242634025802e 0x11c03d402d872a 0xb42b080588073 0xb6024805d0096) (w 0x33a013c0270049 0x1e3c012802d0192 0xa0400740478a8e 0x18843188c0b0e32)) (q (w 0xb3c66a400f8c22 0x12455d80208093 0x68c07381490132 0x3c2fb85a91366) (w 0x1e0c36780cf0026 0x22443c687730fa6 0xb43a7877b0dfa 0x9402b80330072)))) (q (q (q (w 0x1e840238027002e 0x24b419b400f8dd6 0x18a400c8261003a 0x1f400740138bda) (w 0x660298028801f 0x6f405c812b080a 0x3c0e381150082 0x64430401d8a8e)) (q (w 0x3c02081bd0256 0x3c2a381988033 0x7419880198032 0x6405c81f8803b) (w 0x3e0078041003a 0x30420980030021 0x1e2001c00f0036 0xc58a80d50126))) (q (q (w 0x242001c00f00aa 0x6652c803b0056 0x27a46438b4f0121 0x28b4037803301fe) (w 0xb4001801903d6 0xcc02a80cb009e 0x43c06a4003801e 0x7625e80448033)) (q (w 0x3c057801f0021 0xb1c06b83368043 0xc2435887290aae 0x36c3a7829100c2) (w 0x8400380d500ea 0x15400183e9001e 0x192012c695001e 0xb401a80c7097a))))) (q (q (q (q (w 0x9402280550192 0xe007800307d2 0x214643802314b1 0x440848c868047) (w 0x3c05780330122 0xe00187a0804b 0x42013c0d50d29 0x23541538023012a)) (q (w 0x296401580410176 0xa600781bd0076 0x31405e801d0161 0x104043801115ca) (w 0x6f401d8a590056 0x3c02a8003001e 0x3c05780108007 0x8400c8694803b))) (q (q (w 0x1240054019801e 0x56c06b844913a6 0x1bf43bd840d0d62 0xe4367803d0f1a) (w 0x6400d87d30f42 0x843a7803310f2 0x3c02a800f0006 0x7c01686268007)) (q (w 0x9a005c5470f1e 0xc007800b021a 0x1e82001c00f00aa 0x3c00180550052) (w 0x6f405383848017 0xc00780550016 0x76c42b400380fa 0x15c00e800f004a)))) (q (q (q (w 0x1f40c880028017 0x2aa005c0030016 0xc15180570522 0x2962003c00b000e) (w 0xc5200cc1db0112 0x2c00c80070172 0x3c02a800f0006 0x1e0a003c0050007)) (q (w 0x2244358877303c2 0xcc43080050dd6 0x1603e80170006 0x2084157881b0025) (w 0x3e03e80068017 0x23a009c07d0e9d 0x140518003020e 0x3ac021401d80ce))) (q (q (w 0x2fc2ea807f021e 0x14010c0550776 0x189405e40258006 0x12e425d8055002a) (w 0x2a00ac045084e 0x1e3c07a800b858e 0x1ac43bd86fd12e2 0xcc06d801f0e52)) (q (w 0x9e00280550026 0x10344b8800b0f1d 0x1ca4358877b0dfa 0xcc013803b037a) (w 0x1402a801b0026 0x140128015002e 0xfc3c640058006 0xc39486b1086a))))))) (q (q (q (q (q (w 0x1ac408c878c8017 0x255400b80310016 0x4c00280070036 0x16001801d00fa) (w 0x168c41384350461 0x15c00d803313aa 0x1c9a005c6b1000a 0x2c36286a303c2)) (q (w 0x6c019807d0dd6 0x5c0028057001e 0x3e00180210017 0x117405e85030159) (w 0xe4425e805b006e 0x6434a40138972 0x17c31280a30022 0x28402a80130162))) (q (q (w 0xc03e80450016 0x3c00280570172 0xeac19e82b08027 0x1442cc850d04f2) (w 0x12e45d8401581c6 0x7ec0018055002a 0x38c05280330f06 0x5c03e800b00aa)) (q (w 0x1402b801b0172 0x56009800f12aa 0x6606d81db0075 0x18a441683f10cf6) (w 0x1abc34e836f047a 0x28400a86b70d6a 0x15c00d80b9002e 0x4c0078955000a)))) (q (q (q (w 0x276a009c00b00aa 0x5602b868503b6 0x15c0c380190d09 0x1c9c55080150e5a) (w 0x11a4314882d07ae 0x6c39784090896 0x1afc351800f0172 0x15c00580a10026)) (q (w 0x4246400b800a 0x6002800b083a 0x1a4062807103e9 0x6f402a80f50076) (w 0x1402b800b0002 0x1e9c45440018006 0x224421a878314ca 0xb0c18740058dd6))) (q (q (w 0x14017887303e6 0x224437e89710ef6 0xcc00186eb0e9e 0x1407786ea800b) (w 0x1ca400b80070036 0x25c0808010800b 0x403384cb016e 0x1f4002400b8006)) (q (w 0x272005c00b000b 0x1405b8097102e 0x400180170016 0x1403e80a8800b) (w 0x26c0118626800b 0x4003801f00ea 0x1e03e8695000a 0x1400380fd011d))))) (q (w 0x45ce80010006 0xe004800181e2 0xc067800d0001 0xfa) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h40 h48 h59 h61 h84 h90 h95 h103 h109 h112 h117 h123 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u38 := (R u48 (R u40 (R u39 Z2013 39) 40) 48)
  have u36 := (R u48 (R u40 (R u39 Z2016 39) 40) 48)
  have u56 := (R u48 (R u40 (R u39 Z2019 39) 40) 48)
  have u8 := (R u48 (R u40 (R u39 Z2020 39) 40) 48)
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
  have good : Claims4 f s2576197 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u84 Z948 84),(R Z2222 u123 123),Z3639⟩,⟨(R u39 Z319 39),Z1251,(R (R Z2616 u55 55) u59 59),(R Z3898 u8 8)⟩,⟨Z546,(R (R Z1495 u95 95) u125 125),Z2947,Z4013⟩,⟨Z701,(R u98 Z1827 98),Z3333,Z4151⟩⟩,⟨⟨(R u1 Z102 1),(R u84 (R u82 Z1009 82) 84),(R Z2270 u112 112),Z3724⟩,⟨(R Z403 u104 104),(R u18 Z1308 18),Z2681,Z3922⟩,⟨Z588,Z1529,Z2997,Z4037⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1950 98),Z3462,(R (R Z747 u31 31) u47 47)⟩⟩,⟨⟨(R u84 Z184 84),(R u18 Z1089 18),(R (R u109 Z2327 109) u125 125),Z3789⟩,⟨(R u65 Z443 65),Z1394,(R (R u117 Z2747 117) u125 125),Z3945⟩,⟨Z616,(R Z1653 u95 95),(R (R Z3119 u123 123) u128 128),Z4063⟩,⟨Z780,(R u109 Z2109 109),Z3536,Z780⟩⟩,⟨⟨(R u65 Z233 65),Z1184,(R u127 (R u109 Z2424 109) 127),Z3861⟩,⟨Z519,(R u84 Z1437 84),(R u127 (R u117 Z2847 117) 127),Z3967⟩,⟨(R u109 Z653 109),(R u98 Z1731 98),Z3223,(R Z4096 u56 56)⟩,⟨Z817,(R u98 Z2160 98),Z3579,Z817⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u84 Z952 84),(R u48 Z2230 48),Z3680⟩,⟨Z331,Z1277,Z2624,(R Z3903 u8 8)⟩,⟨Z551,Z1500,(R (R Z2960 u123 123) u125 125),Z4019⟩,⟨Z705,(R u98 Z1840 98),Z3341,Z4157⟩⟩,⟨⟨(R u65 Z118 65),Z1023,(R u109 Z2304 109),Z3758⟩,⟨(R u1 Z411 1),Z1349,(R u84 Z2692 84),Z3926⟩,⟨Z595,(R (R Z1547 u86 86) u90 90),(R (R Z3016 u90 90) u114 114),(R Z4046 u56 56)⟩,⟨Z752,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3467,Z752⟩⟩,⟨⟨(R u1 Z195 1),(R Z1150 u31 31),(R u48 Z2342 48),Z3799⟩,⟨(R u65 Z450 65),Z1401,(R (R u117 Z2752 117) u125 125),Z3950⟩,⟨Z620,(R (R Z1657 u95 95) u128 128),(R u63 (R u61 Z3128 61) 63),Z4068⟩,⟨(R u48 Z787 48),(R u34 Z2122 34),Z3542,(R u48 Z787 48)⟩⟩,⟨⟨Z247,Z1216,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3866⟩,⟨Z528,Z1447,(R Z2907 u128 128),Z3975⟩,⟨Z658,(R u98 Z1739 98),(R (R Z3227 u125 125) u128 128),Z4100⟩,⟨(R Z827 u112 112),Z2170,Z3602,(R Z827 u112 112)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z962,(R u48 Z2242 48),Z3688⟩,⟨Z343,(R (R Z1285 u81 81) u90 90),(R Z2645 u123 123),(R Z3910 u8 8)⟩,⟨Z557,Z1508,Z2966,Z4028⟩,⟨Z718,(R u117 (R u109 Z1886 109) 117),Z3434,Z4165⟩⟩,⟨⟨(R u65 Z128 65),Z1063,(R u109 Z2311 109),Z3764⟩,⟨(R u1 Z421 1),(R (R Z1367 u31 31) u59 59),(R u117 Z2730 117),(R Z3936 u56 56)⟩,⟨Z600,Z1606,(R (R Z3092 u59 59) u64 64),Z4050⟩,⟨(R Z771 u95 95),(R Z2089 u45 45),Z3493,(R Z771 u95 95)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1155 u31 31) u55 55),(R u109 Z2362 109),Z3823⟩,⟨Z486,Z1413,(R u117 Z2782 117),Z3958⟩,⟨(R Z643 u45 45),(R u34 (R u1 Z1668 1) 34),(R u61 Z3183 61),Z4076⟩,⟨Z804,(R u34 Z2137 34),Z3560,Z804⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u84 Z1226 84),(R (R Z2538 u81 81) u114 114),Z3872⟩,⟨Z532,(R u61 Z1465 61),(R (R Z2911 u104 104) u128 128),Z3980⟩,⟨(R u109 Z664 109),(R u39 Z1765 39),Z3317,Z4118⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2195 u47 47) u59 59),Z3616,(R u18 (R u1 Z838 1) 18)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u84 (R u82 Z999 82) 84),Z2258,Z3716⟩,⟨Z393,(R u18 Z1299 18),(R (R (R Z2673 u20 20) u36 36) u56 56),(R Z3916 u8 8)⟩,⟨Z561,Z1514,Z2989,Z4033⟩,⟨Z722,(R u98 Z1937 98),Z3445,Z722⟩⟩,⟨⟨Z172,(R (R Z1070 u81 81) u86 86),(R u109 Z2320 109),Z3774⟩,⟨Z429,(R (R Z1389 u95 95) u123 123),(R u117 Z2738 117),Z3940⟩,⟨Z612,(R (R Z1630 u31 31) u64 64),(R (R Z3096 u59 59) u64 64),Z4057⟩,⟨(R Z775 u95 95),(R u109 Z2097 109),Z3505,(R Z775 u95 95)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1179 u95 95),Z2374,Z3849⟩,⟨(R (R Z511 u66 66) u90 90),Z1427,(R u127 (R u117 Z2834 117) 127),Z3963⟩,⟨(R u109 Z648 109),(R u98 (R u65 Z1694 65) 98),(R Z3203 u64 64),Z4082⟩,⟨Z809,(R u98 Z2152 98),Z3574,Z809⟩⟩,⟨⟨(R u39 Z315 39),Z1235,(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨Z542,Z1478,Z2922,Z3987⟩,⟨Z681,Z1782,Z3324,Z4123⟩,⟨Z934,Z2203,Z3620,Z934⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u84 Z949 84),Z2223,Z3641⟩,⟨(R u39 Z320 39),Z1260,(R (R Z2619 u55 55) u59 59),(R Z3900 u8 8)⟩,⟨Z547,(R (R Z1496 u95 95) u125 125),Z2948,Z4015⟩,⟨Z702,(R u98 Z1828 98),Z3335,(R Z4154 u56 56)⟩⟩,⟨⟨(R u1 Z103 1),(R u84 (R u82 Z1011 82) 84),(R Z2271 u112 112),Z3745⟩,⟨(R Z404 u104 104),Z1311,(R u84 Z2682 84),Z3923⟩,⟨Z590,Z1530,Z3003,Z4039⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1955 u104 104),Z3463,(R (R Z748 u31 31) u47 47)⟩⟩,⟨⟨Z185,Z1100,(R (R u109 Z2328 109) u125 125),Z3791⟩,⟨(R u65 Z446 65),Z1395,(R (R u117 Z2748 117) u125 125),Z3946⟩,⟨Z617,(R (R Z1654 u95 95) u128 128),(R (R Z3120 u123 123) u128 128),Z4064⟩,⟨(R u48 Z781 48),Z2114,Z3538,(R u48 Z781 48)⟩⟩,⟨⟨(R u65 Z237 65),(R u84 Z1213 84),(R u127 Z2427 127),Z3862⟩,⟨Z522,(R u84 Z1438 84),(R u127 Z2850 127),Z3968⟩,⟨(R u109 Z654 109),(R u98 Z1732 98),(R (R Z3224 u125 125) u128 128),Z4097⟩,⟨Z820,(R u98 Z2161 98),Z3581,Z820⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u84 Z953 84),Z2233,Z3683⟩,⟨Z332,Z1280,(R Z2641 u123 123),(R Z3904 u8 8)⟩,⟨Z554,Z1501,(R (R Z2961 u123 123) u125 125),Z4020⟩,⟨Z709,(R Z1850 u104 104),Z3403,(R Z4162 u56 56)⟩⟩,⟨⟨(R u65 Z125 65),Z1025,(R u109 Z2306 109),Z3760⟩,⟨(R u1 Z414 1),(R (R Z1363 u31 31) u59 59),(R u84 Z2693 84),Z3927⟩,⟨Z596,(R (R Z1548 u86 86) u90 90),(R (R Z3017 u90 90) u114 114),Z4047⟩,⟨Z754,Z2064,Z3488,Z754⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1151 u31 31) u55 55),(R u48 Z2345 48),Z3800⟩,⟨(R u65 Z452 65),Z1404,Z2753,Z3953⟩,⟨Z621,Z1659,(R u63 (R u61 Z3137 61) 63),Z4071⟩,⟨(R u48 Z790 48),(R u34 Z2125 34),Z3543,(R u48 Z790 48)⟩⟩,⟨⟨Z275,Z1217,Z2488,Z3868⟩,⟨Z529,(R u61 Z1454 61),(R Z2908 u104 104),(R Z3977 u56 56)⟩,⟨(R u109 Z659 109),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z3228 u125 125),Z4101⟩,⟨(R Z829 u112 112),Z2174,Z3613,(R Z829 u112 112)⟩⟩⟩,⟨⟨⟨Z88,Z963,Z2252,Z3697⟩,⟨(R Z348 u103 103),(R (R Z1286 u81 81) u90 90),(R Z2646 u123 123),(R Z3912 u8 8)⟩,⟨Z558,Z1510,Z2968,(R Z4030 u56 56)⟩,⟨Z719,(R u109 Z1887 109),Z3437,Z4166⟩⟩,⟨⟨(R u65 Z129 65),(R u117 Z1064 117),(R u109 Z2313 109),Z3765⟩,⟨(R u1 Z423 1),Z1369,(R u117 Z2732 117),Z3937⟩,⟨Z601,Z1617,(R (R Z3093 u59 59) u64 64),Z4051⟩,⟨Z772,(R u109 Z2091 109),Z3495,Z772⟩⟩,⟨⟨(R u1 Z212 1),Z1167,(R u109 Z2363 109),Z3830⟩,⟨Z498,(R Z1418 u20 20),(R u117 Z2787 117),Z3959⟩,⟨Z645,(R u34 (R u1 Z1669 1) 34),(R u61 Z3184 61),Z4077⟩,⟨Z805,(R u98 Z2145 98),Z3561,Z805⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u84 Z1227 84),(R u34 (R u18 Z2551 18) 34),Z3873⟩,⟨Z534,(R u61 Z1466 61),Z2912,Z3981⟩,⟨Z665,(R Z1770 u36 36),Z3318,(R Z4120 u56 56)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2196 u47 47) u59 59),Z3617,(R u18 (R u1 Z840 1) 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u84 (R u82 Z1000 82) 84),Z2259,Z3719⟩,⟨Z400,(R u18 Z1303 18),Z2678,(R Z3917 u8 8)⟩,⟨Z562,Z1515,Z2990,Z4034⟩,⟨Z724,(R u98 Z1938 98),Z3449,Z724⟩⟩,⟨⟨(R u84 Z173 84),(R u18 Z1077 18),(R (R u109 Z2323 109) u125 125),Z3784⟩,⟨(R u65 Z437 65),(R (R Z1390 u95 95) u123 123),(R u117 Z2739 117),Z3941⟩,⟨Z613,(R (R Z1631 u31 31) u64 64),Z3111,Z4059⟩,⟨(R Z776 u95 95),(R u109 Z2102 109),Z3517,(R Z776 u95 95)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1180 u95 95),Z2375,Z3854⟩,⟨Z512,(R u84 Z1428 84),(R u127 Z2837 127),Z3964⟩,⟨Z650,(R u98 (R u65 Z1695 65) 98),Z3220,Z4091⟩,⟨Z811,(R u98 Z2154 98),Z3575,Z811⟩⟩,⟨⟨(R u39 Z316 39),Z1236,Z2594,(R Z3895 u8 8)⟩,⟨Z543,Z1479,(R u61 Z2930 61),Z3995⟩,⟨Z690,Z1792,Z3325,(R Z4145 u56 56)⟩,⟨Z935,(R Z2217 u123 123),Z3632,Z935⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u84 Z950 84),(R u48 Z2224 48),Z3651⟩,⟨Z328,Z1273,(R (R Z2620 u55 55) u59 59),(R Z3901 u8 8)⟩,⟨Z548,(R (R Z1497 u95 95) u125 125),Z2958,Z4017⟩,⟨Z703,(R u98 Z1829 98),Z3337,Z4155⟩⟩,⟨⟨(R u65 Z116 65),(R u84 (R u82 Z1012 82) 84),(R Z2275 u112 112),Z3747⟩,⟨(R Z405 u104 104),Z1341,Z2690,Z3924⟩,⟨Z593,Z1536,(R (R Z3013 u90 90) u114 114),Z4042⟩,⟨(R (R Z749 u31 31) u47 47),(R u40 (R u39 Z1959 39) 40),Z3464,(R (R Z749 u31 31) u47 47)⟩⟩,⟨⟨(R u84 Z187 84),Z1129,Z2329,Z3792⟩,⟨(R u65 Z447 65),Z1398,(R (R u117 Z2750 117) u125 125),Z3947⟩,⟨Z618,(R (R Z1655 u95 95) u128 128),(R (R Z3122 u123 123) u128 128),Z4065⟩,⟨Z783,Z2117,Z3539,Z783⟩⟩,⟨⟨(R u65 Z238 65),(R u84 Z1214 84),(R u48 (R u40 Z2446 40) 48),Z3863⟩,⟨Z524,Z1439,Z2898,Z3970⟩,⟨Z656,(R u98 Z1735 98),(R (R Z3225 u125 125) u128 128),Z4098⟩,⟨(R Z825 u112 112),(R u98 Z2163 98),Z3582,(R Z825 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z960,(R u48 Z2235 48),Z3684⟩,⟨Z334,(R (R Z1282 u81 81) u90 90),(R Z2642 u123 123),(R Z3905 u8 8)⟩,⟨Z555,Z1503,(R (R Z2964 u123 123) u125 125),Z4021⟩,⟨Z713,Z1852,Z3422,(R Z4163 u56 56)⟩⟩,⟨⟨(R u65 Z126 65),Z1037,(R u109 Z2307 109),Z3762⟩,⟨(R u1 Z417 1),(R (R Z1364 u31 31) u59 59),(R u117 Z2727 117),Z3929⟩,⟨Z598,(R (R Z1551 u86 86) u90 90),Z3071,Z4048⟩,⟨Z757,Z2067,Z3489,Z757⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1153 u31 31) u55 55),(R (R Z2354 u38 38) u45 45),Z3813⟩,⟨Z455,Z1406,(R (R (R Z2776 u38 38) u53 53) u56 56),Z3955⟩,⟨Z630,(R u34 (R u1 Z1663 1) 34),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4073⟩,⟨(R u48 Z793 48),(R u34 Z2134 34),Z3553,(R u48 Z793 48)⟩⟩,⟨⟨Z282,Z1218,(R Z2513 u53 53),Z3870⟩,⟨Z530,(R u61 Z1456 61),(R (R Z2909 u104 104) u128 128),Z3978⟩,⟨(R u109 Z660 109),Z1746,(R u127 Z3260 127),Z4102⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2191 u47 47) u59 59),Z3614,(R u18 (R u1 Z833 1) 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u84 (R u82 Z997 82) 84),Z2253,Z3704⟩,⟨(R Z349 u103 103),(R u18 Z1290 18),Z2647,(R (R Z3914 u8 8) u56 56)⟩,⟨Z559,Z1512,Z2977,Z4031⟩,⟨Z720,(R u117 (R u109 Z1898 109) 117),Z3439,Z4167⟩⟩,⟨⟨(R u65 Z130 65),(R u117 Z1065 117),(R u109 Z2315 109),Z3771⟩,⟨(R u1 Z424 1),Z1370,(R u117 Z2733 117),Z3938⟩,⟨Z604,(R (R Z1628 u31 31) u64 64),(R (R Z3094 u59 59) u64 64),Z4052⟩,⟨(R Z773 u95 95),Z2093,Z3496,(R Z773 u95 95)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1176 u95 95),(R u109 Z2364 109),Z3847⟩,⟨(R (R Z509 u66 66) u90 90),(R u84 Z1425 84),Z2793,Z3960⟩,⟨Z646,(R u98 (R u65 Z1689 65) 98),(R u61 Z3187 61),Z4078⟩,⟨Z806,(R u98 Z2148 98),Z3563,Z806⟩⟩,⟨⟨Z300,Z1228,(R u34 (R u18 Z2557 18) 34),Z3874⟩,⟨Z539,(R u61 Z1467 61),(R u61 Z2918 61),Z3983⟩,⟨Z671,Z1780,Z3321,Z4121⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2197,Z3618,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u84 (R u82 Z1007 82) 84),Z2265,Z3721⟩,⟨(R Z401 u104 104),(R u18 Z1305 18),Z2679,Z3918⟩,⟨Z564,Z1516,Z2992,Z4035⟩,⟨Z735,(R u98 Z1948 98),Z3452,Z735⟩⟩,⟨⟨Z174,(R u18 Z1081 18),(R (R u109 Z2325 109) u125 125),Z3786⟩,⟨(R u65 Z440 65),(R (R Z1392 u95 95) u123 123),(R u117 Z2742 117),Z3943⟩,⟨Z614,Z1644,Z3117,(R Z4061 u56 56)⟩,⟨Z777,(R u109 Z2103 109),Z3524,Z777⟩⟩,⟨⟨(R u65 Z231 65),(R Z1181 u95 95),(R Z2381 u112 112),Z3858⟩,⟨Z513,(R u84 Z1429 84),(R u127 Z2841 127),Z3965⟩,⟨(R u109 Z651 109),(R (R (R u34 (R Z1729 u2 2) 34) u36 36) u38 38),Z3221,Z4092⟩,⟨Z814,(R u98 Z2157 98),Z3577,Z814⟩⟩,⟨⟨Z317,Z1247,Z2604,(R Z3896 u8 8)⟩,⟨Z544,Z1481,(R u61 Z2931 61),(R Z4009 u56 56)⟩,⟨Z695,(R Z1794 u103 103),Z3327,Z4147⟩,⟨(R Z938 u20 20),(R Z2219 u123 123),Z3633,(R Z938 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u84 Z951 84),(R u48 Z2229 48),Z3670⟩,⟨Z329,Z1274,Z2623,(R Z3902 u8 8)⟩,⟨Z550,(R (R Z1499 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),Z4018⟩,⟨Z704,(R u98 Z1839 98),Z3339,Z4156⟩⟩,⟨⟨(R u65 Z117 65),(R u84 Z1021 84),(R u109 Z2303 109),Z3756⟩,⟨Z406,Z1344,(R u84 Z2691 84),Z3925⟩,⟨Z594,Z1542,(R (R Z3015 u90 90) u114 114),Z4044⟩,⟨(R (R Z750 u31 31) u47 47),(R u40 (R u39 Z1965 39) 40),Z3465,(R (R Z750 u31 31) u47 47)⟩⟩,⟨⟨Z194,Z1135,(R u48 Z2341 48),Z3794⟩,⟨(R u65 Z449 65),Z1400,(R (R u117 Z2751 117) u125 125),Z3948⟩,⟨Z619,(R (R Z1656 u95 95) u128 128),(R u63 (R u61 Z3125 61) 63),Z4066⟩,⟨(R u48 Z784 48),(R u34 Z2119 34),Z3540,(R u48 Z784 48)⟩⟩,⟨⟨(R u65 Z239 65),(R u84 Z1215 84),(R u48 (R u40 Z2453 40) 48),Z3864⟩,⟨Z525,(R u84 Z1440 84),(R (R Z2906 u104 104) u128 128),Z3973⟩,⟨(R u109 Z657 109),(R u98 Z1736 98),(R (R Z3226 u125 125) u128 128),Z4099⟩,⟨(R Z826 u112 112),Z2166,Z3591,(R Z826 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z961,(R u48 Z2236 48),Z3686⟩,⟨Z340,(R (R Z1283 u81 81) u90 90),Z2643,(R Z3907 u8 8)⟩,⟨Z556,Z1504,Z2965,Z4023⟩,⟨Z714,(R (R (R Z1877 u38 38) u45 45) u53 53),Z3428,(R Z4164 u56 56)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1048 u53 53),(R u109 Z2309 109),Z3763⟩,⟨(R u1 Z420 1),(R (R Z1366 u31 31) u59 59),(R u117 Z2729 117),Z3934⟩,⟨Z599,(R (R Z1552 u86 86) u90 90),Z3086,Z4049⟩,⟨Z768,(R Z2085 u45 45),Z3491,Z768⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1154 u31 31) u55 55),(R u109 Z2361 109),Z3816⟩,⟨Z471,Z1407,(R u117 Z2781 117),(R Z3957 u56 56)⟩,⟨Z632,(R u34 (R u1 Z1666 1) 34),Z3177,(R Z4075 u56 56)⟩,⟨(R u48 Z796 48),(R u34 Z2135 34),Z3559,(R u48 Z796 48)⟩⟩,⟨⟨Z288,(R u84 Z1225 84),(R u117 Z2525 117),Z3871⟩,⟨Z531,(R u61 Z1457 61),(R (R Z2910 u104 104) u128 128),Z3979⟩,⟨(R u109 Z663 109),(R u39 Z1763 39),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4116⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2193 u47 47) u59 59),Z3615,(R u18 (R u1 Z836 1) 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u84 (R u82 Z998 82) 84),Z2257,Z3706⟩,⟨(R Z352 u103 103),(R u18 Z1297 18),(R (R (R Z2670 u20 20) u36 36) u56 56),(R Z3915 u8 8)⟩,⟨Z560,Z1513,Z2978,Z4032⟩,⟨Z721,(R u98 Z1936 98),Z3441,Z721⟩⟩,⟨⟨Z139,(R u117 Z1069 117),(R u109 Z2317 109),Z3773⟩,⟨(R u1 Z426 1),Z1381,(R u117 Z2736 117),Z3939⟩,⟨Z606,(R (R Z1629 u31 31) u64 64),(R Z3095 u59 59),Z4054⟩,⟨(R Z774 u95 95),(R u109 Z2096 109),Z3498,(R Z774 u95 95)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1177 u95 95),(R u109 Z2365 109),Z3848⟩,⟨(R (R Z510 u66 66) u90 90),Z1426,(R (R Z2805 u86 86) u114 114),Z3961⟩,⟨Z647,(R u98 (R u65 Z1692 65) 98),Z3196,Z4081⟩,⟨Z808,(R u98 Z2151 98),Z3572,Z808⟩⟩,⟨⟨Z314,(R Z1232 u86 86),(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨Z541,(R Z1468 u31 31),(R u61 Z2919 61),Z3985⟩,⟨Z677,Z1781,Z3323,Z4122⟩,⟨Z917,Z2200,Z3619,Z917⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u84 (R u82 Z1008 82) 84),Z2269,Z3722⟩,⟨(R Z402 u104 104),(R u18 Z1306 18),(R u84 Z2680 84),Z3919⟩,⟨Z565,Z1525,Z2994,Z4036⟩,⟨(R Z746 u47 47),(R u98 Z1949 98),Z3460,(R Z746 u47 47)⟩⟩,⟨⟨(R u84 Z175 84),(R u18 Z1087 18),(R (R u109 Z2326 109) u125 125),Z3787⟩,⟨(R u65 Z441 65),(R (R Z1393 u95 95) u123 123),(R u117 Z2745 117),Z3944⟩,⟨Z615,Z1646,(R (R Z3118 u123 123) u128 128),Z4062⟩,⟨Z778,Z2106,Z3527,Z778⟩⟩,⟨⟨(R u65 Z232 65),Z1182,(R u127 (R u109 Z2420 109) 127),Z3860⟩,⟨Z518,Z1430,(R u127 (R u117 Z2843 117) 127),Z3966⟩,⟨Z652,(R u98 Z1730 98),Z3222,(R Z4095 u56 56)⟩,⟨Z815,(R u98 Z2158 98),Z3578,Z815⟩⟩,⟨⟨(R u39 Z318 39),Z1248,(R (R Z2615 u55 55) u59 59),(R Z3897 u8 8)⟩,⟨Z545,Z1490,Z2946,Z4011⟩,⟨Z700,(R Z1795 u103 103),Z3328,Z4149⟩,⟨(R Z941 u20 20),(R Z2221 u123 123),Z3635,(R Z941 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
