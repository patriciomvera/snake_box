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
private def s2576113 : Store4 := (node (node (node (node (node (lf 90119) (lf 1515577) (lf 136904768684216) (lf 90119)) (node (lf 3422740499) (lf 581699) (lf 3408193) (lf 3422740499)) (node (lf 10537361547) (lf 9003002018649834406036) (lf 13087408144) (lf 10537361547)) (node (lf 30239724199943) (lf 13060808269526108487714) (lf 16912449582) (lf 30239724199943))) (node (node (lf 13355786375) (lf 12953526425) (lf 139104060407996) (lf 13355786375)) (node (lf 116558702772373) (lf 1630279) (lf 3539279) (lf 116558702772373)) (node (lf 121508719730837) (lf 66526426882121) (lf 10201382936) (lf 121508719730837)) (node (lf 10994520700901422022666) (lf 1941675) (lf 12483076154) (lf 10994520700901422022666))) (node (node (lf 5033385995) (lf 846779546229620890) (lf 3244315) (lf 5033385995)) (node (lf 100615582834823) (lf 1663115) (lf 3359079) (lf 100615582834823)) (node (lf 35736342749213) (lf 16711884953) (lf 138548935098396) (lf 35736342749213)) (node (lf 62126769446957) (lf 7852679267) (lf 14362894422) (lf 62126769446957))) (node (node (lf 2080497671) (lf 105565801365660) (lf 3359023) (lf 2080497671)) (node (lf 119307817394325) (lf 16309199059) (lf 3539321) (lf 119307817394325)) (node (lf 12953329823) (lf 1810589) (lf 12885426211) (lf 12953329823)) (node (lf 4094074931) (lf 68727597867061) (lf 138552827412566) (lf 4094074931)))) (node (node (node (lf 1204359) (lf 35737953558553) (lf 207816020082746) (lf 1204359)) (node (lf 10134659219) (lf 1630403) (lf 3522881) (lf 10134659219)) (node (lf 102815008776331) (lf 1540279456911376406) (lf 133050571571216) (lf 102815008776331)) (node (lf 12282290311) (lf 893029) (lf 13087719478) (lf 12282290311))) (node (node (lf 11208417415) (lf 4094124083) (lf 3227907) (lf 11208417415)) (node (lf 47830836387863) (lf 1646665) (lf 3342675) (lf 47830836387863)) (node (lf 10551681742394114621454) (lf 119311441764505) (lf 138548666662936) (lf 10551681742394114621454)) (node (lf 4094009387) (lf 1663147) (lf 136351925076026) (lf 4094009387))) (node (node (lf 11476787339) (lf 68723839311931) (lf 3490079) (lf 11476787339)) (node (lf 118208171532435) (lf 15906611405) (lf 3539303) (lf 118208171532435)) (node (lf 18143888220177) (lf 14832787611) (lf 105563719991326) (lf 18143888220177)) (node (lf 32439284441139) (lf 7718199347) (lf 1597552) (lf 32439284441139))) (node (node (lf 79174434898054) (lf 35738222010417) (lf 3522863) (lf 79174434898054)) (node (lf 7969822190145161576584) (lf 133605092909203) (lf 3342715) (lf 7969822190145161576584)) (node (lf 12953329821) (lf 16980353237) (lf 16241279011) (lf 12953329821)) (node (lf 30239992635415) (lf 136355885498580) (lf 16912449637) (lf 30239992635415)))) (node (node (node (lf 1597587) (lf 66524816023577) (lf 68727329366077) (lf 1597587)) (node (lf 12013723795) (lf 11953940565911115726914) (lf 3293509) (lf 12013723795)) (node (lf 12550627467) (lf 972895731106496662) (lf 86871619387416) (lf 12550627467)) (node (lf 1515697) (lf 1612345848116068390) (lf 12214730806) (lf 1515697))) (node (node (lf 84122371432583) (lf 3959775259) (lf 3350935) (lf 84122371432583)) (node (lf 47830836371463) (lf 15638143177) (lf 3490135) (lf 47830836371463)) (node (lf 1288046537603203086) (lf 136903762043081) (lf 102265050841116) (lf 1288046537603203086)) (node (lf 1360113478899384334) (lf 68727060930637) (lf 117660629778496) (lf 1360113478899384334))) (node (node (lf 13624500363) (lf 35738221912093) (lf 3227941) (lf 13624500363)) (node (lf 118209782210711) (lf 925773) (lf 3457393) (lf 118209782210711)) (node (lf 88521357631641) (lf 120960373571738) (lf 10604036126) (lf 88521357631641)) (node (lf 102816619585683) (lf 134706483585203) (lf 16644595832) (lf 102816619585683))) (node (node (lf 6493974569610265067656) (lf 1441187618644951072) (lf 3424567) (lf 6493974569610265067656)) (node (lf 17044376608779) (lf 14564368595) (lf 83572547584016) (lf 17044376608779)) (node (lf 12953329809) (lf 16980353181) (lf 548910) (lf 12953329809)) (node (lf 1396146124410372118) (lf 66527500640313) (lf 16912449638) (lf 1396146124410372118)))) (node (node (node (lf 2617368583) (lf 136902151184567) (lf 139104127525053) (lf 2617368583)) (node (lf 14161436819) (lf 1679561) (lf 3359055) (lf 14161436819)) (node (lf 103914654638235) (lf 118211594469526) (lf 105563317338136) (lf 103914654638235)) (node (lf 1908921) (lf 13282196226605860028488) (lf 105565599039546) (lf 1908921))) (node (node (lf 13490135177) (lf 102816351084699) (lf 3547567) (lf 13490135177)) (node (lf 118207768879251) (lf 1486229663507824650) (lf 3162467) (lf 118207768879251)) (node (lf 87421510402190) (lf 14564368537) (lf 117658213859356) (lf 87421510402190)) (node (lf 62125695688749) (lf 7584194665) (lf 133053792796736) (lf 62125695688749))) (node (node (lf 2080514063) (lf 106115557187741) (lf 3162407) (lf 2080514063)) (node (lf 7896026202252887867526) (lf 1728595) (lf 3252619) (lf 7896026202252887867526)) (node (lf 88521357598865) (lf 1810525) (lf 138549069316126) (lf 88521357598865)) (node (lf 102266796662930) (lf 1099011914909499570) (lf 14362132566) (lf 102266796662930))) (node (node (lf 792721505079361672) (lf 106115490054304) (lf 3211577) (lf 792721505079361672)) (node (lf 102815008792731) (lf 16443449557) (lf 100065222246416) (lf 102815008792731)) (node (lf 811043) (lf 1802400) (lf 835630) (lf 811043)) (node (lf 101167352135846) (lf 1693419987324829752) (lf 136355683172466) (lf 101167352135846))))) (node (node (node (node (lf 155659) (lf 35737953558581) (lf 1024115) (lf 155659)) (node (lf 5570224147) (lf 614467) (lf 3440961) (lf 5570224147)) (node (lf 12550643867) (lf 1761367) (lf 117657408552976) (lf 12550643867)) (node (lf 56628540203047) (lf 16242204866) (lf 102266795671606) (lf 56628540203047))) (node (node (lf 10134610055) (lf 16711688377) (lf 3162371) (lf 10134610055)) (node (lf 1237015) (lf 6912925767) (lf 3162451) (lf 1237015)) (node (lf 8117288054694580748428) (lf 66526426882073) (lf 10201464856) (lf 8117288054694580748428)) (node (lf 12550758539) (lf 15906463915) (lf 12483084346) (lf 12550758539))) (node (node (lf 5033517067) (lf 102816283967642) (lf 3359007) (lf 5033517067)) (node (lf 118207768879239) (lf 630859) (lf 3424615) (lf 118207768879239)) (node (lf 18144022437905) (lf 136903761928345) (lf 10603577374) (lf 18144022437905)) (node (lf 62126769446929) (lf 7852679251) (lf 835651) (lf 62126769446929))) (node (node (lf 3154370575) (lf 138551150198940) (lf 3440943) (lf 3154370575)) (node (lf 6789122479188201341064) (lf 14295916691) (lf 3187075) (lf 6789122479188201341064)) (node (lf 88521223381137) (lf 16980353237) (lf 14362001443) (lf 88521223381137)) (node (lf 7852171315) (lf 112434676543674628493180980) (lf 835685) (lf 7852171315)))) (node (node (node (lf 1597575) (lf 66524816023607) (lf 2072701) (lf 1597575)) (node (lf 12013707411) (lf 1663171) (lf 3547567) (lf 12013707411)) (node (lf 10671579275) (lf 1540278906820018198) (lf 136349106503696) (lf 10671579275)) (node (lf 1450151) (lf 958565) (lf 117659958689846) (lf 1450151))) (node (node (lf 13355901063) (lf 4094124075) (lf 3285391) (lf 13355901063)) (node (lf 47832447000599) (lf 7047159881) (lf 3359063) (lf 47832447000599)) (node (lf 1288047087694594070) (lf 14564384969) (lf 86871887822876) (lf 1288047087694594070)) (node (lf 3020251149) (lf 15235375275) (lf 138550948364346) (lf 3020251149))) (node (node (lf 13624270987) (lf 68723570860061) (lf 3522847) (lf 13624270987)) (node (lf 118209782145171) (lf 15906480269) (lf 3309929) (lf 118209782145171)) (node (lf 35736342732825) (lf 14832722075) (lf 10603749406) (lf 35736342732825)) (node (lf 32439284424723) (lf 63228563054643) (lf 16241279043) (lf 32439284424723))) (node (node (lf 86871016292486) (lf 1441187618913452080) (lf 3277107) (lf 86871016292486)) (node (lf 7969822190145161560200) (lf 16309182611) (lf 3391869) (lf 7969822190145161560200)) (node (lf 106113677861009) (lf 14832803997) (lf 12214255662) (lf 106113677861009)) (node (lf 1396146674501828646) (lf 138554908754132) (lf 917606) (lf 1396146674501828646)))) (node (node (node (lf 106662426919046) (lf 11511308765289750364184) (lf 14020088509751603462204) (lf 106662426919046)) (node (lf 14161207443) (lf 1646787) (lf 3162443) (lf 14161207443)) (node (lf 6862900449933387776138) (lf 118761685926038) (lf 10200924184) (lf 6862900449933387776138)) (node (lf 1450121) (lf 1612345298024710182) (lf 133053121708086) (lf 1450121))) (node (node (lf 110510650499207) (lf 103916399648939) (lf 3449251) (lf 110510650499207)) (node (lf 47832447049751) (lf 14564270217) (lf 3539287) (lf 47832447049751)) (node (lf 87971601793174) (lf 119311441666201) (lf 105563585773596) (lf 87971601793174)) (node (lf 1360112928808026126) (lf 68727060930605) (lf 12885729344) (lf 1360112928808026126))) (node (node (lf 112160656171146) (lf 68723839311917) (lf 3260709) (lf 112160656171146)) (node (lf 118209782145159) (lf 925769) (lf 3482023) (lf 118209782145159)) (node (lf 88521357631633) (lf 14765670554) (lf 10604118046) (lf 88521357631633)) (node (lf 133603213631667) (lf 134156727894226) (lf 16912449603) (lf 133603213631667))) (node (node (lf 720655664502898824) (lf 106115557171377) (lf 3473719) (lf 720655664502898824)) (node (lf 32437673631771) (lf 14832804051) (lf 85771570872336) (lf 32437673631771)) (node (lf 319523) (lf 14832836769) (lf 1597486) (lf 319523)) (node (lf 101717107957927) (lf 1693419988130267224) (lf 16241279088) (lf 101717107957927)))) (node (node (node (lf 2617434119) (lf 12416639129) (lf 139104597410012) (lf 2617434119)) (node (lf 7748434236364146507923) (lf 1745097) (lf 3440975) (lf 7748434236364146507923)) (node (lf 103914386186389) (lf 1777753) (lf 10201096216) (lf 103914386186389)) (node (lf 1400875) (lf 16712016073) (lf 12482797626) (lf 1400875))) (node (node (lf 1812062219) (lf 103366643826858) (lf 3211529) (lf 1812062219)) (node (lf 87421443301511) (lf 1679563) (lf 3260771) (lf 87421443301511)) (node (lf 1318945) (lf 136903762026649) (lf 10469818396) (lf 1318945)) (node (lf 35737416622097) (lf 7584161841) (lf 136352327729216) (lf 35737416622097))) (node (node (lf 3154255887) (lf 139101174472891) (lf 3162411) (lf 3154255887)) (node (lf 1253401) (lf 12470512450370236071954) (lf 3375481) (lf 1253401)) (node (lf 10805829785) (lf 1810645) (lf 376867) (lf 10805829785)) (node (lf 133053122240658) (lf 133605831098546) (lf 14362214486) (lf 133053122240658))) (node (node (lf 1204243) (lf 106115489988768) (lf 3277117) (lf 1204243)) (node (lf 10671595675) (lf 14564368533) (lf 102264245534736) (lf 10671595675)) (node (lf 434221) (lf 1769632) (lf 917550) (lf 434221)) (node (lf 101167352135830) (lf 136905574121688) (lf 138554706460786) (lf 101167352135830))))) (node (node (node (node (lf 9518817198302440800262) (lf 31339772813337) (lf 1024059) (lf 9518817198302440800262)) (node (lf 3422773267) (lf 680003) (lf 3473729) (lf 3422773267)) (node (lf 102815008776339) (lf 1540279456911474758) (lf 9664512016) (lf 102815008776339)) (node (lf 56628540137479) (lf 827491) (lf 105565330604086) (lf 56628540137479))) (node (node (lf 11208351879) (lf 16711622809) (lf 3187075) (lf 11208351879)) (node (lf 17044108140563) (lf 118210990497927) (lf 3277139) (lf 17044108140563)) (node (lf 1302559) (lf 14564384981) (lf 133051108442136) (lf 1302559)) (node (lf 12483649674) (lf 1859787) (lf 12483166266) (lf 12483649674))) (node (node (lf 9597722763) (lf 1548349) (lf 3440927) (lf 9597722763)) (node (lf 118209782161559) (lf 14832738507) (lf 3457383) (lf 118209782161559)) (node (lf 35736342749209) (lf 9150562459341049888920) (lf 100066161770526) (lf 35736342749209)) (node (lf 12953460881) (lf 7852679219) (lf 1597542) (lf 12953460881))) (node (node (lf 87420906365067) (lf 138551351550108) (lf 3457327) (lf 87420906365067)) (node (lf 7969714099905612644488) (lf 16309215443) (lf 3219847) (lf 7969714099905612644488)) (node (lf 10805813401) (lf 16980353229) (lf 835619) (lf 10805813401)) (node (lf 4094107701) (lf 139104933028083) (lf 917605) (lf 4094107701)))) (node (node (node (lf 1204363) (lf 66524279136281) (lf 8389566573) (lf 1204363)) (node (lf 14161191059) (lf 1728707) (lf 3178821) (lf 14161191059)) (node (lf 12550660251) (lf 119311441748119) (lf 138548129792016) (lf 12550660251)) (node (lf 1515687) (lf 1612345848116297798) (lf 12214640694) (lf 1515687))) (node (node (lf 13356032135) (lf 4094124059) (lf 3293443) (lf 13356032135)) (node (lf 30238650327059) (lf 14564270279) (lf 3424599) (lf 30238650327059)) (node (lf 1288047087694594062) (lf 16711885015) (lf 10469359644) (lf 1288047087694594062)) (node (lf 1360113478899417126) (lf 129757540335786) (lf 12885450816) (lf 1360113478899417126))) (node (node (lf 11476885643) (lf 35738221977629) (lf 3178789) (lf 11476885643)) (node (lf 100615985488007) (lf 1062970472097464460) (lf 3285391) (lf 100615985488007)) (node (lf 35736342732817) (lf 14161633435) (lf 13087522846) (lf 35736342732817)) (node (lf 63225610002451) (lf 134706483716307) (lf 16241942642) (lf 63225610002451))) (node (node (lf 1187857) (lf 1441187618913452064) (lf 3309875) (lf 1187857)) (node (lf 1269787) (lf 8929188018558074372242) (lf 3416479) (lf 1269787)) (node (lf 10805780625) (lf 16980353229) (lf 12482723886) (lf 10805780625)) (node (lf 1396146674501828630) (lf 138555110105300) (lf 16241279078) (lf 1396146674501828630)))) (node (node (node (lf 1006706695) (lf 12953526455) (lf 139104664527037) (lf 1006706695)) (node (lf 12013756563) (lf 1679555) (lf 3244363) (lf 12013756563)) (node (lf 1286173) (lf 972895731106496662) (lf 100065759117336) (lf 1286173)) (node (lf 1908913) (lf 1908841) (lf 136351656640566) (lf 1908913))) (node (node (lf 10268844169) (lf 103916399648923) (lf 3482023) (lf 10268844169)) (node (lf 87421443301523) (lf 1044953874296258696) (lf 3318163) (lf 87421443301523)) (node (lf 87971601793166) (lf 136903762043033) (lf 10469531676) (lf 87971601793166)) (node (lf 1450033) (lf 16980484301) (lf 12885737536) (lf 1450033))) (node (node (lf 1171471) (lf 68723839311901) (lf 3309861) (lf 1171471)) (node (lf 6715326495144419672198) (lf 925713) (lf 3539313) (lf 6715326495144419672198)) (node (lf 106113677910173) (lf 14765605018) (lf 133051511095326) (lf 106113677910173)) (node (lf 133602945163411) (lf 134156727894194) (lf 16913031292) (lf 133602945163411))) (node (node (lf 792713258540826760) (lf 106115557171361) (lf 3506487) (lf 792713258540826760)) (node (lf 10404224881745549475850) (lf 16443416787) (lf 86871082516496) (lf 10404224881745549475850)) (node (lf 352291) (lf 1802456) (lf 14362001454) (lf 352291)) (node (lf 101717107957911) (lf 1693419988130267192) (lf 16643981424) (lf 101717107957911)))) (node (node (node (lf 4764917767) (lf 16711622839) (lf 139104597409980) (lf 4764917767)) (node (lf 116558434312338) (lf 1745101) (lf 3457359) (lf 116558434312338)) (node (lf 103914386186381) (lf 66526426882133) (lf 13087473688) (lf 103914386186381)) (node (lf 32438747504683) (lf 1941731) (lf 13087752250) (lf 32438747504683))) (node (node (lf 2885804043) (lf 103366643826842) (lf 3457297) (lf 2885804043)) (node (lf 100615985504407) (lf 13758980235) (lf 3309923) (lf 100615985504407)) (node (lf 18144022470681) (lf 16711885001) (lf 10469900316) (lf 18144022470681)) (node (lf 62126769446959) (lf 1657386792527921200) (lf 138551351017536) (lf 62126769446959))) (node (node (lf 2080497675) (lf 139100906021021) (lf 3244331) (lf 2080497675)) (node (lf 84628054252200188107210772) (lf 14430150867) (lf 3424633) (lf 84628054252200188107210772)) (node (lf 106113677910161) (lf 1810637) (lf 12214255651) (lf 106113677910161)) (node (lf 133053390676114) (lf 2007157) (lf 133055269191766) (lf 133053390676114))) (node (node (lf 1812111379) (lf 106115221553312) (lf 3350935) (lf 1812111379)) (node (lf 10537361555) (lf 16443482325) (lf 105562780467216) (lf 10537361555)) (node (lf 1315106070263595042) (lf 14765719712) (lf 16241279022) (lf 1315106070263595042)) (node (lf 101167352037526) (lf 136905574121656) (lf 138555109113976) (lf 101167352037526))))) (node (node (node (node (lf 1138823) (lf 66524279136309) (lf 942139) (lf 1138823)) (node (lf 5570453523) (lf 811075) (lf 3506497) (lf 5570453523)) (node (lf 10671579283) (lf 1540279456911474710) (lf 9664593936) (lf 10671579283)) (node (lf 10847144912192639614982) (lf 860261) (lf 12214362166) (lf 10847144912192639614982))) (node (node (lf 13355835527) (lf 1531963) (lf 3195139) (lf 13355835527)) (node (lf 30238650343447) (lf 109964519030918) (lf 3293523) (lf 30238650343447)) (node (lf 17044242358287) (lf 136903762043093) (lf 136349643374616) (lf 17044242358287)) (node (lf 3288703019) (lf 1859755) (lf 133053390143546) (lf 3288703019))) (node (node (lf 10403045515) (lf 35738222026781) (lf 3473695) (lf 10403045515)) (node (lf 100615985488019) (lf 15906480331) (lf 3506535) (lf 100615985488019)) (node (lf 35736342749201) (lf 14832787659) (lf 102265185058846) (lf 35736342749201)) (node (lf 1466419) (lf 7718330419) (lf 917571) (lf 1466419))) (node (node (lf 87420906365063) (lf 1581121) (lf 3506479) (lf 87420906365063)) (node (lf 7969822186296669536392) (lf 14430134419) (lf 3277179) (lf 7969822186296669536392)) (node (lf 10805813393) (lf 16980353181) (lf 917539) (lf 10805813393)) (node (lf 1499191) (lf 139104933028053) (lf 16241279077) (lf 1499191)))) (node (node (node (lf 1597579) (lf 66524816023605) (lf 8389566525) (lf 1597579)) (node (lf 10403111059) (lf 1859779) (lf 3260741) (lf 10403111059)) (node (lf 12550627475) (lf 118761685926086) (lf 85772107743256) (lf 12550627475)) (node (lf 1908903) (lf 1612345848116297766) (lf 12214648886) (lf 1908903))) (node (node (lf 1188989885655097350) (lf 3959840811) (lf 3326211) (lf 1188989885655097350)) (node (lf 30238650327047) (lf 15638012103) (lf 3473751) (lf 30238650327047)) (node (lf 1288047087694561294) (lf 14564384921) (lf 100066027552796) (lf 1288047087694561294)) (node (lf 1360113478899417102) (lf 1941613) (lf 13087801408) (lf 1360113478899417102))) (node (node (lf 13624369291) (lf 68723839311925) (lf 3195173) (lf 13624369291)) (node (lf 118208171532423) (lf 183623408467982) (lf 3375473) (lf 118208171532423)) (node (lf 35736342700049) (lf 14765670602) (lf 117658348077086) (lf 35736342700049)) (node (lf 92487031319405306755432466) (lf 134706483716275) (lf 16643981379) (lf 92487031319405306755432466))) (node (node (lf 82208726765350394861289480) (lf 1441187618913386528) (lf 3359031) (lf 82208726765350394861289480)) (node (lf 17044376608787) (lf 5973385299) (lf 3383707) (lf 17044376608787)) (node (lf 12953329817) (lf 14832738461) (lf 12885426222) (lf 12953329817)) (node (lf 1396146674501730326) (lf 2039929) (lf 16643981414) (lf 1396146674501730326)))) (node (node (node (lf 1543626759) (lf 106115288719513) (lf 139104664395965) (lf 1543626759)) (node (lf 14161240211) (lf 1745091) (lf 3342667) (lf 14161240211)) (node (lf 33537051025429) (lf 118761685827734) (lf 102264782405656) (lf 33537051025429)) (node (lf 1515657) (lf 66528037642343) (lf 138550679928886) (lf 1515657))) (node (node (lf 13490069641) (lf 103916399583387) (lf 3514795) (lf 13490069641)) (node (lf 100615582834835) (lf 1663051) (lf 3514795) (lf 100615582834835)) (node (lf 87971601760398) (lf 16711885013) (lf 13087506460) (lf 87971601760398)) (node (lf 26941189365777) (lf 16913375436) (lf 12885819456) (lf 26941189365777))) (node (node (lf 25840603766799) (lf 95509714816837451367415836) (lf 3326245) (lf 25840603766799)) (node (lf 7895918115861830975622) (lf 7583899665) (lf 3309941) (lf 7895918115861830975622)) (node (lf 10805829789) (lf 14094516378) (lf 136350046027806) (lf 10805829789)) (node (lf 133603213598867) (lf 134156727763122) (lf 14362124374) (lf 133603213598867))) (node (node (lf 792721505079378056) (lf 106115490054320) (lf 3522871) (lf 792721505079378056)) (node (lf 87421711769747) (lf 14832836821) (lf 9664053264) (lf 87421711769747)) (node (lf 417827) (lf 14765719712) (lf 827438) (lf 417827)) (node (lf 100617327796375) (lf 1693419988130136120) (lf 16912449648) (lf 100617327796375)))) (node (node (node (lf 10134560903) (lf 136901614297241) (lf 139104597278908) (lf 10134560903)) (node (lf 116558702747794) (lf 116561924391106) (lf 3490127) (lf 116558702747794)) (node (lf 103914654638229) (lf 48934106603545) (lf 117657945423896) (lf 103914654638229)) (node (lf 32438747488267) (lf 1941707) (lf 117660227125306) (lf 32438747488267))) (node (node (lf 2885902347) (lf 103366643761306) (lf 3522841) (lf 2885902347)) (node (lf 118208171548823) (lf 13758980235) (lf 3342691) (lf 118208171548823)) (node (lf 18144022470673) (lf 14564270233) (lf 133051376877596) (lf 18144022470673)) (node (lf 62125695688721) (lf 1990771) (lf 14362001475) (lf 62125695688721))) (node (node (lf 25840603750407) (lf 139101174472861) (lf 3309867) (lf 25840603750407)) (node (lf 84628054252200188107210760) (lf 133605092925651) (lf 3449251) (lf 84628054252200188107210760)) (node (lf 10805829777) (lf 2072797) (lf 12482723875) (lf 10805829777)) (node (lf 3825639475) (lf 68727597867093) (lf 136353804124246) (lf 3825639475))) (node (node (lf 1812127763) (lf 1597507) (lf 3375425) (lf 1812127763)) (node (lf 102814874558603) (lf 14832803989) (lf 9664225296) (lf 102814874558603)) (node (lf 1368103) (lf 1859683) (lf 16643981358) (lf 1368103)) (node (lf 100617260679318) (lf 136905573990584) (lf 100617260679318) (lf 100617260679318))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15ba2ffc2e5061d 0x13f2300c1bf0386 0x180630084f7037a 0x1302301c057035d) (w 0x13bc22144c189de 0x4ac302c47f0887 0x182626f84628c0f 0x1222305c4ef08fd)) (q (w 0x137c22244898872 0x10dc243460d8986 0x1372243c44904e2 0x1846241860f89be) (w 0xccc14f461387ea 0x185627784608667 0x136a30bc39707e5 0x13741fb461989de))) (q (q (w 0x130426d44dd8866 0x124425a84548c37 0x131222ac29102fa 0x6340fd461d886a) (w 0x118230fc1ff031b 0x186423744618c16 0x112e21c844a8c17 0x9c230cc1830359)) (q (w 0x134c2234621837a 0x91c29e462388ca 0x189e06183168c4b 0x7aa314c1d70025) (w 0x188c096462b8416 0xd7c0b783788c5b 0x18c619a84008c5f 0x18ce1378605025d)))) (q (q (q (w 0x18d62de82590b55 0x166231bc33f06f5 0x18d631a825f04ba 0x4a31cc0bf0265) (w 0x134c24e463b8b82 0x127e25b849e893b 0x10cc238463d88ce 0x18fe2ea80128867)) (q (w 0x4a320c5af0025 0x98c13c46438b3a 0xdb41b4829e84c7 0xca6194833286d3) (w 0x1192199c35f06f1 0x12140d8836d886a 0x3c008811288cb 0xa2c146834e8c8b))) (q (q (w 0x11be277846e8c8f 0x11fa324c61107ed 0x19360f7864b88de 0x7bc327c43708e9) (w 0x137c25646518892 0xc2432ac4450ca7 0x196627784aa8caf 0x10cc222465b89b6)) (q (w 0x112432781f08cbb 0x197e2c480128c9f 0x177a21cc43908d1 0x11a62d8858b0416) (w 0x1122275c4ed09d5 0x13942274437886e 0x4a224c17d08f2 0x10ac235444f8212))))) (q (q (q (q (w 0xa42215c453039e 0x10c422b446b891a 0x2d4099443182fa 0xf941ff4457820a) (w 0x113e2e0844e88f3 0x1002276c111047d 0x96c11e4661831e 0x199608681388cc7)) (q (w 0xc62333c2e70625 0x9ba334c289051a 0x41c099466b88ca 0x126627784988cdb) (w 0x111a094c65d0251 0x1824238466f893a 0x18260ca840088e3 0x85c0b7827d0682))) (q (q (w 0xbfc090809e842f 0xbfe32b812e8243 0x482338c5430aea 0x74c2a341218112) (w 0x156420184050aaa 0x92412385408ce7 0x168c123853a8493 0x14b412a85808ceb)) (q (w 0x19e61cb83908cef 0x84a33dc487025d 0x19a400942138892 0x6c4311812e8893) (w 0x1544079853a8cfb 0x7440fd467f8b46 0x10d42684681816e 0x1a0e0dd827089a3)))) (q (q (q (w 0x4ca342c2d906ad 0xa34188415182a2 0x71c11d46878512 0x43409a46898336) (w 0x1a3627184228d17 0x1a3e0be8005089a 0x1a460d7846104dd 0x108e21284230009)) (q (w 0x10960f7860b07f1 0x182e104820b0a4d 0xfda349c10d06a5 0x60c1c94695841a) (w 0x10d621a84728d2f 0x1a66138864b0c55 0x107a34dc3dd0835 0x152234ec3dd048a))) (q (q (w 0xda41a7469f8416 0x43c17383568d43 0x1a9617c83e88d47 0x1a9e136864b03d9) (w 0x834053812903d9 0x1a6e1d7869a8253 0xd4a354c349047d 0x10d426246ab821e)) (q (w 0xa2c1468356886b 0x128e27184a28d5b 0x4ca249c4e30925 0xd7c1ba46af82c2) (w 0x15ec0dd85068d63 0x1aca35ac1bd0d67 0x8342dd46b38c02 0xbc417983748d6f)))))) (q (q (q (q (q (w 0xd5a35dc29f0d73 0x137c26146bd85ca 0x1afe1ae83748987 0xdd2360c35d053d) (w 0x14ca361c32506b6 0xbdc14f424b8496 0x1b1e16a84fc8d8b 0xcac14f46c98b6e)) (q (w 0x1b3618986cb864a 0x6b2367c15706f1 0xcf414f46d188e2 0x1b561f583fa8da7) (w 0xfda36bc35b0d81 0xc341ba46d98646 0xe4421a81ee8db7 0xfec0cc83fe886b))) (q (q (w 0x1b761b681ae8333 0x31c09980950c3d 0x1b8628e80128dbf 0x1232371c43303d9) (w 0x123614880050d1a 0x7260e481cb0d1d 0x9e20e5c41707d9 0x7fa346c27b0322)) (q (w 0xd141bd46e583a6 0x90a373c299053a 0x85413c46e983a6 0x1bb617c841a8dd7) (w 0x4d2377c39b07f5 0xa7a378c06502be 0xb941894037806e 0xd9415d83548de7)))) (q (q (q (w 0x189e19486268deb 0x115a37bc2fd07a5 0xd7c20f46f982b6 0xc6415683128df7) (w 0x1bfe02b84f88dfb 0x10ac0be47018ad6 0x1c0e0f183c50857 0x1c1620382e50be5)) (q (w 0x1c1e0958655060d 0x1c261ab82c506a5 0x1c2e04a82350225 0xf6a386c0a90255) (w 0x5c41bc470f83a6 0x7b432e812e8e23 0x1c5612a826c8e27 0x8f238bc3d107d1))) (q (q (w 0xeac1214719821a 0x1c7608683570e37 0x1c7e19f8339053d 0x143a369c3370da5) (w 0x4da390c4f1027e 0x3ec09a472382b2 0x100c172857c8e4b 0x1ca632e81ec8e4f)) (q (w 0x1954097472b8256 0x195c095472d860e 0x1cbe0d186e88caf 0x1602398c1c504f9) (w 0x65c13e4733880a 0x8442b7473580ee 0xe3430d83f88e6f 0x186e2bc857b072e))))) (q (q (q (q (w 0x12c239cc39d07a5 0x5b41bd44b1896e 0x1cee110827c896f 0xc4a23bc48b08ed) (w 0x1ce239ec30f0056 0x1ce61cf834f05fa 0xdd239fc13b06f1 0xa9c18747418636)) (q (w 0xcb40cc47438e7a 0x1d1e19683748e8b 0x1d2616482c7069d 0x1ce62b98739053e) (w 0xdd23a5c0b30255 0xb7c196829f0592 0x15b4086854285bf 0xd5407684050e1a))) (q (q (w 0x144c25684df088a 0x4ec18d8341060a 0xb242c0837906ea 0xe7c2ba82d9076a) (w 0x1b4c17a81988e9b 0xa8c3a6474f853e 0x1ce416f874f0aea 0x160216fc5790ae6)) (q (w 0xb5427b47278e4e 0x1c9c1a2816d0e9b 0xa7439c837906ea 0x144a1a2c2c9076a) (w 0xd142bd472782da 0x15cc35d42df85be 0xe3216fc73905be 0x8540fc4345872e)))) (q (q (q (w 0x1ce61f2841a8d77 0x1d4615d835d069d 0x1d4e18480a90a25 0x144a248c4910521) (w 0xfb41e947558422 0x15cc3a8829e8eaf 0x1d6e0b0837a8eb3 0x1d76108814b04d9)) (q (w 0x7b23afc11106ad 0xbe41ba47618166 0xd3a3b1c75905fa 0xf4c3ac83a506b6) (w 0xd142bd47598ec6 0xbdc1bd47638af2 0x96411e476586f2 0xda420d476781f2))) (q (q (w 0x1dae15d829e8ed3 0x15cc36086b90eb1 0x12bc3a083048edb 0xa8c3b184c509a6) (w 0xb643b682e50aea 0x13163ac837f0af2 0x14b4054813d0255 0x15b408681030a86)) (q (w 0xd54076876d880a 0x12b426f844506ba 0x15d428982a3060a 0x1d143a7831b0682) (w 0x1604262857f0332 0x15cc1e683a50ed2 0x15e43ac82d905be 0x13161048270879b))))))) (q (q (q (q (q (q (w 0x8e43b487330ad9 0x144a399c57307a2 0xf941a085810eda 0x136c22286170afe) (w 0x12ac25684ef09be 0xf7435f831b060a 0xd54076873307aa 0xa8c15d835d075a)) (q (w 0xb941708575053e 0x1d6416c82df0ae6 0xb7e1e6857b0af2 0xe0a1e6c21907fd) (w 0xa341764383851e 0xa9e14482a685db 0x72a255c2670d65 0xe2c1f141cb85fa))) (q (q (w 0xae614182b887c7 0xe620d0c1750341 0x5dc0e74399870e 0xb6e14282da839f) (w 0xe020c3c173030d 0xdac1ba438182f2 0xe2e1c58702895b 0x12216c42d0009)) (q (w 0x109c002442f885e 0x162148004884f 0x5f2214c44d02f9 0x114c0be444d88a2) (w 0xa46247829082fb 0x1022228c4e70811 0x134c21e440989d2 0x10fe245843e887b)))) (q (q (q (w 0x1162229c4e30971 0x138c22d445989c6 0x109e272842688b7 0x1132002c4d90009) (w 0x133425d444d89b2 0x5f6266817c8917 0x129a148c4cd0521 0x12d4216448f896a)) (q (w 0x124625a8490885b 0xe02217c47d085d 0x1c5a1c0c385050e 0xa3c009438585ea) (w 0x129e13f801288fb 0x4a25ac54d0025 0x173400944b98b8a 0x13362e480128977))) (q (q (w 0x4a269c5370025 0x5dc1c544d98ba2 0xc8418e84908717 0x9a613483f489bf) (w 0x362271c21104e1 0x24c30f44e58046 0x13a6216846c89cf 0xf6a277c2f30ded)) (q (w 0x4b22e8c3d505ea 0x9ba359c2cf0cde 0x11f235fc6010cee 0x1d3237bc0cd018e) (w 0x5c43a6470382be 0x48c044809c8e2f 0x10bc25f40898266 0xdbc0b38378813b))))) (q (q (q (q (w 0x184630883f88247 0x31c0fd473384e2 0x96c210474583aa 0x14b407d85428e9b) (w 0x7e23a7c14b028a 0xb641a9476d8316 0x1c1a3b7c30701da 0xd6c14f47718152)) (q (w 0x1c5c2b747738ae6 0x1dde302826c8eeb 0x107a3bcc77306e9 0x1244265477b85ea) (w 0x2a40a1872c8923 0x1a741fb44cb8646 0x196424484db04da 0x19c09b477d8966))) (q (q (w 0x11141e184dc8eff 0x15b23c0c70d0ee2 0x1e042a1810d080e 0x1dd407682110e9e) (w 0xc6c1bc857b06a6 0xbc419c85750a26 0x15cc14f8779064a 0xb7c2be857f0ee6)) (q (w 0x1dce05181368e9f 0xec61d983b108a9 0xd3a22ac3e70835 0x1de23bac2d9056e) (w 0x15cc14f874f066e 0x139e04c84e68e9f 0x15bc30084e30a25 0x59c09d816902ca)))) (q (q (q (w 0x1de61f4841a89c7 0x1bb63bc82f70dd9 0xc14184808305b5 0x1d6415482908107) (w 0xc1404182d9094a 0x20e2be85710aee 0x4ca148c1010d79 0xb041aa44a5821a)) (q (w 0x185a3c1c1110eb3 0x96c11f47858786 0x1e260ed82428f0f 0xbb23c5c2350841) (w 0x1d443c6c355012e 0x1e3e14e835d0576 0x1d4a3c8c09503f5 0xc123a9c31b067e))) (q (q (w 0xb6418247938546 0x1afe35f856e8f2b 0x1d7629686770eb9 0x14b42b7814d0d7d) (w 0x1d7439346bf89ee 0x138e271856f0d7e 0x144c27084890eb9 0x1d5418d833f07f2)) (q (w 0x15e41cb837b067e 0xb7c2bf837906c2 0x1e5235fc56f0af6 0xdfc26d87570cb2) (w 0x15e41cb861b07f2 0x15f230dc57f0af6 0x1afe2c084030d7e 0x9e4074812101d5)))))) (q (q (q (q (q (w 0x3ae0e9876c81d3 0x804106827d0ad6 0xcfc289857f0c36 0x15e4151837b0636) (w 0x10142b685750d7e 0x100c2be82df0536 0xf7c30b41218b02 0x12f416884df0106)) (q (w 0x15e415187630702 0x120c32c84c10c1e 0x15c42bb84e308fe 0x160420185750afe) (w 0x48438b81210af6 0xcac1bd40838af6 0x1604201857c8243 0x12f409082de897b))) (q (q (w 0xa843b144df8106 0xb943ab830f06fe 0x130430dc29b0afe 0x137c2bd84e308fe) (w 0x15fc25e82df0656 0x130c30d44e38106 0xc4c051812f088a 0x150c27b805905ca)) (q (w 0x137c09d816102e2 0x138c25e82df0656 0x12f619980838106 0x20c26fc3b50ef1) (w 0x1e02271c74f053a 0x150a30dc0a90ede 0x8443be861b0e06 0x144c041813b0ade)))) (q (q (q (w 0xdd418d84e3067e 0x186e2be857f097a 0x186c12d83e90df5 0x20c2bd84070ada) (w 0x15d4271829b0afa 0x186e19583748adb 0x20c1af84e30ada 0x15b60e981f889c7)) (q (w 0x1cda34ec69d04d9 0x136c27b83f902e2 0x1d4c338865900b2 0x2a409d83970546) (w 0x15ec18d87030a86 0xcac2ba857f097a 0xb7c1ba833f0a26 0x20c1af857909c6))) (q (q (w 0x12f616483b68107 0x9da271c2a5062d 0x106411f457f8432 0xcc4193829e8ce3) (w 0x1afe02681a4864f 0xcee1a1833b053d 0xa7a1a1c78d069d 0xeb2381c421076a)) (q (w 0x1bd41da8421046e 0x2540ed42378576 0x8da38bc23b047e 0x1ac42c047278706) (w 0x1e3a39bc57d0806 0x15cc39b86d3065a 0x7440ff45738106 0x1d3e10e84008e6f))))) (q (q (q (q (w 0x4aa3a9c2eb07b5 0x74c11e4755814e 0x1d8e15185788ebb 0x12323b7c3e50331) (w 0xec0778019063e 0x1c3409783090722 0x2a422186590982 0x15cc1cd82de891b)) (q (w 0x3bc04e47818106 0x4ac00c83810076 0x28c1c8838d025e 0xb942ff83130542) (w 0x1d8c246409d877e 0x104c1dc809d0aea 0x120422184c109d6 0x15bc33b871508fe))) (q (q (w 0x5c429685430a26 0x4ec1b0815f02da 0xb541bd837509ee 0xf74100857905a2) (w 0x15dc3c083fb0802 0xcf4154855b0ae2 0x1604041857305be 0xd641ba409d8af6)) (q (w 0x15cc16f833d013a 0x114c214409d8106 0x1ac21dcc38106b3 0x20c2b982df067a) (w 0xf9c0cc4083813a 0xda422a829e813b 0xfee26f829e85bf 0x8ea0e0c1c10861)))) (q (q (q (w 0x2cc097441384b6 0x115610c827888a7 0x120612d822104f1 0x90a246c1110e5d) (w 0x31c09944df83ae 0xcb41ae834289d7 0xda41fd44f78da6 0xde419e836887f7)) (q (w 0xbe41f5451386f6 0x13e22a1c3fd0a5b 0x8442ca455b85aa 0x15ce0d182428adf) (w 0x6ba2bbc4050b05 0xdac14f457988c2 0x4341ab436b86de 0xbe417883d28af7))) (q (q (w 0x19de17b86c08b03 0x4d217fc0a905fd 0x1cea360c0f902ae 0x75c11e473b838a) (w 0x6f41cb87328ec7 0x197c31487528e67 0x57413e47538b12 0x73c20283e28f03)) (q (w 0x78e0f1846d09ae 0x6621f1c36906a5 0x8c00944d787d6 0xbdc1a9478d8122) (w 0x7dc1214795853e 0x1936326827083ef 0xf6a3cbc0910025 0x324336479983b2)))))))) (q (q (q (q (q (q (q (w 0xa9e15682a68cdb 0xb9c3cdc3190626 0x1e7e17283da8f3b 0x1e62347c1a90d1d) (w 0x1c243ca47a185ca 0x1936104864c8f2b 0x1e8e123814d04dd 0x1b823d2c0c90265)) (q (w 0x4d23d3c51f0192 0x6fc27d47a98216 0x13160de84c48f57 0xc5a3d6c4610359) (w 0x7aa158c2b1055e 0xfaa3d7c47f08de 0x9c1534417882e 0xeb2153c3190626))) (q (q (w 0x1ec615d83550592 0x1ece08380930271 0x1ed606680c70c75 0x1d7c17682f306a9) (w 0x1c00680d88f6f 0x7e406687968f73 0xbcc17647bb83fa 0xd8c3bd83e28f7b)) (q (w 0xeb21b1c6ad0536 0x106c20e83470466 0x1aa620c86a88ef7 0x1aa420f823506a9) (w 0x7643bd839f0742 0xf941ea83d30132 0x1dee16a84fa8d53 0x1efe02d806309e9)))) (q (q (q (w 0xd523e0c2a305fd 0x14f23e1c2bb06ba 0x1f162d2855301e6 0xb3a3e3c0a70cf5) (w 0x15223e4c5eb0546 0x43412147cb80c6 0x1f3e16a84f48f9b 0x17461ea85d107d9)) (q (w 0x2d605a81050271 0x1f462da82a30b61 0x4da3e9c1590efd 0x1dec2d247d582b6) (w 0x3de07b87a48faf 0x1e6a3ecc6cb06f5 0x4143d247db85d2 0x1f7606884488f4b))) (q (q (w 0x34403280670891 0x1f8601381388fbf 0x1f8e3cb80690271 0x8fa3f0c0cf0fc1) (w 0x1f9608481350092 0x1f9409a878d0479 0x1f9e111827c8f1b 0x3521ecc34907b1)) (q (w 0x8fa3f4c3130e7a 0x1ebc13547eb84ca 0x1fbe0c783fc8fdb 0x1fbc1f582f90cc1) (w 0xb0408083548cc3 0x1fc609d837a8203 0xef23f9c54d0dad 0x5c41bd47f5872e))))) (q (q (q (q (w 0x1fe612d82768fef 0x1fe23fdc04f0225 0x101c2aa47fd8446 0x200608183528fff) (w 0x151c401c4050ab1 0x201e10c81f8900b 0x20262d483230a2d 0x202e2ca83230a29)) (q (w 0x2036370832309b1 0x9f2407c2190801 0x2640ee4811842a 0x112431d481387a2) (w 0xc3c157829e902b 0xdd4361834906ba 0xd7415e8350855f 0x7e404881dc857b))) (q (q (w 0x1c7c1bd435183fa 0x1d5609e87548d87 0xde240bc3b50841 0xdbc361481986c2) (w 0x207619586769037 0x105a40fc15f06f1 0x3443da441785fa 0x1cee0b5873a8f6b)) (q (w 0x1f4a0f1c3c503c5 0x2c31347d38176 0xec61c483b08c4f 0x1e5227bc33709ed) (w 0xd9411b47958d5a 0x1c9e1b28726846f 0x44e00380090225 0xe421e6c6d30799)))) (q (q (q (w 0xa8c2f848218546 0x209601181fc9047 0x1412413c1710f9d 0xb54285482985aa) (w 0x17c41cb85fc9057 0x31c3c884ea905b 0x20be05e81328f23 0x20c62f683970bf1)) (q (w 0x352419c2f50625 0x23c11e4835811e 0x20e60e985d0906f 0xec241dc36f0d95) (w 0xb5428442d785ae 0xfaa41ec5f30763 0xb5428642f585ea 0x11ee0be847a907f))) (q (q (w 0x162a420c6d306e9 0xbf426b48439016 0x2116172873c89af 0x211e07880ef085d) (w 0x1d7a424c10306a9 0xe0c1d6484b8582 0x213e0e9823a909b 0x7ea015c02b03f9)) (q (w 0xa60e9856d0052 0xe161c28349083d 0xc6433482ad0d89 0x9441246c58626) (w 0xcb41a080d6904b 0xfae0e983ea90a3 0xe3a429c0cb03f5 0x150c4074855872e)))))) (q (q (q (q (q (w 0xddc0c980e88a87 0x1092074c16f04fa 0x64e10683230156 0x14602680510d79) (w 0x109618180cf0f4d 0xff23d3c46504d5 0x12441cc485787ca 0x107612d841c8733)) (q (w 0x124605980a70a3d 0x167a21ac1830869 0x216628b85470152 0x124428a80a90b15) (w 0x21760c1867c90b7 0x217e2ca81830bdd 0xb9438486c506a5 0x218e03182ce90c3))) (q (q (w 0x2cc0f748658546 0x21a6079875490cf 0x9aa435c15d04f5 0xf041c7486d8f5a) (w 0x4ca437c3f50783 0x6f413748718046 0x8240a2826c90e7 0x21de031867c90eb)) (q (w 0x180635a86010b6d 0x21e629081450aa1 0xa3c14682970ead 0xeb411b86be90f7) (w 0x21f60ad86368d7f 0x4d243fc0570259 0x15c2a7488182c2 0xee61f083b89107)))) (q (q (q (w 0x6823c6c78d0265 0x22160d681b1007a 0x10461fa84110779 0xf5a276c1a309d9) (w 0xd041ff488785d6 0x222e09186c29113 0x51c0a085030a72 0x51428f85c10276)) (q (w 0xd840b48378911b 0x22460798539111f 0x140a449c0af0845 0x225e2ed889585aa) (w 0x1da244cc3970bb1 0x110c0964769876a 0xfd434d83bc9137 0x8a4371469b872e))) (q (q (w 0xde2371c12b088a 0x227e1b8889d82ca 0x22862cf84070bb9 0xfe2451c16506f9) (w 0x10142f047418e82 0x7a409848a58b3e 0x2b444941e98366 0x224e1b681b2815b)) (q (w 0x6740cf81810391 0xde41ae871e8303 0xdbc369837a914f 0x6f42ed48a986f2) (w 0x1b46368862a9157 0x741c883970bb5 0xe464358502803b 0x7ba435c0630ae9))))) (q (q (q (q (w 0x11bc26081c9003a 0x21b423f819f033a 0x175c2df88ab04d6 0x153a00ec1830ac6) (w 0x742ec419d90b6 0x67e0c185d8803b 0x1fb20e4c5750b16 0x1b4200ec8ab003a)) (q (w 0x72400e82290456 0x22ac2c585df08d2 0x762ba859f0b62 0x74354839d0e71) (w 0x22941af84070bba 0x188c0d7401d8b3e 0x15c0df88690453 0x5a4281851f0a72))) (q (q (w 0xfe2354c17102de 0x21ac0f446d19132 0x1b4427084390896 0x8bc35483770636) (w 0x176c1af85750b16 0x229400e88910bbe 0x15c09441e98b3e 0x5c40b785030a3e)) (q (w 0x162c0f483790276 0x22442ef835f0aea 0x4a62cf88a5003a 0x153c0f4c16106f1) (w 0x162c2ef820d0252 0x74317851f06be 0xed43694129914a 0x4a4111873908f2)))) (q (q (q (w 0x101c2ee835f003a 0x762cf85c1114a 0x147a094c19510ad 0x91c1088539113e) (w 0x18be455826f04e2 0xed410e86d308f1 0xe5c13487f48d53 0x1b461b886ce84d3)) (q (w 0x1fb637d86a506e9 0x8441bc816d0a3d 0x134416a869b0a06 0x176424184850c1e) (w 0x176c2ba85df0c5e 0x16c4452835f0b3e 0x1a6e0b683788c5f 0x16c431788ab0ae9))) (q (q (w 0x21a61cf83428c5f 0x1aa439c486b87ce 0x167c2e084070bba 0x2294317835f003a) (w 0x1aa60af83328c5f 0x1772436c73f0c5d 0x21f428f48918806 0x14e40a0814b0a9e)) (q (w 0x2294436837106d2 0x18be31785b10b82 0x18bc398801d042a 0x6ec02d81ae90db) (w 0x2266105826c90fb 0x219a274c4e9039d 0x99411e465d8cba 0x1422080f4913f))))))) (q (q (q (q (q (q (w 0x1106031845281eb 0x22ae09786230365 0x19f2456c4030bf1 0x181409648af80ae) (w 0xa04142830a9163 0x5dc04284e8850b 0x2cc394874a810b 0x95e23d825689d3)) (q (w 0x1a5a23dc0570c65 0x18407a48b38546 0x6ec23d48b580ba 0x22de201855888f7) (w 0x17f21f5c2fd07d5 0x2ac35348ad915a 0x18c2a248b98412 0x182c2b785149177))) (q (q (w 0x182c35b85188adf 0x216c05585108c17 0x100c29446b78606 0x22fe2018524917b) (w 0x2a4460c063025d 0x22fe45f85289187 0x23160dd805b0d21 0x231e285820b09f1)) (q (w 0x13f2464c39b053d 0xb0400948cb80b6 0x9542fb48cd8516 0x6a412b48cf8a7a) (w 0x11c4315425783ca 0x63437244718366 0x111c11586dc8c57 0xe2e043838a8dbb)))) (q (q (q (w 0x226a468c18f06a1 0x9bc348847f0462 0x1b74116812c8463 0x18c11846dd80c6) (w 0x8040fe42318dba 0x188446746dd82fe 0x22442f0489b84da 0x233e20285a49123)) (q (w 0xf9c46448d38bee 0x190a464c40107fe 0xffa46ac4bb080e 0x63c42b43e787ce) (w 0x3c00888d490af 0x101427d48d58016 0x2366202863e91af 0x2c00780110c86))) (q (q (w 0x237620185a691b7 0x38a130c261083d 0x2dc25a4035806a 0x20860c1882081c7) (w 0x166246fc2a30725 0x10142cc48e1880e 0x2396079812c91c7 0x239e2d484050bf9)) (q (w 0x1692474c0630a8d 0x10142fb47ab8f56 0x111c0c1889291d7 0x101c20285fa9127) (w 0x23b446e85aa91db 0x101441f85f691bb 0x6c4311813091db 0x13ca311c06301e6))))) (q (q (q (q (w 0x17aa477c4fb01e6 0x101c29248f18546 0x15b42a148f38a2e 0x23d610a818b032a) (w 0x16f2471c8e30b79 0xe9c38748f7880a 0x137e273808f09be 0x74c01481fb01ae)) (q (w 0x23ee01186e491f3 0xd5a47ec0630f81 0x62406b84e7011e 0x23fe10a86bb03f6) (w 0xf6c0c482eb01ad 0x1aee10a86bb03f6 0x7f418c802d0f35 0xfb417e834e9203))) (q (q (w 0xbf62e883d7074a 0x23fa2e8c3a5069d 0x150a35dc6bb074a 0x100c2f948ff8432) (w 0x100c2f049038bee 0x241e1728900920b 0x772382c7050b49 0x7760fd890109ce)) (q (w 0xfa2407c8d1101d 0x17e2352c6a51066 0xa40094833880e 0x1c3c14684e7042a) (w 0x74c11e804d074e 0x14a21d3c25b109e 0x16a2273c517080a 0x1ffc2a348339066)))) (q (q (q (w 0x18b631681ae8fff 0x1ea2468c0d1120d 0x3343bf47a980ca 0x1f7c06881369203) (w 0x241e02d85088fbf 0x1ada212c0bf0849 0x24441b46b783ce 0x3a611080e8906f)) (q (w 0x222a0bbc1770301 0x51c23d416382c6 0x11ee1da86be8303 0x4a35fc04b0f6d) (w 0x4a063c0cd018e 0x4cc27580230d7e 0x13ae08686ad026a 0x77235fc1c51021))) (q (q (w 0x209422441dd842a 0x4cc09b80470f22 0xf7c16b404781a2 0xb5e1f983bd07c2) (w 0x14a441187bf05fd 0xb5a1f0c4030ab2 0x111c30784d11062 0x6fc054812f088a)) (q (w 0x15a429285f300ae 0x15542e585fb0a12 0xb5e456889107c2 0xb5c4488323117d) (w 0x5c40b782d7915a 0x23e21f0c1610276 0xa8c2a84825842a 0x19ce33986ba9063)))))) (q (q (q (q (q (w 0x168a35dc32309e1 0x1014412888b8546 0x111432983091046 0x2162448c7bf025e) (w 0x2a42948405104a 0x17f41918528915b 0x22444128809080a 0x5c40b78673115a)) (q (w 0x19ce09d816107c2 0x178420288250b3d 0x5bc1f081610ce6 0x167e413855287c3) (w 0xd7c3f6467382c2 0x20961f087ed84b6 0x2246284840709f5 0x16942d18785060d))) (q (q (w 0x1e1620388090b52 0x194c3c282d50be5 0x2a409784450c1e 0x228444888f300ae) (w 0x4ec0b8816f104a 0x23bc3b847858ce6 0x7543fd44cb8996 0x20961ed8353069e)) (q (w 0x1dc4265805711dd 0xe9441244cb8646 0x1dc616c835f069e 0x132c18582a30bdd) (w 0x230422286530ee2 0xb5429144cb8152 0x225c265877189e2 0x5a40b8816f074e)))) (q (q (q (w 0x58409d86730f0a 0xfac1ba43e187c2 0x2c3c786d3079a 0x201c0fe81d101ae) (w 0x85c10c8543031e 0xfae46e816107c2 0x132e37d886b0e99 0xf841f5825b06be)) (q (w 0x1e3c32382de8a87 0xdcc0c5857f082a 0xd4440787ef067a 0xfac1f082190a86) (w 0x150e10c88f887d7 0x1f242bfc8ed0ef5 0xf341e88357056e 0x35c00581130f86))) (q (q (w 0x5fc40381fd03aa 0x150c0b482190cfa 0x22b40978447093a 0xf843df813b042e) (w 0x17da089c16102e2 0x1eac202850d037e 0x75408988a483ab 0xfac2a181710b3e)) (q (w 0x44e1f0821702c2 0x1b4c0eac28d07a5 0xdcc20d83b5073a 0xfac089847907ca) (w 0x13ac089c3e10432 0x50c279437391ba 0xf463908510873b 0xf4e2ac813d0a81))))) (q (q (q (q (w 0xf8616b83d10806 0x14f21f5c1130dd5 0xf8223cc553027a 0x1afc1b983eb04b2) (w 0x50c16b43e18226 0x1afc2aa85250a12 0xb5e1b9811307c2 0x19dc1b9c4030ba9)) (q (w 0xf86074833f06f2 0x1734275c8a701d1 0x237408982d707c2 0x1a6c1ae86c285af) (w 0xf4409e839c87c3 0x9f40ca88fe873b 0xb5e08982d70432 0xb5c2a1c1130665))) (q (q (w 0xd7c376837685af 0x19ce16a84f08b3f 0x15fa142c2850b7d 0x9cc07581130d7e) (w 0x1f5c47582d707d6 0x9cc07581130d7e 0x44c40882d707d6 0x74400940eb8a86)) (q (w 0xb5e07580828227 0x148a1f5c05905fd 0x100c41f447988f2 0x100c2fb43b18762) (w 0x1bae20185fc8a87 0x1c860b883b11205 0x1c8448186bf0761 0x17ac0df85048763)))) (q (q (q (w 0x214c24680128e43 0x74c43d82150052 0x23741d8c2d70762 0x16940b8877a8e9b) (w 0x1e161d88263080a 0x17dc1318171107d 0x1b32131c3b10f0a 0xb9417e875103ea)) (q (w 0x1b2c3a142fd90f6 0x98a366c2e50ea2 0x98e3a682d705fa 0x9f420281c50ef5) (w 0xb5a3c2c169119e 0x1d34131878505fa 0x71441f42d78762 0x17dc10a816904fa))) (q (q (w 0xd3a131c26305ae 0x4f429f42d785ca 0x1fb413142fd8a4a 0xd3a1d3c263074e) (w 0x32c1af88cd0db6 0x20c07581dd01a6 0x20920eec263074e 0xf3c1d8c2e506be)) (q (w 0x1db446881690df6 0x20c075826304ee 0xf3e10a81dd074e 0xb941af85d10761) (w 0xf3c12f81610763 0x7741d3808301d6 0x97c1d843cf84c6 0xf3c0ee804704f2))))))))) (q (q (q (q (q (q (q (q (w 0xe9c04180eb04c6 0x14ac0a484f4808f 0x11a075c39d07a2 0x101c2d14047842a) (w 0x85620385a483bb 0x214a131c4070b51 0x32c333439d83a2 0x1b841088732874f)) (q (w 0xec625c8641099a 0x1cda1e7c1d30c55 0x1a420c6c1d1031a 0x8f41e8c19b048a) (w 0xb043db45d18486 0x3fc295462b801a 0x2f407140ff8212 0xd541d1841a81c7))) (q (q (w 0x1cde3d6826e8db7 0x1d36088810f0999 0x112608387b50891 0x222a3b6c36706a5) (w 0x11223c2c823080a 0xf6a224c3030216 0x20123d6c095012e 0x4ec19947ed80c6)) (q (w 0x1da614c87688fdf 0x133c26d841104d5 0x9ae26484c10912 0x104600681110f6d) (w 0xa261468289061d 0xb1e14e82c70685 0x11923cec0cb0f39 0x1aaa232c621037a)))) (q (q (q (w 0x6f41de47b785ce 0x67635b819c901f 0x164226bc4d70331 0x4343c646b78ab6) (w 0x20960a684f09023 0x1d423bfc0cf0efd 0xfec429c6cb05ca 0x53c279486b864a)) (q (w 0x2094287488b8296 0x141c0a78522904b 0x141416a85ea9123 0x1d660858758914b) (w 0x1332039c05300e5 0x1bc2453c1050212 0x27c07248ad8212 0x3964458824813f))) (q (q (w 0x1612412c60b0b09 0x15243e585b510ba 0x9c0118316919b 0x51c0a084f2804f) (w 0x23463e78552919f 0x14cc28c813d0a91 0x23b60a2850e91d7 0x1e5a477c1c500f1)) (q (w 0x5142d748f9819e 0x21d4053860691ff 0x24260b488a89207 0x182611186090fcd) (w 0x23b2485c16706f5 0xa9431348ed8282 0x138e06984e2921b 0x16da487c32b06d1))))) (q (q (q (q (w 0x15bc13846258c4a 0x244e0e287e69223 0x53437088ad09e1 0x1bc444549158296) (w 0x245428784d301fe 0x52c29540ff824a 0x19c072488b8a22 0x1e9407f80cf026e)) (q (w 0x23ac476888a81ff 0x23ae197837a9117 0x23b62a081410b79 0x2456282818309f1) (w 0x23023d3c56f0f4d 0xbdc3a14917814e 0x1efc0d742f385e6 0x17ac0c1859085ef))) (q (q (w 0x230248dc1bd1233 0x57c1bd46518ca2 0x247e0538650923b 0x2486295814d09e9) (w 0x247a391c0bf0e45 0x83432849238306 0x6440944925814e 0x1d74026884e8253)) (q (w 0x181630288728323 0x24823bbc2110eed 0xa3c0ea48cf919e 0x216c0ce854483ab) (w 0xae016802a833b 0x1ab232ac6550615 0x60c43b49218c8a 0x162c42e85d8924f)))) (q (q (q (w 0x220c28149298a9e 0x3cc45887a28a07 0x8a6114812e8f47 0x6c347488380ae) (w 0x6c40d7807f007e 0x112c21c812f025a 0xfc21741e583ca 0x6c40d7807f0036)) (q (w 0x110c30a88c1025a 0x54c099403f80c6 0x794137415381f2 0x4aa0f2c48904e2) (w 0x1f605280dd00fa 0x12ea052c6dd0361 0xd2347c06700ca 0xd8439f40358442))) (q (q (w 0x24ae40088dc8dbb 0xd74159805311dd 0x14242e686770f52 0x1554292853f0292) (w 0xde41bd86dd05fa 0x1b5c1bc42b38276 0x4ec31b85cd05fb 0x15ca159c2b30cef)) (q (w 0x206c1bc45738212 0x52c1b0853e9037 0xacc2dc86770a4a 0x16e2159c13b06f2) (w 0x91412f870d0eee 0x1bec29285f90bba 0xbe419c8337064a 0x1db407680fb0aaa)))))) (q (q (q (q (q (w 0x19de178892b0566 0x17b237dc5cd0d95 0xc6c02c82ff0546 0x1a7436c47778a12) (w 0x1114221860f08fe 0x1ddc292469d8422 0x17741bc816702ca 0x1dde36785550566)) (q (w 0x1b2a477c2bb064d 0x1dde2e687770576 0x9ba495c84911b9 0x110c23f827104ae) (w 0x6f4031812d0c5a 0x205c08e82cc84af 0xd0c1aa86fb076a 0x47633b87771256))) (q (q (w 0xd5416e847b053d 0xb362e68369069e 0x180a23dc25510e5 0x4341aa4603837e) (w 0x1bee10e81fa8cef 0x4c23bbc0670d8d 0x8403a48178caa 0x18f631e81b28043)) (q (w 0x230a412c56f1049 0x55c1bb492b828a 0xa242e0492d86e2 0xc2c3ba82ce925f) (w 0x11142238653093a 0x19323bac4530166 0x240a498c0a7028a 0x2a41834903828a)))) (q (q (q (w 0x51438649338646 0x21b609d886c8e1b 0x1be43e988ad0c75 0x14c03c48ad8a9e) (w 0x1b9c0cb86f1126b 0x14e43f3813d0a9e 0x88428f827b04b2 0x4ec43681c504fa)) (q (w 0x18ec0338070926f 0x24dc084810500a6 0x147c09e854f0dce 0x96411081970a72) (w 0x7143f3827b04fa 0x147a038c13b10da 0x18bc0a58141115a 0x1e9a13dc0710b62))) (q (q (w 0x162c2ba8245033e 0x1b4c0de863b106e 0x15d402a80670f6a 0x1bc40a98123123a) (w 0x176c2e081630d82 0x14e403885b10c5e 0x22342a7415384f6 0x40c03885b102a6)) (q (w 0x9ec29c80710c5e 0x121c0964071912e 0x9ee2e0816282a7 0x6f431080630af1) (w 0x1a9c0e385d0890f 0x4d4051824500aa 0x24c22bcc1330f1a 0x113c09a478d837a))))) (q (q (q (q (w 0x2d605a81590fa6 0x22140f5817b039d 0x188423f861508de 0x5c4398417b837a) (w 0x113e0868880839f 0x1542ba81cf0a06 0x56c326851e8e63 0x1c409c81350146)) (q (w 0x117c236817a8f4f 0x4343d3417b885a 0x16c40de80550a06 0x147c051864c885b) (w 0x1c40af80b5026e 0x177c2348732816b 0x5b41bd831b0682 0x2d42a7878d0a3e))) (q (q (w 0x1cc42d881bd085a 0x60c038801d00aa 0x2b205ac5750b16 0x153c494812d01e2) (w 0x162c03885bf0ac6 0x1f4c3f2863a815b 0x10a4056815908ae 0x10dc13d853904a2)) (q (w 0x80c23382450a3e 0x11940d8866b0412 0x175c00e85b1037a 0x162c0c180710ac6) (w 0x2d40e780ad8aea 0x225205ac5d9112a 0x76a0e7c33302be 0x18c056427b8132)))) (q (q (q (w 0x153c44a857504ce 0xcfc25b40ad839e 0x99e34d8369039f 0x1942056c0ad0bb1) (w 0x60c110842d833a 0x15d42c580710bb2 0x2b42d880b50402 0x5843464457824a)) (q (w 0xe4222fc01d04b6 0x153a1c8c1b5037e 0x2b42d8845708be 0x115e11080b4815b) (w 0x7bc0e387190339 0x6b4231843303d6 0x2d410085750b16 0x117e0e48457003a))) (q (q (w 0xe5c3fa840d07e9 0x11bc2ef84d109b6 0x17640f5822308e6 0x8042c5823b038e) (w 0x7405685e1016a 0x103622f819b0392 0x10341c8842d0a9d 0x162c03884570392)) (q (w 0xe4605a82010aea 0x136c1c783b907e9 0xee6239846f0c3a 0x7bc05184a50339) (w 0x100c2ec83970772 0x8042c585630bae 0x177c11080ad0bc2 0x9cc00e82750fce))))))) (q (q (q (q (q (q (w 0x6721dcc0b50722 0x7bc02a80a3026e 0x135421c84770362 0x6e41d985d90fea) (w 0x8042ba858b0772 0x177c11080ad0bc2 0xe4413982750fce 0x15d42c5819f016a)) (q (w 0x20400b817a833f 0x6b40f581ef007a 0x185423781c908ca 0x6f4310847f0806) (w 0x2b42f0819f0b62 0x158c2ba80b50402 0x89c2c580710b7e 0xebc20e401d803a))) (q (q (w 0xf741d78268815b 0x5ee0b2881a816b 0xdda00ec01d0bb5 0x101c2c1419f8dae) (w 0x7260ab8818835b 0xd4a0f5c32b10d5 0x1b52134c34f0ff6 0x205a139c2b110c2)) (q (w 0xc8c17f42758152 0xe46303826c85ff 0xece06580d30999 0xee62d4820b0b31) (w 0x9f21fac1db0ae5 0xb6a206c21911ea 0x1076184830b05de 0x1a42216c35f11b9)))) (q (q (q (w 0x9ba22bc62d045a 0x114029445f9162 0x8c203bc07700f2 0x8ac3024079837a) (w 0x11a60de8457025a 0x2122236c0a3062d 0x4741ba447386ce 0x1a74386411d86ce)) (q (w 0x191c38144b7828a 0xbe425644db86ce 0x136e1b384db083e 0x12b63b682f10959) (w 0x228441984b711e5 0xc0436586d30e3e 0xa741b38647069a 0x12b407d87ff01da))) (q (q (w 0xd3c17883768603 0x12b408d81190602 0x102c31a8367082a 0xb7c08c859e8237) (w 0xa741b386470236 0x47420384db095a 0xaec0d2884c8237 0x46c14f81a5876a)) (q (w 0x169208dc3670c8e 0x157c2d0840b04ae 0xd9c08c837884af 0xc061b383788233) (w 0xc0409d82570105 0x101c2058635022a 0x2340734257823a 0x89431882ed0126))))) (q (q (q (q (w 0xa6c14c80390676 0x22d409740398736 0x11fc3538443039a 0x101c43a80a70412) (w 0xcf43a7408d828a 0xe4479808d0b06 0x157c2cd87790736 0x45412b829b080e)) (q (w 0x18d4122811b0c8e 0xd9c08c876d0816 0x24b2046c11d080e 0x1ffc14d8779067a) (w 0x10841b3811b011a 0x186c434408d86ce 0x23408d829b06ce 0x39e10487c6811b))) (q (q (w 0x18b208ac20b0d31 0x174411d80ed0336 0x914302812c8233 0x6f42e8811901da) (w 0xce419f83fa8233 0x125c02182b88237 0xfc43182d1090e 0x6f4138847f0932)) (q (w 0x1324270886e807f 0x2cc32a84528087 0xcb444480d6823b 0x191c1af85d4839b) (w 0x12ec12bc4030477 0xb460e8801303a6 0x4c145828d0af5 0xbde30082f68673)))) (q (q (q (w 0x1e3c00586d30d61 0xb44069878e892f 0x135c1ba44ad83a6 0x74c24b84ad0da6) (w 0xb4616880d30016 0x35e193833b01ad 0x14ec28282550301 0x18aa24bc5b50be2)) (q (w 0xb440e980d10212 0xc36186875e895b 0x73225bc4ed05a1 0x6f42de44d78a5a) (w 0xc3420844db8bee 0x105c1ff80d7058a 0x213206bc00f000e 0xbd41a942bf857e))) (q (q (w 0x35c00384d707fe 0x7440fa82d1095a 0x35e25b823503a6 0xffa11ac33707cd) (w 0xafc14f41cd839a 0x105442884010736 0x8cc06b8235039a 0x7d40e881d3096e)) (q (w 0x12b4168800f000e 0x2304337886281af 0x7460318550839b 0x7d606b821d03f9) (w 0x74c0fa81f30cc1 0x7d620185bc83e7 0x8d60cd80631155 0xafe2d184050be1)))))) (q (q (q (q (q (w 0xb160c5812906a1 0x1002168c7bf0cf9 0xc2217ac21f0682 0x96c206430d8156) (w 0x1b4c200433788aa 0x151c42c88ae87cf 0xf321ffc7ab09f6 0x58442843cd8ed2)) (q (w 0x104606b81fc881b 0x1c3a012c02511f5 0x20dc009847d051a 0x12b626f83ce88ab) (w 0x188220ac4150759 0x18c08c44b78c26 0x137e3d7862089af 0x7e2270c06303c9))) (q (q (w 0xb741f141f98822 0xcbc1ba44118536 0x140e151877489db 0x14b614f832709c5) (w 0x14e60c4821d03f1 0xf0630b83970781 0xdda22ac19108a9 0x3d22b1c15b06be)) (q (w 0x5408b855f0b36 0x37c06e822d0076 0x10fc136812f00fa 0xc1c25984890896) (w 0x5605481450e0e 0x1f61af833f06e9 0x14cc2a4813f09f9 0x30407140dd919e)))) (q (q (q (w 0x38e004879c81bf 0x243207ac2c9058d 0x51407341178532 0x8b6144874281cf) (w 0xbca07fc13b01fd 0x5043d1429b8536 0x46e1a0811a858f 0x9ca179c00d07e9)) (q (w 0xa543b442738662 0xa6e14b829a852b 0x7aa01cc2930071 0xcbc42241eb865a) (w 0x15c0dd845e867f 0x10fe19a884487eb 0xe2e183838b07ed 0xc1a0a8c0fb02a1))) (q (q (w 0x58419943078efa 0x15d61cb819288bf 0xc8c00a458b8306 0x167e34f8544802b) (w 0x93401d80190109 0x114c3a588670ec2 0x1224225847704da 0x11c10c82c48033)) (q (w 0xb160b08826849b 0xd441f281d50799 0x141a1a8c0470432 0x175436943cd80b6) (w 0xff440984050ea2 0x9f40c58807032a 0x11c19b86090432 0xcdc35f88d30ef6))))) (q (q (q (q (w 0x101441f4195808e 0x5c43bd819502e2 0x103219bc8d3032a 0x63c3a781fb095a) (w 0x7e40c481f30cc2 0x11c10c8195066e 0xffc203883c832b 0x20c0b08171042e)) (q (w 0x215c196813b02fe 0x9f41a8818f0e9e 0x11c10c81950ff2 0x9340c581f883e7) (w 0x11c0ca821903e6 0x15640ae850c808f 0x7320c5c06300b6 0x8442d441958546))) (q (q (w 0x167c2ab41f38a2e 0x8661dc8582842f 0x16aa126c0630aa5 0x926124853104aa) (w 0xd5a13ec1d7110d 0x190219bc3550f7a 0x1b4a1a8c10b020e 0xee6181878f0b9a)) (q (w 0xcc41c182bb0599 0x2282166c5cd064e 0xb3646e82cd0772 0x23741b381010119) (w 0x21341da8326811b 0xd54178804d0686 0xd940d282c1069e 0x101c2ce88dd0da6)))) (q (q (q (w 0x10b41ba404d859a 0x15dc2cb404d809a 0x69602d80828203 0xb3631780470039) (w 0x1432198c2e50d89 0x1a1418543b991ae 0x17a420285a087ff 0xa461608290881b)) (q (w 0xa4c14c839b07cd 0xd7c46d86d687cf 0x167e48e883e8aef 0x15dc19e840511a6) (w 0x92448145bf86be 0x1fdc0e785bd09ce 0x201407982d50a1a 0xd842a088d30b7e))) (q (q (w 0xd7c2bb833d080a 0x1e42cf88048b7f 0x16f427380830296 0x16fc0808047043e) (w 0x234c1b0833d0a82 0x15dc1f3840506be 0xb3405183308aef 0x2162198c453025e)) (q (w 0x167e4308101043e 0x167a2dfc7ed0105 0x4bc19880ed0146 0x16fc402804d025a) (w 0x236c36b835d07ce 0x1dea198c35f0aee 0x11fc38a85990fee 0x16ac46983310886)))))))) (q (q (q (q (q (q (q (w 0xd84298835d0da6 0x236c36b83e70402 0x1dea198c57706be 0x1b4c4698331123a) (w 0x15dc1af88db06ba 0x236c1ae86d30fe2 0x924439433186be 0x3ec46584f30296)) (q (w 0xcc40d287ed103e 0x6c41bc8063058a 0x77c46984310372 0xe040f881ef097e) (w 0xefc459818302f2 0x1f0c2068331009a 0x122427380830156 0x187425984770872))) (q (q (w 0x1d4416c8793095e 0x236c1a0831b0da6 0x20143f68274834b 0xb160c4801284eb) (w 0x20c13a810b0f76 0x1e140d28101043a 0x3b41a084e7057e 0x1d4416c87c3012e)) (q (w 0xb5a04bc8db0da6 0x13404b82cd11de 0xf6a04bc8db0662 0xd4c3cb808f08fa) (w 0xb9439e82c10626 0x10142a041a585ae 0x25c1ba42758a62 0x1b4c0cc40978662)))) (q (q (q (w 0x1ce41da83e503aa 0x136198804d012e 0x25e28882110aad 0x75634d81cf0fe5) (w 0x10d2198c1230fb1 0x1da1dac2a30166 0x23f201bc1c5006e 0x5042d740778646)) (q (w 0x97c34643e78a6e 0x155c191851084bf 0x10c600487da881b 0x1b3a21ac1eb06e9) (w 0xc0d0436b86d6 0x12be214842b08b6 0x1ff22bbc1cf0dad 0x247428241298252))) (q (q (w 0x167e031805b0aa2 0x176405180ed04e5 0x154449588c1025a 0x14140b6815f0a42) (w 0x11ec23f844305aa 0x14ec2f8837b0276 0xd6c2e286d30b3e 0x1b5c1ae836106be)) (q (w 0x1c92139c5eb0b8a 0x20622cfc0fb10e2 0x15c0f245d182ce 0x15c2a945e18376) (w 0x5142ab45e98a0e 0x184431046058a4e 0x1fc2303c2110646 0x11c4458609865e))))) (q (q (q (q (w 0x67e0e7819e8c23 0x73e1bd890f06f1 0xcc2309c15b105d 0x123c16d433182ce) (w 0x12ea043c08703c6 0x4dc09a80cf0212 0xb6e0b084a483c7 0xb6c01182f30975)) (q (w 0x11c0b087a503c6 0xb6e02381da83c7 0xb6c04881050d5d 0x123e0c185ec85b7) (w 0x1296222843303e2 0x230201ac16b0069 0x29c25280a70566 0x22c41e80350a4a))) (q (q (w 0x11c2c9857d0122 0x76c16d8555038e 0x12943aa4035808e 0x22e0238593014e) (w 0x29c3aa820d0e51 0x129609f887e85b7 0x12ba2f6c73b1079 0x7c40f781b903be)) (q (w 0x179c2b4867d1156 0x123c09784450866 0x89c0238593014e 0xdc03441b98a4a) (w 0x4cc09a835b0046 0x1d9c2b9810d03d2 0x58437380350b9a 0x6e42aa85ed03c6)))) (q (q (q (w 0x1b4a01ac5ed0afa 0xd40f1875b0f1e 0x17cc0dc85550b9a 0xd6159857d0bda) (w 0x43409a815d120d 0x57601a857d00aa 0xd40ae80630aa9 0xf7c04340358afa)) (q (w 0x6fc0538622810f 0x5c40b085090aaa 0xbf20aec0470b26 0x5bc27541b98c6e) (w 0xd419988dc83c7 0x180c0bb808a85fb 0x164c2f385cb02ba 0xdb40798509008e))) (q (q (w 0x5842aa88e5088e 0x241c0b4853f0566 0x149417e85f302e2 0xd42d3857d0bda) (w 0x22e3e186ca806b 0x177415080ed08da 0x24ac460803f025a 0x17342e5856900c6)) (q (w 0x17cc310847f0886 0x16e429282b30afa 0x1dfc25d403f806a 0xd4a0aec7a90cda) (w 0x164c0498579085a 0x173408386df0266 0x16e4159857d037a 0x7c0394169806a)))))) (q (q (q (q (q (w 0x1a3c25d8725026e 0x1ea40ae878f02d2 0x20f401f855502be 0x1d1c2ee401f8be6) (w 0x21dc33080a906be 0x7e42f9817f037a 0x804159857d009a 0x8242c982110bf2)) (q (w 0xd42dc8525003e 0x24043d484ba807f 0xfc2aa815f0f22 0x7c10082090b26) (w 0xd42dc8525107a 0x1c7c197878e803f 0x7c2e68375007f 0x6ac017806e80e7))) (q (q (w 0x109c22e843b0342 0x1fc078843d000a 0xfd433584850036 0x95413786330d22) (w 0x1b5c1af82a90bf6 0x15c0dd82c700e6 0x5b429f85550a12 0x15a40dc817b02b6)) (q (w 0x16e42be85cd0b96 0xacc00f80db006a 0xaac1f883988037 0xbe1d18420803f) (w 0xc3201ac20d03dd 0x87c0fd406f8646 0x4de254841c80e7 0x19020aec16f0d85)))) (q (q (q (w 0x5a602380d30196 0x22fa0d5c51d10a5 0xcac0d5851d07f6 0x10820d5c32d064a) (w 0x9c03442a984ba 0x4e400480688557 0x1b6212806d021a 0x4e403680270dc1)) (q (w 0x1b621281ab021a 0x57c3bf87a50dc1 0x1dc2036c06d09e2 0x1b408482b38de2) (w 0xace08582b280db 0xacc21286f311e5 0xdda036c1ab00da 0x6ac1ba42b386e2))) (q (q (w 0x11fc4398082858f 0x28c445812b0886 0x148c0d586f306c2 0x22fc03685110a32) (w 0xc360e6808285fb 0x1af415080a3056e 0x144444585ff0de6 0xd840d580ed00da)) (q (w 0x143a036c2fd117e 0x14a4036825506c2 0x1b6163835f0a32 0x1dc403681ab0fed) (w 0xb1e3cf801a8357 0x132a17ec0590a15 0x4a61af825b0252 0xe6611486890e25))))) (q (q (q (q (w 0x142c48a85750a09 0xf7e2f4805709e2 0x217c0c1820d0a41 0xe661ef867d0732) (w 0x154c2ab858b0aa1 0x10ee2888545084f 0x60c219820110cd 0x6d4390844504ee)) (q (w 0x10ec1ef8399025e 0xf740564277808e 0x183c26883f3077a 0xe5c0df8445088e) (w 0x13e42c8858f025e 0x9dc40587010b2a 0x584041819d0876 0x96c00e868d0276))) (q (q (w 0x1a32056c0470252 0x2b612d80ad02e2 0x4a629180ab0b21 0x96c110816f04f1) (w 0x8c03440ad815a 0x11c35788810f72 0x9de05381aa8443 0x6fc42e4399833a)) (q (w 0xf7e02b85f70be2 0x13ca1f9c35f06a5 0xf6c00d443b82e2 0x10f61af864687b7) (w 0xb641bf83cb07b5 0x6fc0a1888286ff 0xa4c196822c8797 0xc9c464422d851a)))) (q (q (q (w 0x9de13b84908527 0x67a218c4310035 0x4ec1f0419f8682 0x23da236c88b01ba) (w 0x222c06e85af04ce 0x222c2d7819e891f 0x67a248c13b01ba 0x222c24881410a6e)) (q (w 0x67a248c13b01ba 0x4ec06e888b0a9a 0x15341f0419f8922 0x124644580dd0276) (w 0x4ec24883e707c1 0x166206ec88b01ba 0x51427843e1891e 0x51c28843e789ea))) (q (q (w 0x168a1f3c3e7029e 0x1532247c5a5068a 0xb9400d449180c6 0xf561ea801a85cb) (w 0xfa21ebc3d70035 0x18a400d43e9877e 0x76e1df81da895f 0x6a1f2c3e50035)) (q (w 0xefc17642e185c2 0xbae175801a85db 0x6a174c2e90035 0x75c00d41d383a6) (w 0x12ee35e801a83af 0x1b521c1c3bf0705 0x1c3c00d44cb877e 0x13c63ab801a89d7))))))) (q (q (q (q (q (q (w 0x6a279c72f0035 0xefc3bc45098dca 0x14fe3a2801a8a4b 0x6a277c4ef0035) (w 0xefc1a145558bfe 0x15a61df87268687 0xfea2bac3bf0f1d 0xefc37643fb877e)) (q (w 0x15f62c0801a8af3 0x6a27bc3bf09ed 0xefc3c445818f42 0x164e3a9801a8b17) (w 0x6a20bc3bf082d 0x1d8c00d43d987b2 0x16e641c801a8b4f 0x6a2e5c8450035))) (q (q (w 0x213c00d40298052 0x15b62b6801a8b9b 0x6a2eec87b0035 0x14400d45e78f32) (w 0x17a6430801a80a3 0x1c5a2f6c3bf1099 0xefc35245f3877e 0x17ee1df88dc8bf3)) (q (w 0x6a2ffc6cd0035 0xefc07a43cf879e 0x185e3d6801a81eb 0x6a16bc2d70035) (w 0x1ba400d41918322 0x10b61df842c8c37 0xbca30ec75d0035 0xefc01c42f3877e)))) (q (q (q (w 0x115622a801a8073 0x6a08dc3bf0235 0x12b400d443f887e 0x96012801a895b) (w 0x6a19bc3bf066d 0x69400d46238ede 0x2361df808c834b 0x6a148c2910035)) (q (w 0xefc46a427d84fa 0xcfe19f801a8c53 0x6a01fc3bf007d 0x1bcc00d448d891a) (w 0x9ee1df827a8037 0x1a6a1dfc8c709f9 0x18942d245778aee 0xbec08f80a08c4b))) (q (q (w 0xba4189809b01c2 0x3243d281d70b4e 0x28632781308137 0x165a070c16f04ed) (w 0x15a4193411f8806 0x47a0b7c11f0b12 0x1624195832507f6 0xd0a0b7c1ad02de)) (q (w 0xba614e82bb06ca 0xbee1a782f10685 0xbb404c83a30f99 0x1b4c349857905e2) (w 0x6b401f8575033a 0x5bc1af82fb0b12 0x3b40958544807f 0xc1c16c83530d26))))) (q (q (q (q (w 0x1614412814b0d3a 0xd7c00e81ad015a 0x3d438f85150b2a 0x14bc18d85890af2) (w 0xfe01f816f06be 0x162401f82e90da5 0x56c412403f82de 0xfc08f416f82c2)) (q (w 0x23407a82a8807f 0xdc42c4832d0da6 0x3d62018597007e 0xd8c17680990481) (w 0x21240f588010746 0x2342bc825d0206 0xfc2c480f506e2 0x15da01fc4030b2e))) (q (q (w 0xd7439f40f58b12 0x6b61ad8036823f 0x47c39f813b0b12 0x16241ae815c823f) (w 0x47c27c81490a2a 0x145208fc52f0e7e 0x53427c814b01ea 0x1b74297811f0b0a)) (q (w 0x47e15d82d681eb 0x1a320aec5d10d6d 0x52c28e424184b2 0x1b1a154c5af0a6e) (w 0x1963bb864100ca 0xb1c30b80910bd1 0x1c2217dc58105e3 0x13c41ae87490f16)))) (q (q (q (w 0xb1c172832d0d96 0x212c32f43078afa 0x162438483270b96 0xbec16381d705ca) (w 0x164c18385ca858f 0xbec2c483078222 0xb1c1af84f0864b 0xb1e19282e509de)) (q (w 0xbec163830706a5 0x1b2a163c2e50b12 0x47e2e58589023e 0xf5c15682f90ed5) (w 0x23c04a83190036 0xd4c027811f0cbe 0x13e172858905ae 0x47e02785891039))) (q (q (w 0x160c202835f0b2d 0x13c047865f1096 0xb9408f801b0b96 0x15140e6856a809f) (w 0xadc160847d0192 0xb1c07a804f0976 0x28c2aa82a10b96 0x156a027c11f0036)) (q (w 0x6742c885890aee 0x190a08fc04f024a 0x16f2156c1070216 0x2002125c2490496) (w 0xd841be42c786c2 0x19141b0864685af 0xc1e21e826685f3 0x9ba192c65b07f1)))))) (q (q (q (q (q (w 0x9242cc43658956 0xf2c28642498496 0xd2125c5290bee 0x1dcc14240358156) (w 0x1a5a0acc72302b2 0x67a142c2870502 0x67e09d827f1152 0x146c29a814b0989)) (q (w 0x152c27f81590d82 0x6c4431805500b6 0x122421c849f0962 0x60c14284c9098e) (w 0x6f414182810b86 0x5662e385710b5a 0x144a1b8c6a909fd 0x152c02d84ff02be))) (q (q (w 0xa0c1408863059e 0xa142e1437d84fe 0x113a1e5c49b0986 0x218c167854b00aa) (w 0x15c414182810796 0x16c1b8415982b2 0x218c16785d30a96 0xa14263849f080a)) (q (w 0x15c414182810b86 0x129a0acc1590b36 0x57c48087a90dbe 0xb5443184ff0a96) (w 0xa041a284c7093e 0x161c2e182870506 0x227a142c57102b2 0x218c2a581c9021a)))) (q (q (q (w 0x127c02681d306fa 0x11c1418281098e 0x161c14285cf0ae2 0x8042b6434582b2) (w 0x16b42428621009a 0xdc60ac8587008e 0x13fc2cd815f0d15 0x174c16a8055080a)) (q (w 0xdc424e837d059e 0xa040e485350296 0x15c402385ad0506 0x5642c382850b9e) (w 0x218c24e837086fb 0xa0c1be854b033e 0x146c1c9817f008e 0xd141c6839505ea))) (q (q (w 0xa1c2e182810ae2 0x5642c382850b9e 0x14b4253419f8b8e 0x173c3c181eb013a) (w 0x38c13f828506be 0x161c20185d30ad2 0x67c203859b02b2 0x21042e741598b8e)) (q (w 0x174c142857506be 0x5640cf827f0806 0x1ae417641598b8e 0x4de2178136833f) (w 0x9fe08881a30b15 0xb74140c7c3053d 0xa1620185d50507 0x162c0cd87f70495))))) (q (q (q (q (w 0x156445e878d0b7a 0x17ec31f80cf0186 0x28c2a184030b2e 0x73416383d2850f) (w 0x22f42ac82a1056e 0x2e4064830f06ae 0xc6c051828705ce 0x17c42fd80830306)) (q (w 0xc4a0e6c4030b2e 0xa9414042ed8636 0xb7418d85d5062e 0xb9c31f840305da) (w 0x73620181cd05da 0x4ec2868031013d 0x1d5409684a50a52 0x9c010409f8a82))) (q (q (w 0xeb428682cb062e 0x6c40cd81b5037e 0x27c223836d0366 0x60c1c1831b053a) (w 0xa7a010c4030be2 0xc4c18b82dd054a 0x150c18d85d50042 0x86041840300c6)) (q (w 0xa84359813b06ed 0xadc1a6834b0622 0x40c076831b0042 0x15640418063021e) (w 0x8620185fb021a 0xe5441682010801 0xf4c261838f0ca2 0x28445e8445078e)))) (q (q (q (w 0x8405180c30262 0x43431f855900c6 0x7340768103021e 0x17ec2a180830306) (w 0x100c2cb85f10636 0x51410486508043 0x84006827e8263 0xedc1d640218bf6)) (q (w 0x6fe0d182c10f62 0x18fc27182830e79 0xe0c20185d5037e 0xc6c01083a70bf6) (w 0x80426d8152839b 0xc5c041802b00c6 0x18fc2ac814101a6 0x40c088810d0a82))) (q (q (w 0xe9c2de81cd01da 0x17ec18d8021008e 0x29444d40218806 0x11fc02385bd09b6) (w 0x4b4223844306da 0x504069808300c6 0x4342a0863f0ab2 0x3b4081810f0222)) (q (w 0x100c02385bd0bf6 0x90c06b86ea8057 0x18fc45e81a30422 0x11c2de80d3018a) (w 0x8041ce802b0806 0x68c16240a58bf6 0x18fc1c181be81af 0xe7405281fd0312)))))))))) (q (q (q (q (w 0xac2fd84030402 0x54e1b08782814b 0xa7c0c4c32b09c5 0x38c31f81bf8576) (w 0x17ec20185d502a6 0xb7414d835282a7 0x54c1b08354839b 0x17ea0a9c02b039a)) (q (w 0x121c2a141cd8fd6 0x11c2de81cd0336 0xac05281530806 0x14a419782d6814b) (w 0x29409d8611028a 0x100c02385bd024a 0x54e41f8542814b 0x1564068813302be))) (q (q (w 0x20c0158403014a 0x9ec36287b68057 0x17ec121858b0122 0x1cf2052c2bb0056) (w 0x100c15d85d50d96 0x294087834d0c7e 0x29620182c10bf6 0x11141e2860f0d29)) (q (w 0x2941db85ec839b 0x1d540e682da83fb 0x40c08685410ab2 0x7362fd840301da) (w 0x1bac0e684ed0a51 0x8416483550e8e 0x17b4201802b0b2e 0xa1a052c1fd014a)))) (q (q (w 0x45c18b88bd039a 0x1cf416e829f054a 0x20c01585970042 0x68c20185d50026) (w 0x175436580a50bf6 0x20c2f881830d46 0x100c01585970bf6 0xac41578286822f)) (q (w 0x1cf416e829f0996 0x60c08b86eb064e 0x20c01585970be2 0x100c2ea86a30026) (w 0x45e05285fb0346 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(10,460550267830307604527801688089),(12,589388002770738417019819339684221330645021),(13,118761685434482),(14,14362787926),(15,277330306792439746886575341625),(16,138552894447705),(18,842273745229897842),(19,118761685377159),(20,842274297670066290),(21,138552895004787),(23,1139531665628430507),(26,11437526309087280939033),(27,64080595584961861077139601),(28,1121512319182119027),(31,119309226369078),(33,130568453148416927244681254),(35,1581239),(38,2039994),(39,118209714733110),(40,118208976740466),(50,7084265876919166050368),(54,118210386133016),(55,12618117929805699014681),(56,14362001441),(57,1121496924475826326),(59,36573806464460724954718233),(60,4169256927072885145631),(62,16980189337),(65,46),(66,282270278373146871828672757766),(67,4612231018311381049395),(68,544757696257681158551681302668),(69,119311441608858),(70,12483534963),(75,9150296712868308394014),(77,7932942212246935855218),(78,139104932790485),(79,214033628817195804650808581329005116676060145588060174),(80,16624574865262352122691598),(82,138552894898291),(86,139102583791803),(90,7627097208897392872371151748735037),(99,873798943695364234),(107,7158178974346415235218),(110,105563720744993),(111,824242854582894622),(112,869283242459783191),(113,14429905043),(114,702645114417717281),(115,2398324453952106733582),(116,14497095833),(117,711654513233231905),(122,12214255649),(123,968361891486474387),(127,64986662602727998372716577),(128,138550948839478),(137,7158178974346951868550),(138,36572404367797585294180384),(139,1135025317289214067),(140,463043376060961994285355622414),(141,1139530015756722291),(142,26297162157928485549760526),(143,819717807968346135),(144,14430052512),(145,13758603409),(148,819738702582046743),(152,19647073922275907427573782),(155,56826809229922695329688857869463666694),(168,87421711753366),(169,138548129792115),(172,67),(174,12215099446),(177,106663165239441),(180,968374535333167168),(183,1116992773951840313),(187,247607957310063223079140941863),(189,13020405913),(190,1805998429646979106),(192,2398346971400487747601),(195,1324114369164140550),(196,118210990366855),(197,9298028296396704440335),(198,102816619348115),(200,846779546564911218),(201,4464580488031405129753),(202,31133049921837739807072278),(204,16712106200),(206,963870386419859479),(207,117661905338483),(208,1342104577746755594),(210,990910679707304050),(213,14429650968),(214,66800678679094776720228497),(220,13020430489),(223,7933054826429560578183),(224,123616834470152191827386402),(228,1302685),(229,136355885326525),(231,139102650908832),(232,86868264083471),(233,102816619585650),(234,86871687438366),(235,102816350888050),(237,100067571810419),(238,12483190886),(241,13020700825),(242,71946493676246668789299004826024402958),(244,14765531295),(245,139102785298626),(249,9150422813657874776121),(250,138551350943808),(251,6899906535768877908119),(252,1121499123901980838),(265,297135834677153679078179749912),(266,12483190896),(267,9150449851754554531870),(268,9150449853955188408377),(272,7896075745697281015952),(276,14508844018487257410486286),(278,16711868611),(280,2398342468351690014751),(282,6308998163284021731350),(283,139103389196475),(285,1597564),(288,106115422748829),(292,1135012671697158205),(293,623967724294197779881284329494),(294,86868935172111),(299,1597555),(303,139101174235293),(304,9335151500565276999836),(305,136351925076083),(307,139101241286801),(308,8117513250619136376978),(309,888878731603387024313852297264),(313,1121517810095759407),(314,138550948626460),(315,83566574952471),(317,116010692010099),(318,134152969150578),(322,9298127403081398435955),(324,14497276099),(328,118208037216370),(329,9335174015815440154808),(330,16980541645),(339,118211594076303),(340,878307490923741217),(341,972895726676861066),(342,837756952268292154),(344,128107534688406),(345,139102717739165),(348,181424519471114),(350,115462479495307),(351,16912957542),(355,14094393501),(358,14362820694),(360,391232575514785414669884710934),(365,36572035410387666330664985),(367,9335174027360312295618),(368,14295916658),(370,14430134386),(372,139102583890035),(373,14161174642),(376,124259243548786),(377,842273196547858547),(379,11142698198520106967082),(380,107214867251355),(381,1017931725769457778),(382,1116971880478400527),(383,36573216092080926179401742),(384,16979853469),(387,16979796113),(390,333304857480126486),(402,1544801199621603384),(403,1121515618656944322),(404,977399330331181209),(408,118210520391825),(409,2072736),(411,963881381267652723),(412,842260551291715718),(413,1121515617918664857),(415,118207768748146),(417,990909579994415219),(424,864778550032515136),(428,1598832846787936290),(433,139102516641946),(434,1441231049958326304),(436,139103053611202),(437,109964183199901),(438,3481903),(441,16913031283),(447,97863179329587),(448,23757471843),(449,1859699),(450,9335169510015715664027),(453,62480652685583583982852178554145570838),(456,19647258430245742634549270),(460,6715326495137976279063),(467,118761685704851),(472,3894599021803947797848626720792608),(473,968374535333167216),(474,31435871731103500308176927),(476,138550948528144),(479,9150449851753615007760),(480,931039112868091517959456620582),(486,79172353777679),(487,102816619348082),(488,57128054056024804384047118),(489,9297870667660967288857),(490,134155586650226),(492,9003029042994028437618),(493,124258908258418),(495,623959258529593246938378190865),(496,7084387480707046834209),(497,1139526167869014170),(498,139104933027954),(499,711652313672458273),(500,136355885252723),(501,26599578080260235488075793),(505,16980263066),(506,19647258389713345988214801),(511,12618482758210296528918),(516,224308694499386),(518,9150296712869919252510),(520,1139528917520498842),(521,1139516821147631786),(522,9335156007464110366890),(523,134705007009907),(526,103375628089502813068115986),(529,14351864145614343323654),(530,968361341193633816),(531,74959230379077708355452953),(532,1747451634491162658),(533,282280554242613596177798807570),(534,14832582771),(535,15089733908562725388294),(536,118207567519858),(537,3449143),(538,139102986625218),(539,3514655),(540,3547439),(541,869283249237753872),(542,2072771),(543,1121514514984001650),(544,10551929453569168900127),(545,3383583),(548,968374535870177414),(549,3547423),(550,1787984031137497122),(552,219910647988282),(553,10551929453568162258958),(554,6936818045460558168178),(555,160950038534037874867708354574),(556,3186983),(557,3186987),(559,16980123807),(560,2629935),(562,34154552733070276633559054),(564,279794096099992167325771186190),(565,14315123807345938333762),(566,873803891430621217),(567,3383607),(568,299601136580997818180438376462),(569,139101778436253),(571,3547447),(572,711654513232969761),(573,96718677764131256539545629),(574,124804368777350),(576,1139516821147484313),(579,34154552733070276901994527),(580,3547457),(581,3285347),(582,102816619257970),(583,13208706492833760591930),(584,107212987293711),(585,3187019),(587,623979813995205886171513348118),(588,3383631),(590,3481935),(593,3187027),(597,9664208945),(598,102816619323506),(599,7158178972145177116786),(600,3514711),(602,711649014735487006),(603,299616552525263421529146122272),(604,80273610948710),(605,118211057238130),(606,16913375453),(608,3383655),(609,3449191),(610,96718234826095207838384153),(614,80273610948720),(616,3481969),(617,702641815480746012),(619,56523849616816649693036575),(620,1116972981198831736),(621,1135012667535532079),(622,1896081971361808440),(623,279794095989347741577211330592),(624,8782530966338704686193726175051807),(626,7896026202252887867535),(627,138550948593688),(628,26296202859679909463449626),(629,1017928977057505394),(632,9298276030116244635762),(633,842273745968128114),(635,1121515617784447091),(641,66494720499927195075207182),(644,842273746773524594),(658,9335169523761758765171),(668,136901748514951),(671,828762947421626482),(673,16912375920),(682,118761685827698),(689,139102717730969),(692,139101979762803),(694,842274297670320242),(695,1116992773347090489),(697,102816283877515),(698,14362976371),(699,13020373137),(700,9335169523761758806131),(701,115462278439071),(703,138550948528241),(709,6899902032168378056819),(713,68311208710241123220471862),(719,87971601817735),(732,9298276030114566692978),(735,138550948642831),(741,118761685311602),(742,846779546565165170),(744,1286289),(750,138555109695602),(752,8782530966338704681682979587874833),(755,8338874179505261527154),(756,118207835979890),(758,129755929460851),(761,846779546498056307),(764,1117027412191920243),(765,16912957555),(767,118210923348082),(768,105562780344367),(769,11142342353119804121105),(770,9150296712871999447073),(771,299615645498780756036223762457),(772,14429659169),(773,1116998270905163831),(774,2941215),(775,3449209),(776,968374535803076641),(777,100615985512601),(778,3383599),(780,11142297321521979711530),(781,842273747041992818),(782,846779546565034098),(783,12282380438),(784,11806425149669892284448),(785,139104932790386),(786,864793393506418749),(787,968386083359498375),(788,13087752307),(790,14508844018487257410519054),(793,19647258394216945615552526),(796,968361891486449817),(798,1508731716511252494),(799,1134987379708313724),(800,864771402066083904),(801,837749804301860922),(803,1802435),(804,1445722008624758840),(805,2629943),(806,19647073926779507122053142),(808,16926990828142991851642902),(809,3449175),(811,26599578080260235488083990),(812,3383639),(814,10588822942266880737311),(817,1139516821147631770),(818,102815008735374),(819,118761685434515),(820,14430003350),(821,19647258394225192422604814),(822,118208238706835),(824,9335119975917305544858),(825,83572548313112),(826,837755299443515453),(827,120959836577951),(828,13208413754460270542886),(829,19647110820264355939139598),(830,14508844000472858901004302),(831,837756402579324955),(832,842274297670213779),(833,11806208971939372072977),(835,118761685803158),(838,12953551008),(840,19647258394225192691040270),(842,13872496542762075086873),(843,13208332681418425950255),(845,14765203601),(846,710654055225011278907630157849),(848,1139526168003281090),(849,118211057508499),(853,120960373448851),(854,1597594),(855,106113543651478),(856,2072792),(857,2730433392477196206094),(858,79169199677487),(859,12214992950),(860,1745107),(861,5608458783280471924752),(864,102815008792718),(866,995413729243398294),(867,105562780868672),(868,12886081600),(869,119311441690818),(872,16979845277),(873,136903761952962),(875,14832697538),(876,13872496542762007986201),(877,1139544860908675226),(878,1286177),(879,100616052662419),(881,151046518514938761147261861910),(883,1117010369090683032),(885,138555109081203),(887,136905573990601),(888,87421510361227),(890,16980222106),(891,1022417731398590602),(892,102815008759955),(893,136901480038550),(894,118211594494102),(895,6715263390866586460175),(898,118211661480048),(900,14094540954),(901,6973675491067398676618),(904,14765531281),(906,11806479192865420607517),(909,1022428728394137754),(910,1022432576684834975),(914,87971601817742),(917,16926990841650492131721238),(918,26599578134303431016497166),(921,299615645461891771489036132384),(922,869291495844356238),(923,19647258394225192691089440),(925,12953264273),(926,118761685926023),(927,1802273),(928,1693474414291386424),(933,10551929453568162258970),(934,102814740168816),(935,136904768684215),(936,1720525),(940,14765252747),(943,115462278439051),(946,1745056),(957,102264245985338),(958,849303339624973870246088081440),(959,968361891486376071),(960,869295894964723857),(961,14765482123),(962,138550948061255),(963,1139516821147566234),(970,119311106113690),(971,873796744135131270),(973,118211594076294),(978,968376734960574611),(980,87971601719435),(981,837748699420827695),(985,116009148244110),(987,120960708993171),(989,7158165463547197513866),(991,86871082655759),(992,31133086873864435977625614),(993,1679514),(994,837756402579406875),(996,1504263854031978510),(997,864777994169081871),(998,102816283967647),(999,86871083196446),(1000,117660629655616),(1002,87421443293326),(1003,12483428410),(1004,118211191783584),(1006,7932924197847889428614),(1007,7932924198398517723281),(1008,968383331963191431),(1009,58639506901844915804782726),(1012,65289927304997658451706002),(1015,2072609),(1016,1769505),(1017,121509457936414),(1019,14497095825),(1024,120960373448861),(1025,138549068783646),(1026,138550948642846),(1028,9150422813659485626426),(1029,9150404799260976144438),(1030,74959009283906837427200087),(1031,13577312604388730609711),(1032,873801694353555615),(1034,675620217716523094),(1036,1310877),(1038,121510599254210),(1039,14765252753),(1040,13208337187767973240879),(1041,138546787311687),(1042,1116998272919207993),(1043,869283249372667934),(1044,9664602214),(1045,136349106503793),(1046,1135043453861634153),(1047,824246703410593945),(1048,86867257647134),(1050,6715326496793754263686),(1053,995414829090488477),(1057,9150548930945954291766),(1059,123615100178952994481725446),(1061,14094393483),(1064,9187455916698049331334),(1066,13208413754460270772262),(1068,7896044219949998620695),(1069,963870386016215063),(1071,1116992771199459367),(1074,12322888959833321889823),(1075,11437373169657520111647),(1083,1771099121151472033814),(1084,711652310853885985),(1086,1360122824748253201),(1088,106113543651470),(1093,864778000343957537),(1095,1581213),(1096,684626315714240545),(1097,10588894999310626013198),(1100,11806461178467179749408),(1101,96723363430780763346690080),(1102,14765236377),(1103,9298023807094353002650),(1105,120960775856281),(1106,1179750),(1107,842260551895662704),(1108,136902218088605),(1109,14206428078128464511811598),(1111,14508844000472858901004305),(1113,13208332681419566800943),(1115,138549069242398),(1116,26296534923593984359268377),(1117,819741997224288271),(1118,138548666589208),(1120,1288055334098952214),(1121,10551929449170115747865),(1122,2398346971401226027025),(1123,9150404794861318774800),(1126,475423987039837875248516300822),(1128,10604380190),(1129,16912957552),(1132,1134987379708313659),(1133,16913031354),(1135,1612345298024849446),(1136,105565599457344),(1137,138551351525440),(1139,138555109621880),(1140,837756396002205711),(1141,14429716633),(1142,9298023790048297885727),(1144,7516905543),(1147,138551350526011),(1148,7932973748439779303562),(1150,31133086873872682381991961),(1151,878307482668359705),(1152,824246703410520199),(1154,138552827338838),(1156,136902218358941),(1157,14496800913),(1160,96723215973969593341706272),(1161,136902150979729),(1162,819734300173066256),(1163,10551785333982039891993),(1164,100063074705447),(1165,819690869598052391),(1166,14496817297),(1167,16926990828142991851642905),(1168,107214867251356),(1169,31131906138136776894832665),(1170,36572035396880715940618265),(1171,31131869213123432084135958),(1175,14497112150),(1177,12618117929806504124441),(1178,61661710774921745690345608)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576113,get4 s2576113 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576113 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4c26b87110b79 0x28c061824b117a 0x1a8c00980830336 0x2942fd81a30baa) (w 0x30e2a184030ab2 0x30c04f88930be1 0x66c015859700c6 0x175435180130106)) (q (w 0xa7405285fb0346 0xd242018559022e 0x1cf407681030472 0x68c2ea86a30026) (w 0x19dc20180a50bf6 0xa1204fc5fb06aa 0x4c39e83490532 0x68c20185d50d46))) (q (q (w 0x45c04f80a50bf6 0x27e20185d509ee 0x130c30783c10a85 0x1bac20180210be2) (w 0x17c2061c463013e 0x165c06181cd8306 0x30e20180830056 0x20c01581cd0b2d)) (q (w 0x1dfc2ac41fd8806 0x16c031818b0a1a 0x66c06181fd0366 0x175435180130106) (w 0x2942fd81a30806 0x17ec08687c28187 0xf1426e4117822e 0x82c0d9847108c6)))) (q (q (q (w 0x18c08b85588317 0xac2cb80210316 0x1bac05280830336 0x100c06185bd013e) (w 0xac2cb8083039a 0xea405240218806 0xd7c21a40218042 0x18a404fc0210057)) (q (w 0x1b12052c0550cca 0x23a404140c3868e 0x2940c5c407022f 0x7f603184b4839b) (w 0xc9c16f8317054a 0xe7c3db841b0bf2 0x29401080c30106 0x30e15d828b039a))) (q (q (w 0x92e14f82dd0d41 0xa9401986cb0569 0x92c3df800b0562 0x20c052800b0ad2) (w 0x7f401081cd0186 0x73406186a30106 0x23c1f94033814a 0x84203864305ce)) (q (w 0x2441d48242814b 0x12d2061c10f0d46 0x20c03180c30672 0xd52019c033014a) (w 0x27a052c3a906be 0x1d62019c0330016 0x30e019818b085a 0x1e0c0c5c6710bd9))))) (q (q (q (q (w 0xb0406181a30222 0x1522019c0210066 0xf9c28c84fd0286 0x153447f851c8187) (w 0x52c40c8540839b 0xd740d641fd8276 0x52428685d503d2 0x16f436e854107a6)) (q (w 0x1b2a0d6c13b03fa 0x7f617281a50ea2 0x1492125c14f0d05 0x237c2b2427f8746) (w 0x199a140c17302f2 0x7da141c0b9066a 0x7de10a81110346 0x1c14148835f04d1))) (q (q (w 0xecc0fb848d11a6 0xe42065c0d10196 0xa4410886250f8a 0x154c0a2804d0bea) (w 0x3b41c841f78b6e 0x15b427982450402 0xecc05181f70322 0x16dc0688553028a)) (q (w 0x6460628523008e 0xb043c181a30315 0x62e2a182150222 0xecc0c580cb0321) (w 0x17fa0c8c3cf0197 0x17240c887050dfa 0x184435941918196 0x154c40080ed056e)))) (q (q (q (w 0xda41f186a10542 0xa9c37e83190cca 0x6fc08941f78b92 0x64410a818b0b92) (w 0x1c2c29c8384837f 0x6fc239867706aa 0xb740c585c90226 0x150c10a803303ee)) (q (w 0x150c1af81910196 0x7ac18b41bf8322 0x7fc2a185c9005a 0xb60658191037e) (w 0x62c01680e30025 0x4c2016c5c90322 0x43c10a40cb814e 0x254047861e8263))) (q (q (w 0x62e0478430812b 0x23c402e8061026d 0x2cc3a584450ca6 0x159c03d818b0bb6) (w 0x1644083855301da 0x1760ac8131012a 0x176a09bc35f0a05 0x17446981370862)) (q (w 0x41c2a9810f011e 0x4c404a85910bd6 0x4fc2bb850680bb 0x23e29e855308f2) (w 0x3f4083801100ba 0x1741f988d280bb 0x1c6c1ed409585d6 0x2540088009095e)))))) (q (q (q (q (q (w 0x3402e82eb06ae 0x3f61f98542812b 0x41e04a805d0132 0x41c121835f0db5) (w 0x4c604a854300ba 0x17409bc3a906ad 0x26602e823f0132 0x3400887970f35)) (q (w 0x26411e418b8012 0x3f404a409980ba 0x6542f540fd80ba 0xadc01c85230152) (w 0x176c1748355053e 0x18f43e441918106 0x1540cd82b71232 0x1ecc3e686770df6))) (q (q (w 0x105c17385db0126 0x3f4171813107d2 0x15604c80950106 0x1542a9808f0321) (w 0x4c412e841707d2 0x25402e80110a86 0x3f417182e70132 0x15604a8215020e)) (q (w 0xd202ec2090495 0x20ec1bc408f8306 0x2e4189409586f6 0x160ac80048133) (w 0x11aa05cc159085d 0x56421140fd82b2 0x4c60ac8846820f 0x2120bbc15902ed)))) (q (q (q (w 0x5640f2408582b2 0x660ac80188323 0x7a0dfc15909c1 0x5642f0401f82b2) (w 0x796081861a82b3 0x90a0f5c0550999 0x1460f5874d00a2 0xb943af804b1101)) (q (w 0x7ae02a88a7099a 0x1c2406a832901d1 0x1440eb82e50e9a 0x14602385c903d6) (w 0x146028874d0bd1 0x1724074c32b0bfd 0x1aba028c0510b96 0xa8418641eb819e))) (q (q (w 0xadc40e830f03ef 0x5042e4835706a6 0x16dc17282c70a7a 0x3a42e5405180a2) (w 0x28c2e480510e9a 0x33c42584cc80a3 0x15417280510aa6 0x3a6074801a80a3)) (q (w 0x762028c5c900a2 0xe1c00f41d9808e 0x7fe023858a803f 0xd4a125c1250731) (w 0x1a0406b428585ca 0x86c0f285d50ada 0x4940a280dd0a52 0x17da143c0470b7a))))) (q (q (q (q (w 0x11c2de81d309ae 0xf3a14cc0830b56 0xa642ac85730dee 0x8742d581d30b72) (w 0x99411a81e48533 0x15b40fd817f0146 0x20c02381d30532 0x11540fd4235844e)) (q (w 0xa6214dc1d30052 0x8d414d8299844e 0x20c26d8736846b 0x91408482430336) (w 0xa414d817f0c7e 0x156414c853f0ada 0x11c2de81d3046a 0x124360889e846b))) (q (q (w 0x175412183cf018e 0xa1c2ac804703a6 0x1f542944299846a 0x18fc0a58025019a) (w 0x3e408481050a82 0x8d414385590532 0x6e2012c0470b7a 0x41c21440f982b6)) (q (w 0xa2419780d4820b 0x8e435640d58cd2 0x4c146847d07b6 0x41c12b8012820f) (w 0x190c202823a820f 0x236a083c013020e 0xbe43564235887a 0x191c1b389208473)))) (q (q (q (w 0x148c478806e8477 0xa1e324827084af 0xbea12fc13b04bd 0xab423e8289880e) (w 0x11c09d866d0533 0x190a152c13b0efe 0x1abc064847d0512 0x4ec3bf8047054a)) (q (w 0xa9635688f88513 0x41c08687cd0d5e 0xa243bf87a5054f 0xa2609d87a90276) (w 0x9d2156c1cf0771 0x4ec1568149039e 0x14da0e7c2890356 0x6ac0e785010292))) (q (q (w 0x97c1b941cf8512 0x11c147828d0bce 0xdaa07bc13b01ee 0x73c07b837b0656) (w 0x7ac15340f78276 0x7fc25d41cf821a 0x4d40e780490096 0x4ec07b87a5021a)) (q (w 0x15340a185008093 0x2c00880d481ef 0x35602480470662 0x1fdc19587f30e21) (w 0x4f429b86d6839f 0x3540d58049039e 0x73e19587f681ab 0x3560e780d50e21))))))) (q (q (q (q (q (q (w 0x3dc09d836f0fb1 0x12406a80eb0356 0x35601085fe8093 0x12609d804906f1) (w 0x12207bc4030a81 0x14ca024c13b11d6 0x7ae07284fd0292 0x2c09d881d06f5)) (q (w 0xcc406141ff8e7e 0x394320425f9116 0x1b2c40e881f057a 0xaa433681ff0fe2) (w 0x4ec09980bf0392 0x112414c42898092 0x19b40ff82890216 0xd241bc42898276))) (q (q (w 0x4ca144c2890276 0x7fc269814b084a 0x39214cc13b0cda 0x4ec14c86390f52) (w 0x5243d484fc8533 0x14cc32086390356 0x19b40ff80490532 0x52614481c90276)) (q (w 0xa2602481eb0355 0x1b4212832f0d0d 0x3c2d78501029e 0x23b42ac406d8092) (w 0x14c40a08546829f 0xa6630285ba8283 0x12412fc1cd04bd 0xd840d242a78292)))) (q (q (q (w 0x12418180dd125e 0x696153832f0292 0x234203814111c1 0x2360248149034a) (w 0x506024860904bd 0x4a032c0650b6d 0x2340a087a500da 0x3fa036c1ff0276)) (q (w 0x1b4304881f06c2 0x1e940ff80490c82 0x12604681410276 0x4cc05f80950511) (w 0x12400781090de2 0x12609d808d0282 0xae2036c2a50f99 0xdfa002c005092a))) (q (q (w 0x60c45981f1038e 0x2564608082811b 0x6ca05fc1550481 0x47a07fc17502e6) (w 0x70c1df41098166 0x114a08fc26f04da 0x2e425f41418cba 0x5ec40440b98702)) (q (w 0x5560b383008293 0x5ce1c383890779 0x4ba0bac06f0a31 0x8ec2ee40af815e) (w 0x12ac1838522834b 0x20a0e1c083037a 0xe5c20381f3096e 0x107c1ee81dd042a))))) (q (q (q (q (w 0x1dea0ffc5fb085a 0x9140ff824184ce 0x85420386290bf6 0x120c307874083ff) (w 0x7ca12fc39704da 0x8540ff825f0482 0x77421685fb0c52 0x7fe4708263080e)) (q (w 0x91421080b5083d 0x21940df84a0816b 0x157c2d08083037a 0x90603c8082837f) (w 0x16ac07682e507e5 0xd5415b81be84c7 0x16ac07685a506be 0x7fc13182cd0b46))) (q (q (w 0x98e462850c837f 0x70a136c2410bd5 0x20c11881950152 0xd5416682b704da) (w 0x3b41f9835f05ca 0x9b612085f68463 0x6fe0df81ff0462 0x8c629082670a09)) (q (w 0xe42144c0630105 0xd7c0fe42a58dc6 0xd7c1988268854f 0x169409282d509f6) (w 0x4940d282e501c6 0xe04245845084d3 0x4b422284c3091e 0x9a416682a3022e)))) (q (q (q (w 0x45e09285a90b46 0x8ae22b822b04dd 0x20a016c2410059 0x70a120c5f508d2) (w 0xadc1a782d91266 0x1e4115835f0f92 0xb416682410106 0x111c24e84450ca6)) (q (w 0xa24096844308fe 0xb60ff81bf022e 0xb6016826d0b55 0x45e092823b054d) (w 0xb543058307118d 0x16a42fa8595054a 0x47a115c1bf005a 0x164428a80b50d36))) (q (q (w 0x7840e040b58b1e 0x9c42d085a50812 0x82c44c82a509d2 0x8ac1af869d016a) (w 0x130c268847f0502 0x111422384430c1e 0x45c16681090256 0x2d60ff802d037e)) (q (w 0xb34294832f0035 0xa9405180b3014e 0x16ac2fe85970416 0x7fc0df802d016a) (w 0x34c1608642805b 0x2d62f484bb01c6 0x111415b865307fd 0x168c04188c1032a)))))) (q (q (q (q (q (w 0x3b405a82cd0f0a 0x10400240d38816 0xee2002c2cf0586 0x1425081590aee) (w 0x49c42c80b10106 0xb343c280d300fe 0x69420580ed016a 0x1062af85a1024a)) (q (w 0x31412481f30721 0x1d4436283610146 0x69420582e503fa 0x7fc0168041024a) (w 0xae4001841c816b 0xb0c07e84930946 0x4ac22286530d66 0xc8418e85bf018b))) (q (q (w 0x1e142d081250cae 0xfd427d40d38816 0x6e40bd816d0492 0x34c42c840b0106) (w 0x16a402080b5059a 0x4940ff81a5005a 0x1605880048083 0x10601684050081)) (q (w 0xadc40e81f70aa9 0x17a425d82850146 0x2c6076859d03fe 0xb6400a889d09cd) (w 0x12a200ac36106a6 0x1e140c2841d0262 0x11fc259846f10ce 0x14c444c80ef0032)))) (q (q (q (w 0xb3405980150492 0xb420580ed0162 0x168c2d4855f03fe 0x5602082190b06) (w 0x1ec18d85cb0025 0x183c148842b07ee 0x9241278253081e 0x4ac1c8872b088a)) (q (w 0x16842ce802d0816 0x8642c185a90abe 0x6602081ff002a 0x29c00d832f0a2d) (w 0x160c0ff80190146 0x5241c540198082 0x924129860f0ca6 0x1d2c2748391088a))) (q (q (w 0x5400c82cd0166 0x16742d485830432 0x1014020802d0816 0xc8c1f54015805a) (w 0x5940b3851909fa 0x6607983790a66 0x146405483230cad 0x6416a84fd060e)) (q (w 0xd7c15382cd0fa2 0x7fc47b85990b5e 0x542db85bb0b32 0x6640c846c802b) (w 0xb609d83330771 0xb43f7816309cd 0x514092823901ba 0xf82016c015028e))))) (q (q (q (q (w 0x49400a802d0dba 0x10e407f8190802b 0x10603080ae805b 0x1aea030c04d0029) (w 0x3da03dc2fd00b2 0xcf436b40af827e 0x14c2058c7f70e22 0x50c09e84fb0ba2)) (q (w 0x2d62ce81e30a2e 0x21205cc1790171 0x17c0f881ef03be 0x4ac097803b0306) (w 0xb3201dc44b08ee 0x2cc13b80e111d6 0x145a02fc0470b06 0x21dc49287ab0aee))) (q (q (w 0x16a402f80830306 0x16742d18583009a 0x3a4166405f808e 0x28c09282390212) (w 0xf7c1dc4085808e 0x17fc15381cf0106 0x17c2038085080a 0x10ea069c1250472)) (q (w 0xd7c281837900b2 0x494079867f04ea 0x8e40f14059911e 0x1ec32b40e1824a) (w 0x5c445282a30a06 0x139a03dc35f0666 0x1ec473878500de 0x4ac222865301c2)))) (q (q (q (w 0x13406982cd00b2 0x16602f8407010a 0xc6c03dc7f709f1 0xa8c32b80d385aa) (w 0x13c29782cd01e6 0x1642c7859102ba 0x17c2038085008e 0x10140d684e680b3)) (q (w 0x4ec0f180b50666 0x166092823900b2 0x3408582c1066d 0x216173809880bf) (w 0x23e2598477011d 0x234204cc7a90999 0x209c19940b584ce 0x38622f80590aa6))) (q (q (w 0x2012079c1210bfd 0x15dc273405980b2 0x60c16a81930772 0x239c46983970106) (w 0x58407982cd057e 0x16607085fb00b2 0x191c1f681d907b1 0xa3c14b80110d5a)) (q (w 0x13407085fb00b2 0x16602480708023 0x4ec09984e50269 0x38408040718092) (w 0x238c008c0470022 0x14ac0aa87ce81c3 0xd7c2a9825f048e 0x4ec15980dc81e7)))))))) (q (q (q (q (q (q (q (w 0x4ec199880481ef 0x151c079880481fb 0x15440f382170a92 0x5407e8011002a) (w 0x99c36440fd8022 0x4263e8817481ff 0x1be03783230649 0x740c980ff0a31)) (q (w 0x23840c18397054e 0x442d785b50b6e 0x2e442a40ff83ce 0x5c01e80810b4a) (w 0x4540d881ef045e 0x11bc30a81830c32 0x82c138847f0982 0x18842448042802f))) (q (q (w 0x7201ec215072e 0xa9c18d877d04ae 0x172448e826706be 0xf400b81bd0d6a) (w 0x3fc10581e70306 0x22e40bb887c802f 0x57c2908505006a 0x1854237833302b6)) (q (w 0x72423f801d0cea 0x17ac0ee8621054e 0x5c2d185e30b8a 0x79c04180ff0416) (w 0xa8c037401781fa 0x7405180e8807b 0x11fc237803503de 0x72427382491132)))) (q (q (q (w 0x82c041818301f2 0x17ec46d82bf01c2 0x3f40f38011002e 0x9d201ac7ef002f) (w 0x3e40e484e70296 0x5c01a88db01c2 0x57c415401781fa 0x155c2fa88e70666)) (q (w 0x5e00b8011002a 0x1b4c06181231115 0x73201ac0f70682 0xd601a80f70682) (w 0x22a200bc04d002d 0x46c2b1406f82ce 0x1754454814e8103 0x1b4407240b98276))) (q (q (w 0x3de00b810081c3 0x151207ec17b0a55 0xec2030c01100c2 0x5c03040ff901a) (w 0x40620387d680c3 0xccc2ca816f04bd 0x18407b804d06be 0x57429782470b1e)) (q (w 0x164400885850b06 0x2d404b4061802e 0x151c2a4880301e6 0x4400a85570aa2) (w 0x1e42a640f3809a 0x3cc2d7859d0b92 0x190203cc0830022 0x57c36f87a91202))))) (q (q (q (q (w 0x3ce00885b70d8e 0x190c46c826701fd 0x1f7c48084d9059a 0x440af86df0f52) (w 0x404041806100f2 0x1ea4480801281ef 0x3a207fc15f0dbe 0x12c034410181a2)) (q (w 0x3ec392859f06aa 0x19ca07dc15706c2 0x1432085c3970c0e 0x42c16a815b0666) (w 0x20c20280791056 0xb3407987d71052 0x18407b80ff0202 0xf7436c410b80f2))) (q (q (w 0x56c100852304c2 0x1d64199860f0f76 0x19ac1af848302fe 0x18941e685f706ca) (w 0xb3407d810b0bea 0x18043eb84050202 0x4407980f701fe 0x13403080790106)) (q (w 0x1b5c40f4061846a 0x18203cc91d067a 0x5440280f38fde 0x3fc07a40f78022) (w 0x3de07b801700c2 0x15fa040c08101c1 0x262070c0f701e6 0x154c02a813b1202)))) (q (q (q (w 0x18407a8011002a 0x54429e4099802e 0x224428380bd029a 0x542a985b70132) (w 0x5c03080f50022 0x1462008c04d01c2 0x4200ac0e503d6 0x5e1138011846a)) (q (w 0x42026c1a30021 0x43c00840618222 0x2f608180108133 0x42070c10d0021) (w 0x8fc00840f384b2 0x3ee11e801081ef 0x4207fc25d0021 0x5c0d041018486))) (q (q (w 0x42e0e980108207 0x42086c25b0021 0x8cc008410f83ae 0x45627580108223) (w 0x4208bc6f90021 0x1424008411f8e3a 0x48e3c180108243 0x42092c01708a1)) (q (w 0x1aac0084127846e 0x4be3c380108257 0x42098c5930021 0x1734008413d9096) (w 0x50e2b68010827f 0x420a2c4130021 0x6340084147879e 0x52e44f80108293)))))) (q (q (q (q (q (w 0x4205fc0bf0021 0x15cc008414d8be6 0x5464088010829f 0x420abc61d0021) (w 0x1edc008416385e6 0x59e2bd801082cb 0x420b6c1f90021 0x162c008416f88aa)) (q (w 0x5de00b842a82eb 0x4208cc1190021 0x9f4008417989ae 0x6363318010830b) (w 0x420c8c48d0021 0x1f3400840ad815a 0xa601480108327 0x420d0c4810021))) (q (q (w 0x44c008409b8136 0x68e29c80108227 0x420d2c1e50021 0x11cc00840d781ae) (w 0x6fe25680108373 0x42012c0250021 0xa6c008405180a2 0x4603680108383)) (q (w 0xba00bc0170075 0xbe07f81b906ce 0xee1af827f06a9 0x1b61ad82e106a5) (w 0x14bc2cb825504dd 0xf5207fc58502ba 0x13d2088c11107da 0x55406141b984ce)))) (q (q (q (w 0x674196801a82ab 0x4242dd41cd8146 0x26403084b88213 0x74e12280f6839f) (w 0x502020c0410209 0x1ae41a141058416 0x54a0ebc2b7069e 0x9ec0c541538806)) (q (w 0x62e0c680ad03b6 0xcda0b8c1710e69 0xea43fb87c30d96 0x5c20c6c18b02a6) (w 0x7140c6800900d6 0x1ae0c5804d02a6 0x17c4416820d0079 0x100c2a188bd0b2e))) (q (q (w 0x1e6c00e873b0dd6 0x5d400481010122 0x40413d8153025e 0x1e5201ec06b025e) (w 0x105c1fe81990736 0x9ec11180918256 0xf40a681750202 0x4742c2403d80d6)) (q (w 0x743e587d10a92 0x20b410583b480d7 0x165c2ac85f10b7a 0x1bac48284030a86) (w 0x18640e8411d8042 0x20a095c1bd035e 0x296052803d023a 0x60c48f83070a31))))) (q (q (q (q (w 0x8c2097c0830b0a 0xfc358415385aa 0xfcc13d810082e3 0xf4041811d014a) (w 0x741128292814b 0xc4c01c829e823b 0x146400e833b0822 0x1bd405180a70166)) (q (w 0xa4c03540a78b0a 0x80421981f10792 0x29c4608651088a 0x15242da85850306) (w 0x1bd4052803d0106 0xa4c220801c80d7 0x10dc23f86210402 0x1bd430c84670c2a))) (q (q (w 0x102053c083037a 0x80c12880ef01e2 0x14ec21b86910c5a 0xbc2338063090e) (w 0x29c2b285e30256 0x1ac0de80a50336 0x74c335402f8106 0x6f403180830083)) (q (w 0xa0c0ba40a78106 0x1f414f40ef803a 0x2cc319824506c6 0x18c073852101de) (w 0x29401780a70306 0x20c03581bd0dea 0xe41f9402f82e2 0xd8c262829f0a22)))) (q (q (q (w 0x1cdc30a824508fe 0x1bd4052819b0c32 0x15440c1806b037a 0xe6041802f0a8a) (w 0x10604181bd0081 0x11fc1e384c10d2d 0x1f60c1862109be 0x1f410485770a21)) (q (w 0xcc3df801d1062 0x15140c180390082 0x20c035802f0aa2 0x148c059811c805f) (w 0x66c12680cb1156 0x24642c88553014a 0x20c37a803d0b6e 0xbc02a8175005e))) (q (q (w 0x17c40598926805f 0x100c2cb84db0ab2 0x20c0178021120a 0xd405c402f807a) (w 0xf4052802f0806 0xd6046830a805f 0x7c41e488230615 0x1d2c22284330ca6)) (q (w 0x15642cb80b30306 0x100c01089050be2 0xe601780ed0106 0x1fda01ec16b0341) (w 0xb6c1e286950636 0xf6414803d0a42 0x66c020c1db0289 0xd2421040558366))))))) (q (q (q (q (q (q (w 0xc9c0a6873d0742 0x217a035c10d015a 0x73c29d806b007a 0xdb402a89190306) (w 0x4b422284470c1e 0x20c0568033024e 0x26405e80ed0706 0x236313860a807b)) (q (w 0x17ac2da81db02f1 0xe401e80990106 0xf1c45940a5805e 0x20c05281830142) (w 0x1d2c22284c30166 0x20c031802f01da 0xc40138074814f 0x133406585230652))) (q (q (w 0x20c30081b50b6e 0xd3420a86ee8063 0x27439e829f029a 0x1d61c18127064e) (w 0x19e409782a10119 0x6f432080750b76 0x18040cd80530062 0x2940c181b10366)) (q (w 0x111422384c306da 0x29c00e8033025a 0x264030803d024e 0x3b41c18083017a) (w 0x9e2018c039005e 0xe5c0218201104e 0x1ac2ab403d821a 0x1542a98439007a)))) (q (q (q (w 0x2640308127096a 0xbc1c180ad0066 0xc42a881830072 0xb540dc403d8106) (w 0x60c23282090a22 0x1442021c0830a92 0x20c403e820904ce 0x10c01987bf003a)) (q (w 0x154401e85490aa6 0xc601c80830062 0x1ea01ec0990081 0xdb401e819b0c06) (w 0x2b4019812d088e 0xce041803f01da 0x20c2c881db0231 0x26401985851176))) (q (q (w 0xe401885450b22 0x17b2017c02f0106 0x40a018c2c1009a 0x116422d81870002) (w 0x8a410781a90852 0x643b867b0c66 0xc2019c5770a15 0x3da01cc123097a)) (q (w 0x48c03080310832 0x63c0b64031809a 0x1b4c01ec21d0e9e 0xfe04f802f0aea) (w 0xdd2020c1d710c9 0x112c46185190236 0x16d42d880410942 0xd7c01780470106))))) (q (q (q (q (w 0xebc2bc83748087 0xe5c01684d5101e 0x6f42ef85d90bae 0x4054815280a7) (w 0x6f42b285e30bde 0x5ca000c08300c6 0x128424c802d099e 0x18c02980010082)) (q (w 0x20c0de835f03ce 0xbc01f809f0086 0xb446181c28003 0x17ac02084a10896) (w 0x179412685b70bb6 0xbc023835f0002 0x22f2000c09f0106 0xb54303850d0aee))) (q (q (w 0x1bac48285bd105a 0x404184030a86 0xbc023809f007e 0x24c04880fa8003) (w 0x44c10e80990292 0xb601881a3096a 0x181c28881d50f9d 0x155c01583970a9e)) (q (w 0x15242a98551005a 0x4041802f008e 0x12000c001116e 0x242a002c07f0546) (w 0x1fbc000402d8636 0x2064057850c805f 0xbc0d685290aee 0x6000813b0806)))) (q (q (q (w 0x149a018c0f30d19 0x4ec00c40338066 0xfe10f816c8033 0x4201802f0ab1) (w 0x64c1e880fa8003 0x4c0648138805f 0x106000816300d2 0x14a4291847b0a1d)) (q (w 0x4a021c89b0412 0xd2029c00102c6 0x19c09a40558546 0x48c3ee805280c3) (w 0x19b2033c00102ca 0x4029804102be 0xe9c01c88148083 0x19c1af804101a2))) (q (q (w 0x1f0c00083030d96 0x1a40af81328073 0x19e3d980930083 0x4cc3cb83a90201) (w 0x14c033816702be 0x1ae000803900be 0x66c20182630b79 0x1f8c07d8101048a)) (q (w 0x14c03383f300d6 0x401c805f0106 0x31c020813880cf 0x401c805f00ce) (w 0x1bc406381328073 0x3fa020c00102be 0x9a021c6010086 0xec0104027865a)))))) (q (q (q (q (q (w 0x1f0c365831505ba 0x9c00481750fc2 0xe400080cf0272 0x9e0af80608043) (w 0x143402e846110f9 0x7d420188bd0b2e 0x1760cf83f28077 0xec01c80090042)) (q (w 0x5d40cd80270106 0x8600080390012 0x409c808b0555 0x196441183048077) (w 0x1a0c143847f0786 0x143410883230376 0x1bac48288bd0b7a 0x1c01d805d0806))) (q (q (w 0x68c06680270012 0x20c00080390042 0x4cc05d8052800f 0x26309815b022e) (w 0x2400340218002 0x65c49a40078002 0x71448987810dce 0x14c33680bf02c6)) (q (w 0x58435788810046 0x19b411080470002 0x8c0b0804700a6 0x2600086af1102) (w 0x1abc011811700a5 0x11c00080091102 0x1e5c09b81008013 0x10403880930de2)))) (q (q (q (w 0x4ec09981350046 0x240108001000e 0xedc14e80888043 0x19404080e5097a) (w 0x114025882f0bda 0x1a40068163009a 0x8409981350046 0x24003813b0002)) (q (w 0x1b4a000c00101c2 0x41f28623052a 0x161449185b4800f 0xec426c40098a92) (w 0x2428c400d901a 0x194448d867a8013 0x86206880b00c6 0x6f4011c0630cf5))) (q (q (w 0x164448c81048073 0xee01c824d0bea 0x154c2a887330aad 0x209400480210076) (w 0xee0aa80dc8043 0xac00e819d0042 0x51a010c0070106 0x404188c10146)) (q (w 0x1f2c17f85b08083 0x152428c87d10b76 0x176c03b85ea808b 0x18c08c85f50a46) (w 0x12e04180010216 0x10342ab80970e65 0x12c2a985510a9e 0x8401d802b008a))))) (q (q (q (q (w 0x1512010c083000e 0x1482015c5110412 0x10cc041820900aa 0x40a01dc4c30ca6) (w 0x7c422e81770006 0x22ac0d38433089a 0x245c0c188cd088a 0x16d4004824b040a)) (q (w 0x16cc2c285190f96 0x20c00085490ac2 0x57438a852e8007 0x246432840098b2e) (w 0xe4221847f0012 0x13c42d40099182 0x404180090496 0x14aa004c0030042))) (q (q (w 0x13d423f87150ba2 0x19340f781bb08de 0x67201cc5590106 0x60c01c80a301d2) (w 0x2428885450aa2 0xc04180210002 0xec0d5851e8013 0x6f42c840398412)) (q (w 0x110c23f803901fe 0x73404188c1088a 0x24010856f0002 0xc004802b0006) (w 0x16d404781088007 0xb418440098a32 0xa8c0f784750962 0xa6400488790306)))) (q (q (q (w 0x30c0ce88a9104a 0x12402c80dd01ea 0xe04180030276 0x9940d9819b0349) (w 0x40a181c102fe 0x5a4074402b8106 0x312016c0010322 0xb4c177814b01da)) (q (w 0x2a418588fd00de 0x16c402287d10d8e 0x14642d9810b005a 0x194c00085b70b6a) (w 0x1f2c2a48041088a 0xb601080030106 0x144283806f0095 0x80431086831136))) (q (q (w 0x110c1b6847f0056 0x20c0318041088e 0x62425a403b8002 0x12d2022c0e301aa) (w 0x40c881bf0346 0x155c20687328097 0x644022854f0096 0x42a985510106)) (q (w 0xf40df8850808b 0x80404b81470052 0x84016803b008a 0x442014c0010006) (w 0x55c03683550756 0x69401080bd06c2 0x406e88a90006 0x1b22001c0290276))))))))) (q (q (q (q (q (q (w 0x4d2010c00300f2 0x19b43bf806506a2 0x72014c6c902be 0xc04180290012) (w 0x2601085bb0b0a 0x53c00080c7028d 0x24010c10b0006 0x41c00840098002)) (q (w 0x26c2f4813d019e 0xba008c0e105ca 0x7bc0e3891500b6 0xa6070808303da) (w 0xb609480ab0ce5 0x1e401680390051 0x11fc241846f0d6e 0x1b4c00e86230086))) (q (q (w 0x72400880150c02 0x20c07080790f86 0x5600180010012 0xb4488864b0051) (w 0xc41280090c02 0xfb40c240298106 0x9c199800d005b 0x20c014815f0de2)) (q (w 0x4400e80e100da 0x3600180150002 0x57c01380d90265 0x1b40168070804f) (w 0x4ec00080e10666 0x3600a8003001a 0x4442187330b21 0x163c2ca80f50106)))) (q (q (q (w 0x54412800d0002 0x401080090006 0xc15380ac8007 0xe9417840098002) (w 0x172c3f488350976 0xb9400180470036 0x42ff832b0002 0x563fb8828801b)) (q (w 0x5200dc5eb0636 0x1cb416c87510da6 0x20c03185eb0036 0x6e02a8082802b) (w 0x10cc32984c3002a 0x5604188c3088a 0x10cc32984c30035 0x25400a84450a42))) (q (q (w 0x11c006819d003a 0x2c427a40158006 0xc00a855305aa 0x164406988fc802b) (w 0x542a285150b1e 0x11c006801d0106 0x21c0f640158006 0xc8c10686951266)) (q (w 0x10cc30785f10bde 0xb0c00f401b8ca6 0x21dc328831f0776 0x60c0ca88fd1042) (w 0x25422284c30036 0x7400480010106 0x11c006819d002a 0xfc441040098006))))) (q (q (q (q (w 0x50425984c90612 0x18c0c182a3002e 0x20c00485270a42 0x340ce801d0002) (w 0x2600a8003008e 0x20c00484270a21 0xc023800d003a 0x210c3e04009802a)) (q (w 0x151445d85150b1e 0x3400e80150012 0x2600180470106 0x882006c0010021) (w 0x400880b101c2 0x61401340118006 0x7a40a882210396 0x40b0804701c2))) (q (q (w 0x24008800d0006 0x2c448480ea8013 0xda006c0030012 0x3ac024800d0dce) (w 0xc004813b0062 0x36004813b0eca 0x43c049811f07b5 0x4ec07080710266)) (q (w 0xc0238009001a 0x183434b40038002 0x93447885eb08a6 0x80c1ac40098aa6) (w 0x21dc3288381034e 0x179400480b31156 0x16dc12685671232 0x2604180010aa6)))) (q (q (q (w 0xa0c006c13d0025 0x4001843f05ca 0x132421980348023 0x114c00b84450966) (w 0x20c3e585b50fa2 0x21da009c0b30002 0x6f4011820b10be 0x93c1298212802b)) (q (w 0xc06d86330cf6 0x35c0d28264802f 0xfc05b80c102de 0x4085800300e6) (w 0x7400985848037 0x228c24b40138022 0x15dc1a0808304e6 0x1804168401f8006))) (q (q (w 0x60c00185770106 0x7e04180b3003e 0x16250800507e9 0x6ec0ac8255002e) (w 0x163c27c86ff0a5e 0x15742c6859702ba 0xfbc0418013003e 0x7400380030aee)) (q (w 0x81c0be40078022 0x22bc0a081b7024a 0x13f4059818300ae 0x16cc2c285bb0b6a) (w 0x4600080830ac2 0x2cc04180150011 0xa9c00e80110d6e 0xc000840b04ce)))))) (q (q (q (q (w 0x15dc3644009800e 0x21400640118006 0x419f832f05ca 0x6ec019400d8006) (w 0x125c0c181050cfa 0x2cc0bd85770f7e 0x4e041800301b6 0x13e40ac80050301)) (q (w 0x22ec29782550aee 0x16342cb815d0b1e 0xc04180130aba 0x24008800d003a) (w 0x95407e4005800e 0x60c00187bf0cd6 0x1e04184f50376 0x1a004c0b50005))) (q (q (w 0xc004855903aa 0x142a285510a92 0x28c31986c8800b 0x5fc09f8121048a) (w 0xdb417b81b10336 0x43df8041088e 0x99c46880830c02 0xaa003c0050006)) (q (w 0x18c223836d0436 0x2604180030082 0x5fc100826b0cf1 0x153c09081fb1062) (w 0xc0c8800d01be 0x20c0de80250216 0x42a98557072e 0x6c00485490aa2)))) (q (q (q (w 0x600c8005000e 0x600080f90005 0x600081e30005 0x2c0004003851e) (w 0x1e1468000800b 0x2004c2970001 0xa2c000400b801e 0x170405980a0801b)) (q (w 0x13c41ed822d038e 0x10f407685d50806 0xc003800106ae 0x4c40c1800d0012) (w 0x10f42ea8403022a 0xc2a684910b8a 0x4003800b000a 0x1c00681670106))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h39 h40 h59 h61 h84 h90 h95 h103 h109 h112 h117 h123 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u111 := (R u127 (R u112 (R u109 Z2411 109) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have good : Claims4 f s2576113 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1394,(R (R Z3122 u123 123) u128 128),(R u1 Z8 1)⟩,⟨(R u1 Z420 1),(R u34 (R u1 Z1663 1) 34),Z3615,(R u1 Z420 1)⟩,⟨(R u109 Z653 109),Z2166,Z3905,(R u109 Z653 109)⟩,⟨Z934,(R Z2513 u53 53),(R Z4033 u87 87),Z934⟩⟩,⟨⟨(R u65 Z118 65),(R u84 Z1437 84),(R (R Z3227 u125 125) u128 128),(R u65 Z118 65)⟩,⟨(R (R Z511 u66 66) u90 90),Z1746,Z3688,(R (R Z511 u66 66) u90 90)⟩,⟨Z716,Z2231,(R Z3934 u115 115),Z716⟩,⟨(R Z1048 u53 53),(R u119 (R u117 Z2730 117) 119),Z4057,(R Z1048 u53 53)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1498 u125 125),Z3445,(R u1 Z212 1)⟩,⟨Z546,(R u117 (R u109 Z1898 109) 117),Z3784,Z546⟩,⟨Z780,(R u112 Z2268 112),Z3960,Z780⟩,⟨Z1197,(R u61 Z2917 61),Z4082,Z1197⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z1547 u86 86) u90 90),Z3536,(R u39 Z318 39)⟩,⟨Z604,(R u109 Z2096 109),Z3864,Z604⟩,⟨(R u112 Z813 112),(R u112 (R u109 Z2359 109) 112),Z3987,(R u112 Z813 112)⟩,⟨(R u18 Z1293 18),Z2978,Z4123,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1400,(R u61 (R (R Z3149 u45 45) u53 53) 61),(R u65 Z25 65)⟩,⟨(R u65 Z434 65),(R u98 (R u65 Z1689 65) 98),Z3619,(R u65 Z434 65)⟩,⟨Z658,(R (R Z2195 u47 47) u59 59),Z3915,Z658⟩,⟨(R u84 Z951 84),(R u34 (R u18 Z2560 18) 34),Z4037,(R u84 Z951 84)⟩⟩,⟨⟨(R u65 Z128 65),(R u61 Z1454 61),Z3321,(R u65 Z128 65)⟩,⟨Z519,Z1799,Z3706,Z519⟩,⟨(R Z745 u31 31),Z2253,Z3939,(R Z745 u31 31)⟩,⟨(R u18 Z1081 18),(R u119 (R u117 Z2742 117) 119),Z4063,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1504,Z3465,(R u65 Z232 65)⟩,⟨Z551,(R u98 Z1948 98),Z3792,Z551⟩,⟨Z788,(R u109 Z2309 109),Z3966,Z788⟩,⟨Z1236,(R u61 Z2931 61),(R Z4096 u120 120),Z1236⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z1617,Z3543,(R (R Z349 u87 87) u103 103)⟩,⟨Z616,Z2106,Z3872,Z616⟩,⟨(R u112 Z819 112),(R u112 Z2367 112),Z4011,(R u112 Z819 112)⟩,⟨Z1355,(R (R Z3015 u90 90) u114 114),Z4151,Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1413,Z3195,(R u65 Z32 65)⟩,⟨(R u65 Z446 65),(R u34 (R Z1729 u2 2) 34),Z3639,(R u65 Z446 65)⟩,⟨(R u109 Z664 109),(R Z2218 u111 111),Z3919,(R u109 Z664 109)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z2619 u55 55) u59 59),(R Z4046 u120 120),(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨Z172,(R u61 Z1467 61),Z3328,Z172⟩,⟨Z530,(R u98 Z1839 98),Z3722,Z530⟩,⟨(R (R Z750 u31 31) u47 47),Z2257,Z3945,(R (R Z750 u31 31) u47 47)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2767,Z4068,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),Z1514,Z3491,(R u65 Z239 65)⟩,⟨Z557,(R u40 (R u39 Z2014 39) 40),Z3829,Z557⟩,⟨Z804,(R (R u109 Z2324 109) u111 111),(R Z3975 u115 115),Z804⟩,⟨Z1273,Z2948,Z4100,Z1273⟩⟩,⟨⟨Z400,(R (R Z1631 u31 31) u64 64),Z3575,Z400⟩,⟨Z620,(R u98 Z2145 98),Z3895,Z620⟩,⟨(R u112 Z823 112),(R u112 Z2371 112),(R Z4020 u87 87),(R u112 Z823 112)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3091,(R Z4157 u115 115),(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1427,Z3223,(R u1 Z100 1)⟩,⟨(R u65 Z452 65),(R u98 Z1735 98),Z3680,(R u65 Z452 65)⟩,⟨Z700,(R (R Z2222 u111 111) u123 123),Z3925,Z700⟩,⟨(R u84 (R u82 Z1011 82) 84),(R Z2673 u20 20),Z4050,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u84 Z187 84),Z1490,Z3339,(R u84 Z187 84)⟩,⟨Z542,(R (R Z1877 u45 45) u53 53),Z3765,Z542⟩,⟨(R (R Z776 u95 95) u111 111),(R u112 Z2262 112),Z3950,(R (R Z776 u95 95) u111 111)⟩,⟨Z1186,(R u40 Z2871 40),Z4076,Z1186⟩⟩,⟨⟨(R u39 Z309 39),Z1529,Z3498,(R u39 Z309 39)⟩,⟨Z562,Z2064,Z3854,Z562⟩,⟨Z808,Z2329,Z3980,Z808⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z2963 u125 125),(R Z4118 u115 115),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R Z405 u104 104),(R (R Z1655 u95 95) u128 128),Z3582,(R Z405 u104 104)⟩,⟨Z647,(R u98 Z2157 98),Z3901,Z647⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),(R (R Z4028 u87 87) u115 115),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z3096 u59 59) u64 64),Z4165,(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1395,(R u63 (R u61 Z3125 61) 63),(R u1 Z12 1)⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1666 1) 34),Z3616,(R u1 Z421 1)⟩,⟨(R u109 Z654 109),Z2170,Z3907,(R u109 Z654 109)⟩,⟨Z935,(R (R (R Z2538 u81 81) u114 114) u115 115),Z4034,Z935⟩⟩,⟨⟨(R u65 Z125 65),(R u84 Z1438 84),Z3317,(R u65 Z125 65)⟩,⟨Z512,(R u39 Z1763 39),Z3697,Z512⟩,⟨Z719,Z2233,(R Z3936 u120 120),Z719⟩,⟨(R u117 Z1069 117),(R u117 Z2736 117),(R Z4059 u115 115),(R u117 Z1069 117)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1499 u95 95) u125 125),Z3460,(R u1 Z213 1)⟩,⟨Z547,(R u40 (R u34 Z1906 34) 40),Z3787,Z547⟩,⟨Z782,Z2269,(R Z3963 u87 87),Z782⟩,⟨Z1202,(R u61 Z2918 61),(R Z4091 u115 115),Z1202⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z1551 u86 86) u90 90),Z3539,(R u39 Z320 39)⟩,⟨Z612,(R u109 Z2097 109),Z3866,Z612⟩,⟨Z814,(R u109 Z2361 109),Z3995,Z814⟩,⟨(R u18 Z1297 18),Z2990,(R Z4141 u115 115),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1401,Z3177,(R u65 Z27 65)⟩,⟨(R u65 Z440 65),(R u98 (R u65 Z1692 65) 98),Z3620,(R u65 Z440 65)⟩,⟨(R u109 Z659 109),(R (R Z2196 u47 47) u59 59),Z3916,(R u109 Z659 109)⟩,⟨(R u84 (R u82 Z997 82) 84),(R u34 (R u18 Z2561 18) 34),Z4039,(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨(R u65 Z129 65),(R u61 Z1456 61),Z3324,(R u65 Z129 65)⟩,⟨Z522,(R u34 Z1813 34),Z3716,Z522⟩,⟨(R (R Z747 u31 31) u47 47),(R u112 Z2254 112),Z3940,(R (R Z747 u31 31) u47 47)⟩,⟨(R u18 Z1082 18),(R u117 Z2745 117),Z4064,(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1510,Z3467,(R u65 Z233 65)⟩,⟨Z554,(R u98 Z1950 98),Z3799,Z554⟩,⟨Z789,(R u109 Z2311 109),Z3967,Z789⟩,⟨Z1247,Z2932,Z4097,Z1247⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R (R Z1628 u31 31) u64 64),Z3559,(R (R Z352 u87 87) u103 103)⟩,⟨Z617,(R u109 Z2109 109),Z3874,Z617⟩,⟨Z820,(R u112 Z2368 112),(R Z4017 u87 87),Z820⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z3016 u90 90) u114 114),(R (R Z4154 u115 115) u120 120),(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z1418 u20 20),(R Z3203 u64 64),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u65 Z447 65),(R u98 Z1730 98),Z3661,(R u65 Z447 65)⟩,⟨Z665,(R (R Z2219 u111 111) u123 123),(R Z3922 u87 87),Z665⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R Z2620 u55 55) u59 59),Z4047,(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨Z174,Z1478,Z3333,Z174⟩,⟨Z531,(R u98 Z1840 98),Z3724,Z531⟩,⟨(R (R Z773 u95 95) u111 111),Z2258,Z3946,(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2768,Z4071,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1515,Z3493,(R (R Z298 u66 66) u86 86)⟩,⟨Z558,(R u40 (R u39 Z2017 39) 40),Z3830,Z558⟩,⟨Z805,(R (R (R u109 Z2325 109) u111 111) u125 125),(R Z3977 u120 120),Z805⟩,⟨Z1274,(R (R Z2959 u123 123) u125 125),Z4101,Z1274⟩⟩,⟨⟨(R Z401 u104 104),Z1643,Z3577,(R Z401 u104 104)⟩,⟨Z621,(R u98 Z2148 98),Z3896,Z621⟩,⟨(R u18 (R u1 Z833 1) 18),(R u112 Z2474 112),(R Z4021 u87 87),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1369,(R (R Z3092 u59 59) u64 64),(R Z4162 u120 120),Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u84 Z1428 84),(R (R Z3224 u125 125) u128 128),(R u1 Z102 1)⟩,⟨Z455,(R u98 Z1736 98),Z3683,Z455⟩,⟨Z703,Z2223,Z3926,Z703⟩,⟨Z1023,(R u84 Z2693 84),Z4051,Z1023⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1495 u95 95) u125 125),Z3352,(R u1 Z205 1)⟩,⟨Z543,(R u117 (R u109 Z1886 109) 117),Z3771,Z543⟩,⟨Z777,Z2265,(R Z3955 u115 115),Z777⟩,⟨Z1190,(R u40 Z2878 40),Z4077,Z1190⟩⟩,⟨⟨(R u39 Z310 39),Z1530,Z3517,(R u39 Z310 39)⟩,⟨Z565,(R Z2089 u45 45),Z3858,Z565⟩,⟨(R u112 Z810 112),(R u112 (R u109 Z2356 109) 112),(R Z3981 u87 87),(R u112 Z810 112)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z2964 u123 123) u125 125),(R Z4120 u120 120),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z406,(R (R Z1656 u95 95) u128 128),Z3602,Z406⟩,⟨(R u109 Z648 109),(R u98 Z2158 98),Z3902,(R u109 Z648 109)⟩,⟨(R u18 Z894 18),(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),(R (R Z4030 u87 87) u120 120),(R u18 Z894 18)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z3118 u123 123) u128 128),Z4166,(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1397,(R u63 (R u61 Z3128 61) 63),(R (R u1 Z18 1) u2 2)⟩,⟨(R u1 Z423 1),(R u34 (R u1 Z1668 1) 34),Z3617,(R u1 Z423 1)⟩,⟨Z656,(R (R Z2191 u47 47) u59 59),(R Z3912 u115 115),Z656⟩,⟨Z937,(R u34 (R u18 Z2551 18) 34),Z4035,Z937⟩⟩,⟨⟨(R u65 Z126 65),(R u84 Z1440 84),Z3318,(R u65 Z126 65)⟩,⟨Z513,Z1781,Z3703,Z513⟩,⟨Z724,(R u112 Z2250 112),Z3937,Z724⟩,⟨(R (R (R Z1070 u81 81) u86 86) u87 87),(R u119 (R u117 Z2738 117) 119),(R Z4061 u120 120),(R (R (R Z1070 u81 81) u86 86) u87 87)⟩⟩,⟨⟨(R u65 Z221 65),Z1500,Z3463,(R u65 Z221 65)⟩,⟨Z548,(R u98 Z1936 98),Z3789,Z548⟩,⟨Z783,Z2273,Z3964,Z783⟩,⟨(R u84 Z1225 84),(R u61 Z2919 61),(R Z4092 u115 115),(R u84 Z1225 84)⟩⟩,⟨⟨Z328,(R (R Z1552 u86 86) u90 90),Z3540,Z328⟩,⟨Z613,(R u109 Z2102 109),Z3868,Z613⟩,⟨(R u112 Z816 112),(R u109 Z2363 109),(R Z4005 u115 115),(R u112 Z816 112)⟩,⟨(R u18 Z1299 18),Z2992,(R Z4145 u120 120),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1404,(R u61 Z3182 61),(R u65 Z28 65)⟩,⟨(R u65 Z441 65),(R u98 (R u65 Z1694 65) 98),Z3632,(R u65 Z441 65)⟩,⟨(R u109 Z660 109),Z2200,Z3917,(R u109 Z660 109)⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R Z2615 u55 55) u59 59),Z4042,(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨(R u65 Z130 65),(R u61 Z1457 61),Z3325,(R u65 Z130 65)⟩,⟨Z524,(R u98 Z1827 98),Z3719,Z524⟩,⟨(R (R Z748 u31 31) u47 47),(R u112 Z2255 112),(R Z3943 u87 87),(R (R Z748 u31 31) u47 47)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R u117 Z2751 117) u125 125),Z4065,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),Z1512,Z3488,(R u65 Z237 65)⟩,⟨Z555,(R Z1955 u104 104),Z3823,Z555⟩,⟨Z791,(R u109 Z2320 109),Z3968,Z791⟩,⟨Z1251,Z2946,Z4098,Z1251⟩⟩,⟨⟨Z353,(R (R Z1629 u31 31) u64 64),Z3560,Z353⟩,⟨Z618,Z2114,Z3875,Z618⟩,⟨(R u112 Z821 112),(R u112 Z2369 112),(R Z4018 u87 87),(R u112 Z821 112)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z3017 u90 90) u114 114),(R Z4155 u115 115),(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u84 Z1425 84),Z3221,(R u1 Z89 1)⟩,⟨(R u65 Z449 65),(R u98 Z1731 98),Z3665,(R u65 Z449 65)⟩,⟨Z671,(R Z2220 u123 123),Z3923,Z671⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2647,Z4048,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨(R u84 Z184 84),Z1479,Z3335,(R u84 Z184 84)⟩,⟨Z539,(R Z1850 u104 104),Z3756,Z539⟩,⟨(R (R Z774 u95 95) u111 111),Z2259,Z3947,(R (R Z774 u95 95) u111 111)⟩,⟨Z1182,(R u117 Z2787 117),(R Z4073 u115 115),Z1182⟩⟩,⟨⟨Z300,Z1516,Z3495,Z300⟩,⟨Z559,(R u40 (R u39 Z2021 39) 40),Z3832,Z559⟩,⟨Z806,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3978,Z806⟩,⟨Z1277,(R (R Z2960 u123 123) u125 125),Z4102,Z1277⟩⟩,⟨⟨(R Z402 u104 104),Z1644,Z3578,(R Z402 u104 104)⟩,⟨(R Z643 u45 45),(R u98 Z2151 98),Z3897,(R Z643 u45 45)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),(R Z4023 u87 87),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1370,(R (R Z3093 u59 59) u64 64),(R Z4163 u120 120),Z1370⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u84 Z1429 84),(R (R Z3225 u125 125) u128 128),(R u1 Z103 1)⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 Z1739 98),Z3684,(R (R Z509 u66 66) u90 90)⟩,⟨Z705,Z2226,Z3927,Z705⟩,⟨Z1025,(R u119 (R u117 Z2727 117) 119),Z4052,Z1025⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1496 u95 95) u125 125),Z3395,(R u1 Z206 1)⟩,⟨Z544,(R u109 Z1887 109),Z3773,Z544⟩,⟨Z778,(R u112 Z2266 112),(R Z3957 u120 120),Z778⟩,⟨Z1191,(R (R Z2881 u55 55) u64 64),Z4078,Z1191⟩⟩,⟨⟨(R u39 Z315 39),Z1536,Z3521,(R u39 Z315 39)⟩,⟨Z588,(R u109 Z2091 109),Z3860,Z588⟩,⟨Z811,(R u112 (R u109 Z2357 109) 112),Z3983,Z811⟩,⟨(R (R Z1286 u81 81) u90 90),Z2965,Z4121,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1657 u95 95) u128 128),Z3613,(R u1 Z411 1)⟩,⟨(R u109 Z651 109),(R u98 Z2160 98),Z3903,(R u109 Z651 109)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R (R u112 (R Z2487 u104 104) 112) u128 128),(R Z4031 u87 87),(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3119 u123 123) u128 128),Z4167,(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1398,(R u63 (R u61 Z3137 61) 63),(R u65 Z24 65)⟩,⟨(R u1 Z426 1),(R u34 (R u1 Z1669 1) 34),Z3618,(R u1 Z426 1)⟩,⟨(R u109 Z657 109),(R (R Z2193 u47 47) u59 59),(R Z3914 u120 120),(R u109 Z657 109)⟩,⟨(R Z941 u20 20),(R u34 (R u18 Z2557 18) 34),Z4036,(R Z941 u20 20)⟩⟩,⟨⟨(R u65 Z127 65),Z1447,Z3319,(R u65 Z127 65)⟩,⟨Z518,(R (R Z1795 u103 103) u115 115),Z3704,Z518⟩,⟨Z735,Z2252,Z3938,Z735⟩,⟨(R u18 Z1077 18),(R u119 (R u117 Z2739 117) 119),Z4062,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1503,Z3464,(R u65 Z231 65)⟩,⟨Z550,(R u98 Z1937 98),Z3791,Z550⟩,⟨Z785,(R u109 Z2307 109),Z3965,Z785⟩,⟨Z1235,(R u61 Z2930 61),(R Z4095 u120 120),Z1235⟩⟩,⟨⟨Z331,Z1606,Z3542,Z331⟩,⟨Z615,(R u109 Z2103 109),Z3870,Z615⟩,⟨(R u112 Z818 112),(R u109 Z2365 109),(R Z4009 u120 120),(R u112 Z818 112)⟩,⟨Z1341,Z3003,Z4147,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1407,(R u61 Z3184 61),(R u65 Z30 65)⟩,⟨(R u65 Z443 65),(R u98 (R u65 Z1695 65) 98),Z3637,(R u65 Z443 65)⟩,⟨(R u109 Z663 109),(R (R Z2217 u111 111) u123 123),Z3918,(R u109 Z663 109)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z2616 u55 55) u59 59),(R Z4044 u115 115),(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),(R u61 Z1465 61),Z3327,(R (R Z165 u2 2) u20 20)⟩,⟨Z529,(R u98 Z1828 98),Z3721,Z529⟩,⟨(R (R Z749 u31 31) u47 47),(R u112 Z2256 112),Z3944,(R (R Z749 u31 31) u47 47)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2753,Z4066,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),Z1513,Z3489,(R u65 Z238 65)⟩,⟨Z556,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3826,Z556⟩,⟨Z794,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3970,Z794⟩,⟨Z1260,Z2947,Z4099,Z1260⟩⟩,⟨⟨Z374,(R (R Z1630 u31 31) u64 64),Z3572,Z374⟩,⟨Z619,(R u34 Z2119 34),Z3881,Z619⟩,⟨(R u112 Z822 112),(R u112 Z2370 112),(R Z4019 u87 87),(R u112 Z822 112)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3071,(R Z4156 u115 115),(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1426,Z3222,(R u1 Z99 1)⟩,⟨(R u65 Z450 65),(R u98 Z1732 98),Z3670,(R u65 Z450 65)⟩,⟨Z677,(R (R Z2221 u111 111) u123 123),Z3924,Z677⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2652,Z4049,(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨(R u84 Z186 84),Z1481,Z3337,(R u84 Z186 84)⟩,⟨Z541,Z1852,Z3763,Z541⟩,⟨(R (R Z775 u95 95) u111 111),(R u112 Z2261 112),Z3948,(R (R Z775 u95 95) u111 111)⟩,⟨Z1185,(R (R (R Z2805 u86 86) u114 114) u120 120),(R Z4075 u120 120),Z1185⟩⟩,⟨⟨Z308,Z1525,Z3496,Z308⟩,⟨Z560,(R u40 Z2030 40),Z3848,Z560⟩,⟨(R u112 Z807 112),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3979,(R u112 Z807 112)⟩,⟨Z1280,(R (R Z2961 u123 123) u125 125),Z4116,Z1280⟩⟩,⟨⟨(R Z404 u104 104),(R (R Z1654 u95 95) u128 128),Z3579,(R Z404 u104 104)⟩,⟨Z645,(R u98 Z2154 98),(R Z3900 u87 87),Z645⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R u112 (R Z2484 u111 111) 112) u128 128),(R Z4026 u87 87),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1381,(R (R Z3094 u59 59) u64 64),(R Z4164 u120 120),Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1430,(R (R Z3226 u125 125) u128 128),(R u65 Z116 65)⟩,⟨(R (R Z510 u66 66) u90 90),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3686,(R (R Z510 u66 66) u90 90)⟩,⟨Z709,Z2227,Z3929,Z709⟩,⟨Z1037,(R u119 (R u117 Z2729 117) 119),Z4054,Z1037⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1497 u95 95) u125 125),Z3439,(R u1 Z211 1)⟩,⟨Z545,(R u117 Z1888 117),Z3774,Z545⟩,⟨Z779,(R u112 Z2267 112),Z3958,Z779⟩,⟨Z1192,Z2912,Z4081,Z1192⟩⟩,⟨⟨Z317,Z1542,Z3524,Z317⟩,⟨Z590,Z2093,Z3861,Z590⟩,⟨(R u112 Z812 112),(R u112 (R u109 Z2358 109) 112),Z3985,(R u112 Z812 112)⟩,⟨(R u18 Z1290 18),Z2977,Z4122,(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z417 1),Z1659,Z3614,(R u1 Z417 1)⟩,⟨Z652,(R u98 Z2161 98),Z3904,Z652⟩,⟨Z917,Z2488,(R Z4032 u87 87),Z917⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z3120 u123 123) u128 128),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
