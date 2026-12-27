import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 1523875) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 819747502366670982) (lf 63228026216531) (lf 139104664576181)) (node (node (lf 5301723143) (lf 126458199326806) (lf 5301723143) (lf 5301723143)) (lf 97318323159184) (lf 5973286937) (lf 3490079)) (node (lf 84023517546404981246148614) (lf 846779546229620890) (lf 6375989279) (lf 3211609)) (node (lf 6936696433977169445004) (lf 7047028807) (lf 130307900334283) (lf 85771570872336))) (node (node (node (lf 13355786375) (lf 16241680498) (lf 13355786375) (lf 13355786375)) (lf 1400875) (lf 1089990970954121427) (lf 16712106216)) (node (node (lf 88520417992841) (lf 16242221170) (lf 88520417992841) (lf 88520417992841)) (lf 8929061901273753084066) (lf 51133398278219) (lf 3457327)) (node (lf 7895918115861830975622) (lf 851282596235411612) (lf 1876195) (lf 3342691)) (node (lf 10671546511) (lf 58829979607051) (lf 13429788191944845393964) (lf 86871619387416))) (node (node (node (lf 1138699) (lf 138550679928886) (lf 1138699) (lf 1138699)) (lf 7315267629) (lf 16443449557) (lf 139104597410012)) (node (node (lf 14161191059) (lf 138554706460786) (lf 14161191059) (lf 14161191059)) (lf 16443154581) (lf 990912328639266970) (lf 3350935)) (node (lf 50029859676187) (lf 696397) (lf 1044962122311188646) (lf 3309933)) (node (lf 88521290514576) (lf 7315628109) (lf 132506990739632) (lf 86871887822876))) (node (node (node (lf 7453250302387237781643) (lf 15435874371) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 2886000655) (lf 118211661586583) (lf 3482023)) (node (lf 117108525703317) (lf 8120623145) (lf 121510733455517) (lf 3342663)) (node (lf 120409073901723) (lf 127007486189767) (lf 136904835915945) (lf 3375481)) (node (lf 1482921) (lf 647241) (lf 134156727763122) (lf 100066161770526)))) (node (node (node (node (lf 1204363) (lf 14362001443) (lf 1204363) (lf 1204363)) (lf 335911) (lf 102158438002440724053245970) (lf 136905641074869)) (node (node (lf 113809185431691) (lf 136353804124246) (lf 113809185431691) (lf 113809185431691)) (lf 63225475784723) (lf 119311441764505) (lf 3227941)) (node (lf 87421443301511) (lf 4094009373) (lf 761889) (lf 3490139)) (node (lf 8117414155484147122316) (lf 14564270279) (lf 129758144512170) (lf 100065222246416))) (node (node (node (lf 11208417415) (lf 16912769148) (lf 11208417415) (lf 11208417415)) (lf 102815948431499) (lf 1744981) (lf 136905574121688)) (node (node (lf 792713258540826760) (lf 131956831289446) (lf 792713258540826760) (lf 792713258540826760)) (lf 434227) (lf 12765570287955625001034) (lf 3277107)) (node (lf 84122774184073) (lf 1499295) (lf 1892455) (lf 3506535)) (node (lf 2214846493) (lf 120410416439435) (lf 139104127639725) (lf 12483493912))) (node (node (node (lf 2885902347) (lf 14631256154) (lf 2885902347) (lf 2885902347)) (lf 12684992683) (lf 16443416725) (lf 1139544861982818492)) (node (lf 12013756563) (lf 3691405335) (lf 6241869901) (lf 3506497)) (node (lf 10404368996933625331722) (lf 1876181) (lf 66528037642343) (lf 3408241)) (node (lf 417827) (lf 5302181903) (lf 1990771) (lf 113260167282716))) (node (node (node (lf 95118293049483) (lf 16912449603) (lf 95118293049483) (lf 95118293049483)) (lf 166029074677774) (lf 118761685827734) (lf 3178765)) (node (lf 17044108140563) (lf 335897) (lf 121510666338460) (lf 3457359)) (node (lf 8043618171440365453450) (lf 127007083520135) (lf 136904835670185) (lf 3219847)) (node (lf 1876149) (lf 7583948817) (lf 68727597867123) (lf 117658348077086)))) (node (node (node (node (lf 1105927) (lf 1876003) (lf 1105927) (lf 1105927)) (lf 860201) (lf 118211795902611) (lf 9298262528114529304756)) (node (node (lf 113810124955787) (lf 128657491050586) (lf 113810124955787) (lf 113810124955787)) (lf 133602945179827) (lf 136903762026649) (lf 3162407)) (node (lf 118207768879239) (lf 11658900734476825231388) (lf 63229100089443) (lf 3375457)) (node (lf 17044242358287) (lf 14564270217) (lf 68727060930667) (lf 119856431841296))) (node (node (node (lf 84122371432583) (lf 117659958689846) (lf 84122371432583) (lf 84122371432583)) (lf 837764100167843978) (lf 7852466261) (lf 1711436585663037532)) (node (node (lf 1204243) (lf 131957099724906) (lf 1204243) (lf 1204243)) (lf 434197) (lf 121510733439179) (lf 3424567)) (node (lf 7969714099905612644488) (lf 401441) (lf 1612345848116297798) (lf 3309929)) (node (lf 270367) (lf 128656686538890) (lf 1135039063399366828) (lf 119856968712216))) (node (node (node (lf 11476770955) (lf 16107651184) (lf 11476770955) (lf 11476770955)) (lf 15906250925) (lf 48934106587159) (lf 3187075)) (node (lf 46732801187861) (lf 12282388631) (lf 68725718605853) (lf 3195205)) (node (lf 120407194837147) (lf 56630687899719) (lf 66528037642281) (lf 3539313)) (node (lf 1466531) (lf 13893189830) (lf 1666395641519816754) (lf 126454307012636))) (node (node (node (lf 1140973575) (lf 126457662455886) (lf 1140973575) (lf 1140973575)) (lf 401425) (lf 66526426882133) (lf 3244315)) (node (lf 47832447000599) (lf 12685107379) (lf 778327) (lf 3260753)) (node (lf 85837127663781805736230924) (lf 127008023044231) (lf 1925227) (lf 3359103)) (node (lf 6912548903) (lf 598033) (lf 68727597867061) (lf 128653464518686)))) (node (node (node (node (lf 2617434119) (lf 15704809578) (lf 2617434119) (lf 2617434119)) (lf 11879653513) (lf 133605361377491) (lf 8121131097)) (node (node (lf 927828394254614662) (lf 138553095848026) (lf 927828394254614662) (lf 927828394254614662)) (lf 133603213631667) (lf 1117012018962530456) (lf 3309867)) (node (lf 118208171532423) (lf 139100906021037) (lf 133606435250403) (lf 3514795)) (node (lf 10551960965571011592206) (lf 50033081294923) (lf 68726792478765) (lf 131951059927056))) (node (node (node (lf 110511187435657) (lf 128655075131446) (lf 110511187435657) (lf 110511187435657)) (lf 4094009387) (lf 14832804051) (lf 139104664527069)) (node (node (lf 3422773267) (lf 133057014022256) (lf 3422773267) (lf 3422773267)) (lf 12148170901) (lf 120960977617098) (lf 3211577)) (node (lf 972865490711117960) (lf 680003) (lf 128108608643271) (lf 3457387)) (node (lf 88521357631633) (lf 7315497035) (lf 7584194609) (lf 131951596797976))) (node (node (node (lf 13624270987) (lf 13825065027) (lf 13624270987) (lf 13624270987)) (lf 8707709976289488486540) (lf 12617996333166656798742) (lf 3293443)) (node (lf 117108257235091) (lf 8120623157) (lf 6241755165) (lf 3342661)) (node (lf 120407060603019) (lf 56630687883271) (lf 136905372803303) (lf 3277173)) (node (lf 1384611) (lf 13893157006) (lf 134706483585203) (lf 136349911810076))) (node (node (node (lf 43432789794827) (lf 136353267253326) (lf 43432789794827) (lf 43432789794827)) (lf 7583703085) (lf 66526426882073) (lf 3359007)) (node (lf 30238650327047) (lf 12550824107) (lf 6376087631) (lf 3359063)) (node (lf 121506572230797) (lf 1035945575462789254) (lf 1630362445917470794) (lf 3473791)) (node (lf 100616656707719) (lf 50033618231379) (lf 139104933028083) (lf 138549069316126))))) (node (node (node (node (node (lf 1138823) (lf 1335363) (lf 1138823) (lf 1138823)) (lf 1035927981128999074) (lf 50033618214931) (lf 134706483601589)) (node (node (lf 5301854223) (lf 128657222615126) (lf 5301854223) (lf 5301854223)) (lf 131953275011240) (lf 8120901657) (lf 3522847)) (node (lf 87421443301523) (lf 1548349) (lf 778329) (lf 3359067)) (node (lf 8117288054694580748428) (lf 729161) (lf 130307900137643) (lf 86871082516496))) (node (node (node (lf 10134610055) (lf 16643981347) (lf 10134610055) (lf 10134610055)) (lf 7181017131) (lf 981902380739747986) (lf 16712106200)) (node (node (lf 97316511015049) (lf 16644874360) (lf 97316511015049) (lf 97316511015049)) (lf 8929043885775664726162) (lf 51133398278171) (lf 3506479)) (node (lf 7896026205551422750854) (lf 1135011022429913260) (lf 1908965) (lf 3359079)) (node (lf 720663361889681550) (lf 99739700883462732043010058) (lf 13429788193594314162220) (lf 10200834072))) (node (node (node (lf 1812062219) (lf 1523779) (lf 1812062219) (lf 1812062219)) (lf 7315365933) (lf 14564368533) (lf 139104597409980)) (node (node (lf 10403111059) (lf 138555109113976) (lf 10403111059) (lf 10403111059)) (lf 1098981675319574676) (lf 120410617757850) (lf 3375425)) (node (lf 50029859659795) (lf 1459212463857270850) (lf 127558852591782) (lf 3342701)) (node (lf 1335331) (lf 1695823) (lf 16175169712) (lf 10940022812))) (node (node (node (lf 9887797121270329483274) (lf 15704342595) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 166029477363750) (lf 118761685926086) (lf 3514795)) (node (lf 954862087250813074) (lf 8120623129) (lf 139103053766813) (lf 3162443)) (node (lf 120409073868947) (lf 113812943986823) (lf 136905372803273) (lf 3424633)) (node (lf 1876137) (lf 7583948873) (lf 1099011914909499570) (lf 12483543070)))) (node (node (node (node (lf 1335435) (lf 14362632278) (lf 1335435) (lf 1335435)) (lf 7046766631) (lf 102158438020455122562727954) (lf 139104664330421)) (node (node (lf 87420906365063) (lf 138552827412566) (lf 87420906365063) (lf 87420906365063)) (lf 63225610002451) (lf 136903762043081) (lf 3260709)) (node (lf 100615985504407) (lf 8389107757) (lf 729121) (lf 3539291)) (node (lf 8117414157133615890572) (lf 15638012103) (lf 129758144315562) (lf 12483428368))) (node (node (node (lf 13355901063) (lf 12483739702) (lf 13355901063) (lf 13355901063)) (lf 129205167038635) (lf 5973385299) (lf 2072701)) (node (node (lf 792721505079378060) (lf 133056342933606) (lf 792721505079378060) (lf 792721505079378060)) (lf 4094074931) (lf 12765570287955625000986) (lf 3309875)) (node (lf 119307280490633) (lf 12483739806) (lf 57731273482279) (lf 3539303)) (node (lf 2214846489) (lf 129206509461643) (lf 139104396091565) (lf 10201096216))) (node (node (node (lf 5033385995) (lf 1876154) (lf 5033385995) (lf 5033385995)) (lf 11611234445) (lf 9003002018649834406036) (lf 1139544861982818492)) (node (lf 14161240211) (lf 3691307031) (lf 8389369947) (lf 3522881)) (node (lf 87421711769747) (lf 15302557896) (lf 62129454243913) (lf 3457393)) (node (lf 811043) (lf 43435743043599) (lf 64329148555347) (lf 117658213859356))) (node (node (node (lf 95118293082253) (lf 117661569302606) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 118211594469526) (lf 3211535)) (node (lf 17044108140551) (lf 991273) (lf 138553297944732) (lf 3490127)) (node (lf 1286173) (lf 127008023109831) (lf 8855486620552901755048) (lf 3375485)) (node (lf 1026919682631073954) (lf 925773) (lf 68727329415253) (lf 119857371365406)))) (node (node (node (node (lf 1543626759) (lf 1876131) (lf 1543626759) (lf 1543626759)) (lf 11879653543) (lf 133605361361107) (lf 9298276040562678857908)) (node (node (lf 113810124955783) (lf 131956025983066) (lf 113810124955783) (lf 113810124955783)) (lf 102816485367955) (lf 136903761928345) (lf 3309863)) (node (lf 118209782161559) (lf 103916399665309) (lf 13060772241828601151522) (lf 3408225)) (node (lf 10551960966121102983190) (lf 15638012041) (lf 62129722712141) (lf 15369109520))) (node (node (node (lf 92919001325703) (lf 119858981978166) (lf 92919001325703) (lf 92919001325703)) (lf 1053936882281627786) (lf 5973385237) (lf 1711436585663037500)) (node (node (lf 1812127763) (lf 133056611369066) (lf 1812127763) (lf 1812127763)) (lf 958517) (lf 121510733439131) (lf 3473719)) (node (lf 972865490711134356) (lf 175925887369248) (lf 1612345848116297766) (lf 3342697)) (node (lf 270365) (lf 128657491845258) (lf 1974385) (lf 15369175064))) (node (node (node (lf 13624254603) (lf 16241868914) (lf 13624254603) (lf 13624254603)) (lf 12684992653) (lf 47834326425623) (lf 3195139)) (node (lf 10182981059645284720658) (lf 12282290327) (lf 8389369941) (lf 3227973)) (node (lf 102814874558611) (lf 56630687948871) (lf 13282160193960348811304) (lf 3391859)) (node (lf 1859747) (lf 113813011087502) (lf 1666395641519685682) (lf 128653330300956))) (node (node (node (lf 2080514063) (lf 128656685744206) (lf 2080514063) (lf 2080514063)) (lf 925745) (lf 5973401673) (lf 3326235)) (node (lf 30238650327059) (lf 12685107371) (lf 778319) (lf 3162451)) (node (lf 121506840682651) (lf 1035945575865450695) (lf 59930565173323) (lf 3383707)) (node (lf 6912663591) (lf 925713) (lf 13724918087124272185396) (lf 131951999451166)))) (node (node (node (node (lf 4764917767) (lf 16107044899) (lf 4764917767) (lf 4764917767)) (lf 15637815465) (lf 120410953375891) (lf 8121032793)) (node (node (lf 1187857) (lf 15436914790) (lf 1187857) (lf 1187857)) (lf 133602945163411) (lf 1117012018962432152) (lf 3326251)) (node (lf 118209782210711) (lf 139100906021021) (lf 1053968771944571042) (lf 3539297)) (node (lf 10805829787) (lf 58829979639883) (lf 68727060930637) (lf 133050571571216))) (node (node (node (lf 110512261177481) (lf 131953610063926) (lf 110512261177481) (lf 110512261177481)) (lf 7315234859) (lf 16443416787) (lf 139104664527037)) (node (node (lf 5570256915) (lf 136355548954736) (lf 5570256915) (lf 5570256915)) (lf 16443154611) (lf 990912328639266970) (lf 3309881)) (node (lf 1269787) (lf 811075) (lf 127558852821190) (lf 3539307)) (node (lf 88521357598865) (lf 761933) (lf 1657386792527921200) (lf 133051108442136))) (node (node (node (lf 11476885643) (lf 14362001475) (lf 11476885643) (lf 11476885643)) (lf 3288686631) (lf 12617996332616565440534) (lf 3326211)) (node (lf 99516339626131) (lf 450601) (lf 8389369885) (lf 3162439)) (node (lf 120409073885339) (lf 98530627489893313900199942) (lf 132506789404873) (lf 3309941)) (node (lf 1417379) (lf 113813011087502) (lf 133605898215603) (lf 138548935098396))) (node (node (node (lf 5301723147) (lf 138552290541646) (lf 5301723147) (lf 5301723147)) (lf 7583703081) (lf 8120901717) (lf 3408159)) (node (lf 47830836371463) (lf 12550824091) (lf 6376087583) (lf 3424599)) (node (lf 103914654638221) (lf 1646665) (lf 1630362445917470762) (lf 3506559)) (node (lf 127005875314855) (lf 63227757764691) (lf 136905641320661) (lf 12214255651))))) (node (node (node (node (node (lf 1204359) (lf 13825064995) (lf 1204359) (lf 1204359)) (lf 1035920284480454790) (lf 63227757748243) (lf 139104933028053)) (node (node (lf 81605370651179753903570950) (lf 131955757547606) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1466419) (lf 103972048106303450790821912) (lf 3178789)) (node (lf 100615582834835) (lf 4094074909) (lf 761945) (lf 3391835)) (node (lf 8117414157133615939732) (lf 860233) (lf 129207851638955) (lf 9663963152))) (node (node (node (lf 11208351879) (lf 16644333688) (lf 11208351879) (lf 11208351879)) (lf 7181000715) (lf 1089988771796639890) (lf 136905574121688)) (node (node (lf 6493974569610265067656) (lf 16913309820) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8929061900174174208146) (lf 51133398212635) (lf 3522863)) (node (lf 1253401) (lf 1532087) (lf 1941733) (lf 3424615)) (node (lf 1318945) (lf 99740291179273090748661770) (lf 139104396091627) (lf 10939990040))) (node (node (node (lf 2885804043) (lf 13825949774) (lf 2885804043) (lf 2885804043)) (lf 7315234829) (lf 16443482325) (lf 139104597278908)) (node (lf 12013723795) (lf 1499191) (lf 1810525) (lf 3408193)) (node (lf 50029859659787) (lf 1745097) (lf 127008761233574) (lf 3285391)) (node (lf 319523) (lf 5302214727) (lf 16175136944) (lf 100066027552796))) (node (node (node (lf 86321394720907) (lf 16241279043) (lf 86321394720907) (lf 86321394720907)) (lf 166029477363726) (lf 972895731106496662) (lf 3547567)) (node (lf 954862087519248530) (lf 434201) (lf 139103053717661) (lf 3244363)) (node (lf 120409073868939) (lf 127008023060679) (lf 136905372803241) (lf 3449251)) (node (lf 1482925) (lf 925775) (lf 133605831098546) (lf 10603749406)))) (node (node (node (node (lf 1335443) (lf 14630469667) (lf 1335443) (lf 1335443)) (lf 401449) (lf 120410953392339) (lf 9298276040563618513076)) (node (node (lf 113809185431687) (lf 15369715802) (lf 113809185431687) (lf 113809185431687)) (lf 11289650596080848748562) (lf 119311441666201) (lf 3309861)) (node (lf 118208171548823) (lf 8389107741) (lf 1585318752055656480) (lf 3244381)) (node (lf 1302559) (lf 13490512009) (lf 129207784521898) (lf 113259361976336))) (node (node (node (lf 13356032135) (lf 12214362166) (lf 13356032135) (lf 13356032135)) (lf 129204227498123) (lf 6241820755) (lf 68727329366077)) (node (node (lf 792721505079378056) (lf 136354877866086) (lf 792721505079378056) (lf 792721505079378056)) (lf 7852171315) (lf 12765570287955624935450) (lf 3326259)) (node (lf 119307817394313) (lf 499761) (lf 57731273252903) (lf 3178857)) (node (lf 2214846481) (lf 129207314768011) (lf 1080994218402152620) (lf 113259898847256))) (node (node (node (lf 5033517067) (lf 15436562534) (lf 5033517067) (lf 5033517067)) (lf 15906218155) (lf 1761367) (lf 3129438)) (node (lf 14161436819) (lf 30239992635415) (lf 6241869853) (lf 3547567)) (node (lf 87421711769739) (lf 1630279) (lf 62129454243881) (lf 3482023)) (node (lf 1368227) (lf 12322848423038629232654) (lf 63228563054643) (lf 119857237147676))) (node (node (node (lf 94568470126730) (lf 119860592590926) (lf 94568470126730) (lf 94568470126730)) (lf 401453) (lf 1777753) (lf 3277077)) (node (lf 30238650343447) (lf 991257) (lf 138553297895580) (lf 3178833)) (node (lf 85837127663781805736280084) (lf 118211393151111) (lf 9150634525732254580904) (lf 3391869)) (node (lf 1368103) (lf 630801) (lf 68727329415221) (lf 15369224222)))) (node (node (node (node (lf 2617368583) (lf 15435874339) (lf 2617368583) (lf 2617368583)) (lf 11342766217) (lf 120410819158163) (lf 2039929)) (node (node (lf 711647915559436422) (lf 133055537627226) (lf 711647915559436422) (lf 711647915559436422)) (lf 133603213615283) (lf 1117012018962530504) (lf 3162411)) (node (lf 118208171532435) (lf 139100906021045) (lf 13060808270625620115490) (lf 3440993)) (node (lf 10551960966121102983182) (lf 1044953874296258696) (lf 62129722712109) (lf 126453501706256))) (node (node (node (lf 110511187370119) (lf 15369420854) (lf 110511187370119) (lf 110511187370119)) (lf 1417261) (lf 7852499029) (lf 1711436585662906428)) (node (node (lf 3422740499) (lf 136355146301546) (lf 3422740499) (lf 3422740499)) (lf 7852236853) (lf 121510733373595) (lf 3506487)) (node (lf 972861642219094152) (lf 581699) (lf 1612345848116068390) (lf 3359083)) (node (lf 270361) (lf 630859) (lf 7584194665) (lf 126454038577176))) (node (node (node (lf 10403045515) (lf 16644522104) (lf 10403045515) (lf 10403045515)) (lf 15906349229) (lf 12617996333166656897094) (lf 3227907)) (node (lf 86321931657363) (lf 100617260679318) (lf 6241820701) (lf 3260741)) (node (lf 120407060603027) (lf 47834057990151) (lf 13282196222757367775272) (lf 3424627)) (node (lf 368681) (lf 113813011087502) (lf 1666395090623021106) (lf 131951865233436))) (node (node (node (lf 5301739535) (lf 131955220676686) (lf 5301739535) (lf 5301739535)) (lf 7583703057) (lf 8120901719) (lf 3391773)) (node (lf 47830836371475) (lf 12685107355) (lf 778271) (lf 3277139)) (node (lf 86322065875085) (lf 963883583378350214) (lf 59930564976683) (lf 3408255)) (node (lf 6912532487) (lf 12396716463577138528272) (lf 13724936101522781667380) (lf 133051511095326)))) (node (node (node (node (lf 4765048839) (lf 16107462768) (lf 4765048839) (lf 4765048839)) (lf 15637749897) (lf 133605092909203) (lf 1693419988130267224)) (node (node (lf 79724190736521) (lf 15705350250) (lf 79724190736521) (lf 79724190736521)) (lf 133603213598867) (lf 1117012018828214424) (lf 3359023)) (node (lf 118209782145159) (lf 139100905971869) (lf 1089997568963535010) (lf 3162467)) (node (lf 10805829783) (lf 50033081278475) (lf 68727060930605) (lf 136349106503696))) (node (node (node (lf 900812294115631238) (lf 133053121708086) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094042157) (lf 14295916693) (lf 139104664395965)) (node (node (lf 5570453523) (lf 138554572243056) (lf 5570453523) (lf 5570453523)) (lf 12685058197) (lf 120960977617050) (lf 3277117)) (node (lf 17044376608787) (lf 630857) (lf 127558852821158) (lf 3178861)) (node (lf 88521223381137) (lf 893005) (lf 132507057856689) (lf 136349643374616))) (node (node (node (lf 13624369291) (lf 14630469699) (lf 13624369291) (lf 13624369291)) (lf 3288686607) (lf 119311441748167) (lf 3350935)) (node (lf 117108525670547) (lf 450585) (lf 105181121517887267174711324) (lf 3211591)) (node (lf 120407194820755) (lf 98531217785703672605851654) (lf 132506789404841) (lf 3342709)) (node (lf 1482915) (lf 647245) (lf 134156727894226) (lf 10603487262))) (node (node (node (lf 2080497671) (lf 119861129461846) (lf 2080497671) (lf 2080497671)) (lf 132503030833297) (lf 5973385241) (lf 3440927)) (node (lf 47832447049751) (lf 12550758555) (lf 6376054863) (lf 3490135)) (node (lf 121506572181645) (lf 598087) (lf 1630362445917274154) (lf 3539327)) (node (lf 127004935774343) (lf 63228026200147) (lf 136905641320629) (lf 12215148598))))) (node (node (node (node (node (lf 1335431) (lf 13825761358) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 63228026183699) (lf 139104933028021)) (node (node (lf 87420906365067) (lf 133055269191766) (lf 87420906365067) (lf 87420906365067)) (lf 63225610018867) (lf 136903762043093) (lf 3195173)) (node (lf 118207768879251) (lf 8389107765) (lf 6241853473) (lf 3473755)) (node (lf 8117414157133615939724) (lf 7047159881) (lf 129758144512202) (lf 10939924496))) (node (node (node (lf 13355835527) (lf 16912449571) (lf 13355835527) (lf 13355835527)) (lf 10994736873683535806474) (lf 1089990970819895442) (lf 16712007896)) (node (node (lf 720655664502898824) (lf 128658296356966) (lf 720655664502898824) (lf 720655664502898824)) (lf 1482805) (lf 50033349713947) (lf 3162419)) (node (lf 5972893719) (lf 1532063) (lf 2007269) (lf 3457383)) (node (lf 2214846493) (lf 129207314800843) (lf 132507057873069) (lf 100065759117336))) (node (node (node (lf 5033287691) (lf 14362820694) (lf 5033287691) (lf 5033287691)) (lf 11879686315) (lf 14832803989) (lf 139104060407996)) (node (lf 14161207443) (lf 3691405351) (lf 6241869909) (lf 3473729)) (node (lf 10404098780955983101962) (lf 1876169) (lf 1908841) (lf 3375473)) (node (lf 352291) (lf 5302214671) (lf 132506990739632) (lf 12483526684))) (node (node (node (lf 95117487743115) (lf 16643981379) (lf 95117487743115) (lf 95117487743115)) (lf 166029477330958) (lf 118761685926038) (lf 3383707)) (node (lf 1237015) (lf 991285) (lf 138553297944788) (lf 3342667)) (node (lf 6862900449933387776138) (lf 118210990497927) (lf 132506789159081) (lf 3187075)) (node (lf 1876141) (lf 647185) (lf 2007157) (lf 113260301500446)))) (node (node (node (node (lf 89070240874630) (lf 14631067738) (lf 89070240874630) (lf 89070240874630)) (lf 7046832169) (lf 133605092925651) (lf 9150688575524852891828)) (node (node (lf 113810124972175) (lf 126458467762266) (lf 113810124972175) (lf 113810124972175)) (lf 11289920812058490978322) (lf 136903762043033) (lf 3326245)) (node (lf 100615582834823) (lf 68723570745373) (lf 1859683) (lf 3318163)) (node (lf 18144022454287) (lf 15638143177) (lf 1941613) (lf 117657408552976))) (node (node (node (lf 7305658333200028598407) (lf 113261912113206) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167022219) (lf 7852433491) (lf 68726792364093)) (node (node (lf 792721505079361672) (lf 138553901154406) (lf 792721505079361672) (lf 792721505079361672)) (lf 499765) (lf 12765570287405265141786) (lf 3408183)) (node (lf 720660063086346376) (lf 499745) (lf 56631493189671) (lf 3211625)) (node (lf 2214846481) (lf 119860593516682) (lf 1135037413930598572) (lf 117657945423896))) (node (node (node (lf 9597722763) (lf 15704997994) (lf 9597722763) (lf 9597722763)) (lf 12685025453) (lf 48934106587207) (lf 3162371)) (node (lf 7748434236364146507923) (lf 1396146124410372118) (lf 68725718605901) (lf 3178821)) (node (lf 102815008792731) (lf 56630151028807) (lf 66527500755017) (lf 3506545)) (node (lf 1400995) (lf 113813078204559) (lf 1666395641519816786) (lf 15369207836))) (node (node (node (lf 1171471) (lf 15369617486) (lf 1171471) (lf 1171471)) (lf 401449) (lf 5973401685) (lf 3211543)) (node (lf 47830836387863) (lf 11511308763640348606488) (lf 778331) (lf 3244369)) (node (lf 85837127663781805736280076) (lf 127007486173319) (lf 9150666052578913616040) (lf 3416479)) (node (lf 3691323431) (lf 925769) (lf 68727597867093) (lf 126454441230366)))) (node (node (node (node (lf 4764852231) (lf 15436374118) (lf 4764852231) (lf 4764852231)) (lf 15637749927) (lf 133604958691475) (lf 8121131113)) (node (node (lf 927820697673220230) (lf 136354072559706) (lf 927820697673220230) (lf 927820697673220230)) (lf 133602810945683) (lf 977398781112287384) (lf 3244331)) (node (lf 118209782145171) (lf 103916399599773) (lf 13060808272824643371042) (lf 3490145)) (node (lf 10551960966121102950414) (lf 1663051) (lf 68726792478797) (lf 128652524994576))) (node (node (node (lf 92919001391241) (lf 126456051843126) (lf 92919001391241) (lf 92919001391241)) (lf 3288703019) (lf 14564368595) (lf 1711436585126035516)) (node (node (lf 5570224147) (lf 138554169589866) (lf 5570224147) (lf 5570224147)) (lf 12685058227) (lf 120410684874907) (lf 3522871)) (node (lf 972865490711134344) (lf 614467) (lf 1612345298024710182) (lf 3391851)) (node (lf 270353) (lf 6241755211) (lf 62129722695729) (lf 128653061865496))) (node (node (node (lf 11476787339) (lf 16912957564) (lf 11476787339) (lf 11476787339)) (lf 15906218125) (lf 12617996333166656897046) (lf 3260675)) (node (lf 99516071190675) (lf 450613) (lf 8389369933) (lf 3293509)) (node (lf 102814874558603) (lf 56630151012359) (lf 13282196226605859799080) (lf 3178869)) (node (lf 1315079681447624738) (lf 13893189774) (lf 134706483716307) (lf 133051376877596))) (node (node (node (lf 2080497675) (lf 133054732320846) (lf 2080497675) (lf 2080497675)) (lf 3288702993) (lf 5973401625) (lf 3490077)) (node (lf 47832446984211) (lf 103916399648923) (lf 6376087639) (lf 3342675)) (node (lf 121506572230805) (lf 1035941177416278150) (lf 58830516477995) (lf 3441023)) (node (lf 88859811120682653817520134) (lf 1728595) (lf 13724936103172250435636) (lf 136350046027806)))) (node (node (node (node (lf 11208302727) (lf 16241279011) (lf 11208302727) (lf 11208302727)) (lf 1044931881915957384) (lf 133605361344659) (lf 136905574121688)) (node (node (lf 97316511015053) (lf 16108003440) (lf 97316511015053) (lf 97316511015053)) (lf 6863008549520194945170) (lf 1794139) (lf 3440943)) (node (lf 6715326495144419672198) (lf 139100905906333) (lf 1089999767986790562) (lf 3309923)) (node (lf 10805829775) (lf 58829174300683) (lf 13429734148749316948012) (lf 138548129792016))) (node (node (node (lf 900812294652502150) (lf 136351656640566) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288702989) (lf 14832836821) (lf 139104127525053)) (node (node (lf 12013707411) (lf 136355683172466) (lf 12013707411) (lf 12013707411)) (lf 16443220149) (lf 120960977551514) (lf 3309885)) (node (lf 17044376608779) (lf 696393) (lf 1044962122311188646) (lf 3244397)) (node (lf 88521290514584) (lf 630797) (lf 16175169768) (lf 138548666662936))) (node (node (node (lf 13624500363) (lf 1876035) (lf 13624500363) (lf 13624500363)) (lf 3288653839) (lf 119311441748119) (lf 3449251)) (node (lf 99516339658901) (lf 991287) (lf 139103053766869) (lf 3293511)) (node (lf 120407194820747) (lf 118211393167559) (lf 136904835915977) (lf 3252619)) (node (lf 1417385) (lf 7583948877) (lf 134156727894194) (lf 10940039198))) (node (node (node (lf 43432789794823) (lf 15369683030) (lf 43432789794823) (lf 43432789794823)) (lf 132503030800529) (lf 8120901705) (lf 3473695)) (node (lf 47832446984199) (lf 102816351084699) (lf 6376054815) (lf 3178841)) (node (lf 121508719730837) (lf 5973286983) (lf 1630361895557480490) (lf 83572547584016)) (node (lf 127005875298439) (lf 63227623530515) (lf 139104664576213) (lf 1523747))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21e2462c41908c5 0x232645d88c787ca 0x232e19a833b0a61 0x23360e281cb0a65) (w 0x19e2391c7730e45 0x15c1eb46798ee6 0x23463b986c2919f 0x234e45d84830f71)) (q (w 0x19f2365c6650d95 0x1d8a46ac7250eca 0x8c1ec47638eca 0x236628c853a91af) (w 0x1a7246dc48d0695 0x1d9438a469d8ee6 0x237e2a4861c91bb 0x1932470c6790e21))) (q (q (w 0xf5a333c6670ee2 0x1dcc3b848e380de 0x239e326871111cb 0x237c29887230ec1) (w 0xfcc3c148e98a92 0x1c3c34648eb8fe6 0xd0c476c1d70dae 0x1c9e330872691df)) (q (w 0x23943b048f18a6e 0x12e2472c8df0c9a 0x11841e848f3874e 0x23de1a683d091eb) (w 0x15ba47cc36b07a1 0x1641ec48fb842e 0x23fe02a83d691fb 0x240e1d48901897e)))) (q (q (q (w 0xf62482c6650d05 0x1d7c39f4907811a 0x98a2d0c5a10d12 0x1a743a3490983e6) (w 0x242e01283d88d3b 0x243644984cd0fa9 0x1df2487c77b0c99 0x1a0e341864d0cca)) (q (w 0x2446350874d0cfd 0xf62489c34d07b1 0x1bc4894915811e 0x24660888468922f) (w 0x246e27784f110f9 0x247627784f50fd5 0x247e0e8829d001d 0x248643e836b111d))) (q (q (w 0x65a353c7670d4d 0x190a491c1ab01da 0x16fa492c249049a 0x123c31349278b4a) (w 0x24ae2fc85e09253 0x24b63b6876f0e25 0x1c5a497c80b001d 0x1b2636487178e32)) (q (w 0x1baa374c74d0dd1 0x24c635186eb8e32 0x1b1232fc65f0d61 0x1faa358c76d0ede) (w 0x564007493389ee 0x1dcc381493582aa 0x212249bc7110e07 0x3a49ac801126a))))) (q (q (q (q (w 0x54c0ab880f901e 0x3a49ac93502b6 0x200400749399052 0x24ee0a5814d1003) (w 0x236a3bbc7770c99 0x24443648db8912 0x1984350493d901e 0x1b1e3638267127f)) (q (w 0x202c4358091001d 0x21aa4a0c4f309e2 0x1fa24a1c7e709fe 0x250e4a1850109fa) (w 0xd2c409c813001d 0x1ad633186b4928b 0x251e29285270c81 0x19f44a4c7650df5))) (q (q (w 0x1be24a6c4591297 0x1ad416746f98ee6 0x1ff400746b58d02 0x1a843a687788ffb) (w 0x253e13386a18c9a 0x2222332c6650d49 0x254641886a585be 0x254e4188475107d)) (q (w 0x1db24aac6f90e21 0x198c34049578ede 0x1ae43b486868cc7 0x202c0f5468183ae) (w 0x1b3c1a146b990fe 0x149429386429017 0x229441481ea92b3 0x75c32e868e9053)))) (q (q (q (w 0xd0c15888ec8cbb 0x1a3e06384bc8563 0x20aa476c5f90c45 0x1b24199495b864e) (w 0x257627888468d93 0x75a4afc41b08cd 0x17e42ef45a18b42 0x258e28c858892c3)) (q (w 0x1c12363c6c70665 0xdac1ec49658ede 0x25a61af83d892cf 0x19fa4b5c5f90c3d) (w 0x1564440496d8dd2 0x5fc072496f910a 0x2520bfc2bd088e 0xaf61ec83d100b2))) (q (q (w 0x1fa2223c94d032d 0x13ec43e49339266 0x12e2499c93309fe 0x1004447494d8752) (w 0xccc468877092e3 0x234618687718c9a 0x3a340c68105dd 0x13d43f44807900e)) (q (w 0x13d43f7497389e2 0x25de28887f092eb 0x3924bcc4f50fea 0x13d43f6497b8572) (w 0x25fe27a87de92fb 0x260629085270bb9 0x260e1338911032d 0x12244c2c41108cd)))))) (q (q (q (q (q (w 0x8160e68204930f 0x262610982170b89 0x65a3bdc7190ef5 0x149c310498b8d06) (w 0xe3c2e2498d8a46 0x1986330874a931f 0x1cd23a5c55b0729 0x1dce3b087358ee6)) (q (w 0x17124c8c36f07b1 0x1a742dd49938a8e 0x1d563b287548d3b 0xf624cac58f0b85) (w 0xfcc3c8499786da 0x20cc0f9888e8f23 0x15e439a876a9333 0x266e29285ae8e6b))) (q (q (w 0x193a4cec02b07b1 0x4342899f8ece 0x88c11289a183ae 0x1f8c047878a9347) (w 0x17a43fb49a5908a 0x1d4e3b78752934f 0x22d24d4c26b0b85 0x269c3fc49ab85be)) (q (w 0x26b61cb8578934f 0x193e328864f0001 0x174a328c3a907ad 0xb7c3de49af8bd2) (w 0x73410149b185ba 0x26ce279882e8407 0x21b24dac4f310f1 0x11924dbc4ef09e6)))) (q (q (q (w 0xb743d749b9869a 0x26f60f985369377 0x14760e985210a39 0x26fe02d805d0b19) (w 0xf5a4e0c3a707b5 0x1642c649c3874e 0x13c443549c580ae 0x27261f98874938f)) (q (w 0x1f9a4e5c5a50b11 0xe9c4e6c4f309ea 0x179c32049cf923a 0x274e2d2864093a3) (w 0x1fca4eac4f50f41 0x13d43f049d787e6 0x276e26f834a93b3 0x13cc4e349dd8972))) (q (q (w 0x58c20d84c2938f 0x25fe4bf800e93bf 0x11924f0c4410c1d 0x2742232c8db020e) (w 0x12f24e8c5cf0b1e 0x13d43f849e382c6 0x279e3a6873893cb 0x109239bc76f0e6d)) (q (w 0xd841ec49e98876 0x27b62ad85be93d7 0xf0c04984ef1279 0x163c2bc493d936e) (w 0x27c6277884893df 0x191a4f9c26b0b89 0x1d9c37949f5888a 0x1b8a4fbc6cf0de7))))) (q (q (q (q (w 0xe9c26146e38ece 0x27ee302864493f3 0x27f613982710f31 0x11a24ffc5910c6d) (w 0x10642614a0186be 0x1c963b287249407 0x11aa34ec69d04cd 0xd2a3b2c029005a)) (q (w 0xe242334a05887e 0x15b2504c377140f 0x282e2df85c30436 0x12f2506c36d08d5) (w 0xd2a507c34b087e 0x27442bc4a118712 0x1cd639a863693a3 0xf62509c9e70af9))) (q (q (w 0x8c1e94a158342 0x286649f8264942f 0x1b3a3d2c7a5001d 0x1b3e1a18001133e) (w 0x19020ecc1d9001d 0x10dc25c499f8882 0x146e290851a9437 0xee0f1803b0695)) (q (w 0x119a364c6c90a19 0x236c48c4a1d8832 0x287e22285dc9233 0xf42510c413097a) (w 0x281c2354a23874e 0x28960398788940f 0x289e0c988e10a19 0x19ea514c2990bc9)))) (q (q (q (w 0x239c2864a2b8ede 0x28b64b2877491cf 0x132c517c64d0952 0xe743674a3189de) (w 0x14642ee4a338732 0x12e402e83b0946b 0x17643074a37897a 0x179c30e4a398576)) (q (w 0x16442bc4a3b8a8e 0x841c6803e947b 0x29062ac85c4947f 0x1b3a382ca2b0e09) (w 0x264a515c40307f2 0x5042564a4384d6 0x9442d74a458736 0x1c1a2d7c5c50b7e))) (q (q (w 0x15fc25487390e9a 0xdac23547398736 0x291e26584ac8e9b 0x143247fc05d11fd) (w 0x1b9a49bc4ab126e 0x41d2865b0d82 0x1bec46e850c9493 0xf5603783d48df7)) (q (w 0x7ec46ec55d0a79 0x1b641f083429497 0x293e03280a6949b 0x1dee326877b0df9) (w 0x1dd43264a5188b2 0x295626d88e694a7 0x1dd252bc4cb11cd 0x1db6326876d0ede))))))) (q (q (q (q (q (q (w 0x1b641a147758c62 0x29663b586328db3 0x7ac2d881fd11b9 0x296e358863691bb) (w 0x1bf252ec08907ad 0x3f452846fd8e32 0x297e117891e94a3 0x1ada3bcc7790c99)) (q (w 0xac23346b78d9a 0x6d447346cd88c6 0xf5c01383d094c3 0x28341b68a1694c7) (w 0x1b341bb8462942f 0xf44531837894cb 0x29a607e819294cf 0x115a535c5490a61))) (q (q (w 0x189a536c7151292 0x7ec29e4a6f8ac2 0xa442ef4a718ac2 0x1b4c1a14a738bfa) (w 0x14f401683748da7 0xdbc2a24a758a76 0x14ec47d854494ef 0x29e62ac861e91f7)) (q (w 0x178253dc5f90c81 0x127253ec5fd0522 0x29fe231846b0226 0x184a36bc6d70685) (w 0x2a062ee85e50576 0x14c429b820b0aad 0x2a0e12385c28417 0x188a4fbc9f70685)))) (q (q (q (w 0x1c643844a858922 0x2a1e0b284c28e13 0x14c2541ca830b15 0x3842254a898a8e) (w 0x2a2e26f86408897 0x16242c3805f075d 0x193451684aa951b 0x2a3e1b58462945b)) (q (w 0x25ea548c5590b7d 0x74c28d40bf817e 0xa960e882a48a37 0x183a100c1cd0401) (w 0x149c308460f8a4e 0x147e0e9851e8c23 0x8c2151c1d10545 0x73c1194231839e))) (q (q (w 0x1836293860c8467 0xa7a150c1d10541 0x149c309429f83a2 0x16b629285ac8c27) (w 0x15ba2b5c5230ad5 0x14942d8456f8a46 0x15b6291856c8b63 0x278249ec93d1239)) (q (w 0x149c51c497b8a4e 0xe9619b83a493c3 0x89a1d1c3370745 0x7241474227838e) (w 0xa360e4828c851f 0x1022205c3390815 0x7140fb44098672 0xd7619a835c83ef))))) (q (q (q (q (w 0x14521adc33506b5 0x72c28945158396 0x145e0e585168a27 0x25ca491c4f51245) (w 0x41c4c349419282 0x1d2e1b0874a930f 0x292251cc4ef148d 0x71c4d14a47866e)) (q (w 0x28ce19b8a329347 0x28aa524c4ef14ad 0x13bc49b4a2b8672 0x237600388dc926f) (w 0x232cc6590001 0x194c000465b8cb6 0x195632a80008ca7 0x75a000c6570001))) (q (q (w 0x1a1c0eb46578d0a 0x1a1e34481d68d0b 0x75a344c68b03ad 0x1b441a141d78d1a) (w 0xd0e36a83428d17 0x19d2326c77d0c99 0x1c6433b46758ede 0x1a363b3871c8cef)) (q (w 0x1a42368c7670db5 0x1d9c34a46918ece 0x194e3b486528d2b 0x1a2a342c7690d09) (w 0x1d7c32a468b8ed2 0x1a1e3af86868cab 0x1bc2369c75f0da5 0x1d1400046d58e8a)))) (q (q (q (w 0x1a263a286888003 0x1b7a1a1c7450685 0x1c3c32c46db8e1e 0x1b5e38786d68cb3) (w 0x1a6a339c6c10ce5 0x1b04356469b8d82 0x196e360865a8d5b 0x3a0e6c1cd001d)) (q (w 0x74c00741dd83ba 0x70e0e1800e83a7 0x3a0e7c1cf001d 0x76c00741d183a2) (w 0x1b06401800e83b7 0x3a36fc7df001d 0x208400746f1902e 0x1c6640e800e8e1f))) (q (q (w 0x3a38ec7c3001d 0x20640074745904a 0x3e3c3800e8ebf 0x7aa003c00703d5) (w 0x340f5400b8016 0x7ae19d8514801b 0x145a289c33b0a25 0x148428f45158676)) (q (w 0x147e21d89e08a2f 0x29423b3c4ff14d1 0x149446e476989fe 0x116c0c883cc8edf) (w 0x25944a486e9095e 0x1df652987770ef2 0x17123c3c1ff053d 0x266c12881df0ada)))))) (q (q (q (q (q (w 0x1c0e847c39416 0x3342ef47df8016 0xe0c47748038846 0x206632c86aa902f) (w 0x287a40ec1410ecd 0x10ec2f248218872 0x25b40ca48258bbe 0x1641d948dd879a)) (q (w 0x287e1ec83d113c3 0x16fc2e282511335 0x191412a85ac9337 0x3ec07a865a94a3) (w 0xc2c32e4a57832e 0x2a4e1cb83d694d3 0x15e254ac5fb14f1 0x296c1994a978a1e))) (q (q (w 0x1a0e341819294b7 0x16ba54cc65b0ded 0x9ac52d45af8ab2 0x15642df85c50b1e) (w 0x2a6e02683a294b7 0x28ca54ec37108d5 0x1db431a4a9f880e 0x173c2b986309543)) (q (w 0xf322b9c9570952 0xde41ec4aa38dd2 0x299c1d980590006 0x2a9e2d385c2954b) (w 0x1912554c2850ba5 0x9342d84aab8636 0x2abe2c38aad8b1a 0x1d02558c6d70e61)))) (q (q (q (w 0x2ace121859f0dae 0x1a16342872f0aa5 0x144446f87731479 0x166c47747738bd2) (w 0x1b841ae4ab58b3a 0x29443204ab78cb6 0x12fa55cc60514a3 0x18143204abb8276)) (q (w 0x2afe1fb8466957b 0x2b060a084d10955 0x183a561c2bf0c8d 0x9c2354ac5857e) (w 0x19045628646958f 0x15e411d85a2958b 0x27de4fb84089593 0x154a517c39b145d))) (q (q (w 0x4342334acb8422 0x2b3e272834a959b 0x93c3234ad18c8e 0x103c2254ad38b86) (w 0x19743a14ad58bfe 0x267e21f899e8e87 0x16443184ac5958a 0x2b661fb846295af)) (q (w 0x11a423180c7084d 0x167a56ec36515b7 0x156c29d4adf8e7e 0x14ea571c36515c3) (w 0x14645714ae586ca 0x2ba61c585be95cf 0x75a575c10d08d1 0xd942344aed8616))))) (q (q (q (q (w 0x2bc628c8a8095df 0xd5422c80130799 0x2bce28c858686ab 0x177257ac2b30be9) (w 0x7ec2a14af7881e 0x2bde2ff8af695f3 0x11a257acaf50c39 0xd942a14afb8226)) (q (w 0x2bfe30085de95fb 0x115422c80b70815 0x5641d684be9603 0x2c160a884bc9607) (w 0xa32565cacb0c39 0x1c3426e42c98592 0x47454e44dd8da6 0x2a7632e87328e1b))) (q (q (w 0x24b631a892d0a19 0x156c50382d30a85 0xe2c29e4b0786ca 0xbd43234b098a8a) (w 0x29b6536850c9617 0x11a2586c05f0465 0x2ba42314b0f86e2 0x2c4e1c789269623)) (q (w 0x177a588c5a51622 0x190a58ac601052a 0x3540674b178bae 0x2c5e58b8a8c9633) (w 0x2c6e25f80cb0849 0x108a58ec38f1335 0x115258fc3af0012 0xfdc22a4b2186a6)))) (q (q (q (w 0x2c9630c86349647 0x266a56ec34515b9 0x39c55f4b278ab6 0x2ca61cb84be957f) (w 0x2406583b1097d 0xd2a595ca37084a 0x16945484b2d89c2 0x2cc61b38468965f)) (q (w 0x2742599c02d0401 0x12f425f83f7072e 0x14f4599853a93a3 0x2cd623686229667) (w 0x2cde20280f508b5 0xd2a59cc5630695 0x14ea59dc48b090e 0x157c5724b3d8abe))) (q (q (w 0x2cfe08e8b0e95cb 0x2d0629d838914e9 0x124c5a1c4910695 0x2d1e2ac8626968b) (w 0x12e25a4c5630c4d 0x55425e4b1b9636 0x2d3630386209697 0x181c5a7c3150c89)) (q (w 0x1ddc3aa85ce96a3 0x2d561fb8acc96a7 0x187c5abc5470a69 0xafe15f861096b3) (w 0x16a45adc31f0c8d 0x2d7e2b2862696bb 0x16225b0c037026d 0xff454f4b638a1e)))))))) (q (q (q (q (q (q (q (w 0x2c862008b20953f 0x17f4311477b8ef6 0x2d9e5378b3296cb 0x171a5b4c41f0bc9) (w 0x9543224b6b84fa 0x2aee2628aba96db 0x190a5b7c06b0149 0x104c1a54b718b56)) (q (w 0x200e40185dc96e7 0x195a572c51915c9 0x179c3104b758d1a 0x2de61b5853a96ef) (w 0x2dee1e8838914cd 0xd72479c43711e5 0x196c52386e1067a 0x12ac00d804b0166))) (q (q (w 0x2df622b84550952 0x8c25bfc3ab07a1 0x160c2e14b81849a 0x235c2344b838602) (w 0x181431148d786da 0x2e1e04483da970b 0x2e2640586e30749 0x173c2ea82ad0bed)) (q (w 0x2e3613e85c29717 0x19725c7c3a907a1 0x2ae41a5427b84f6 0x276c55e834a9573) (w 0x65409f8a56957b 0xac010813494af 0x2cb425f4b9186f2 0x17b414385d09727)))) (q (q (q (w 0x115400d835c972b 0x10045be4b9788ae 0xd141af8ada96fb 0x233e467858c9733) (w 0x267c24a4b9b8756 0x23ca5cec5a51626 0xd841e848f3887e 0x2e861d388f8973f)) (q (w 0x18d25d1c0d9019d 0xd142744ba58bd2 0x9e613c827a974f 0x17ca13dc0fd032d) (w 0xf625d4c6d70eb6 0x32425e4bab80de 0x23da5d7c5e1175b 0xfdc5184bb1874e))) (q (q (w 0xad42188ba89767 0x2ed61d583d6856b 0x2ede20e811708cd 0x103c5dcc5fb0bb9) (w 0x18dc15a86309777 0x107c0b184c2856b 0xd2c2b1899a977b 0x2f0620e8466977f)) (q (w 0x1694589899f0695 0x23e44f083d89787 0xe3c24a49e186d6 0x2f1e1af8a1e978b) (w 0x170a5e4c39707b5 0xbdc25e4bcb8b4a 0x17fc20986450bc6 0x1be43818b7c85ef))))) (q (q (q (q (w 0xa322f1c50d0e22 0x1b5c3ad4b7d8d52 0x14c42a3899a979b 0x12ea5e7c3d9069a) (w 0x29da5e8c46b079e 0x107c5a54a7783fe 0x2f4e21b84269697 0xdac23480c7151d)) (q (w 0x14ec1c788fa97ab 0x2cf61b08b3c97af 0x8025ecc9890a79 0x15843104bdb8426) (w 0x2f7e1b183d897bb 0x2baa5f0c40108ad 0x52c0d14aeb91b6 0x2f96200845497c7))) (q (q (w 0x2f9e20c835f08c5 0x2fa61c48b13143d 0xab414686ad0db1 0x2fb6303862297d7) (w 0x18425f7c6010c85 0x17bc55a4bf18882 0xfac36c45ef8be2 0xa406381cc97e7)) (q (w 0x2fde1b6846897eb 0x195c5fcc695044d 0x210418d87c497f7 0x1e225fec4cb099a) (w 0xf944174bff87e6 0xefc21982b09803 0x5bc0b6820d047e 0xac61f2883a82db)))) (q (q (q (w 0xefe18684db0d91 0x106c23583cf0985 0x300e176883e8867 0x254c241810d0f4d) (w 0x14642c64c05907e 0xdb425b83da980f 0x300441d4c09941a 0x2ffe5ff883a9817)) (q (w 0x18d2606c39b1065 0x195a607c3070566 0x1962608c26d04de 0x27ea609c143028a) (w 0x9bc0eb49fb89ca 0x2c3fe4c1584da 0x2f6a60bc835001a 0xe5c1ea4bdb804a))) (q (q (w 0x110421b8bae9833 0x1d325d7ca1f087e 0x127424a8107083a 0x1c60b4c1b975e) (w 0x110421b85dc982f 0x108a60fc519183b 0x11c5234c21886e 0x12fc06584b8948f)) (q (w 0x309618e86449847 0x126a223c0ef088d 0x2bd224cc499068a 0x20d460b449b979a) (w 0x305e47f87fc979b 0x28fa613c1530309 0x28fe05380ab0432 0x1ff2613c0db184d)))))) (q (q (q (q (q (w 0x2ab2614c08d0112 0xd2a556caf30a32 0x247c5b44c2b871e 0x17f42ef4c2d8ffa) (w 0x30c60b4c2f852a 0x50427d8194982f 0x30ce1b0834a9863 0x30d659d82e30fed)) (q (w 0x25f44b988db13aa 0x23e44b94c3789ea 0x2541eb4c39939a 0x30ee061897e812b) (w 0x23a261ec4450c45 0x1fdc28889a70a06 0x23a60b187e28a07 0x5943f14c3f923a))) (q (q (w 0x130c48e8c3f12fe 0x25cc4e68a17123a 0x310652e89cc987f 0x310e1b6808d07a5) (w 0x30fa622c4c31239 0x30fe4b9891d0836 0x310c61f8c4112fd 0x241a61fc9cd12e6)) (q (w 0x6fc51f4c4186da 0x1914505825500da 0x119c59d84410f86 0x106c25a80c302aa) (w 0xd2c4c389cf06d6 0x25fc4be83d906be 0x30fc1d489731882 0x12f2036c9cd123a)))) (q (q (q (w 0x188c3e141bf93b6 0x12f421f84451887 0x6fc1b589cf0696 0x106c1ec835f00da) (w 0x30fc1d48c4112fe 0x25f448e8973139a 0x17840f0861280db 0x14ec2a185170402)) (q (w 0x273c58e8a0e988f 0x11ac4be84630186 0x25fc20d806d079e 0x30fc1d489731882) (w 0xc02624c9cd123a 0x16fc19582330c7e 0x12f44c7838f04fa 0x31408b8c49037e))) (q (q (w 0xf3c231846b0186 0x31044bf841b00da 0xea44e7897312fa 0x1b64e6891d187e) (w 0x118a624c5e50fe9 0x30d64be8973186a 0x25cc08b811d12fd 0x312c61a89d89897)) (q (w 0x118c235848d13aa 0xd7c48e8c3f0752 0x276261ac973139a 0x31044bf4c4d9896) (w 0x25cc61a841b189f 0x30fc4e6891d0752 0x11ac61b8c4c986b 0x24741d4897308c6))))) (q (q (q (q (w 0x278c3f14c4d939a 0x1034626836d12fe 0x25f461a834b13b6 0x247461f83a912e6) (w 0x140c3fa4c35939a 0x32423385e51676 0x1f02281c41b0186 0x13145968735061a)) (q (w 0x140c5108979097a 0x146c4bf834b0836 0xdac1b6835f12ea 0xe5c4b9897d069a) (w 0x16444e6891d0752 0x1b43f98c350ff2 0x1cd661f89cf13ca 0x3143fb87731891))) (q (q (w 0x118c235846d1676 0x288454049798836 0x120c3b987f50832 0x313a3b9c7f90fee) (w 0x25f4294851b12f2 0x24741d4839712e6 0x30fc4e789e5139a 0x30d43fc806d0fe6)) (q (w 0xe3c62349798e6a 0x2f5c28b8baf1836 0x11ac59d8c4b018a 0x31044bf841b17aa) (w 0x24744e6897312fa 0x2ebc4bc8974975f 0xea40368c350e6a 0x24744e68c3f139e)))) (q (q (q (w 0x1cd658e87c280db 0x25f44b984631676 0x1b43c183f30fe6 0x1b404a49758a52) (w 0x27344b9897506da 0x273447f8c44812b 0x188c3b94095812a 0x10fc2228c430fe6)) (q (w 0x14a428d89e5096a 0xd2c4c389d5072e 0xea44bf897d06be 0x25d41b6891d012a) (w 0x1f0a25ac9cd12e6 0x140c23387f31676 0x279425a84bd0186 0xd7c1a685290a36))) (q (q (w 0x2541d4897f12fa 0x25cc4ba836d123a 0xd7c1a54095939a 0x254206897d096b) (w 0x140e4e68973123a 0x2efc4bf873511ad 0x25cc4be83d10752 0x14a428189cd123a)) (q (w 0x247404a840d0836 0x179c312409592e6 0x1e0c04a89d68a07 0x2e6c4bf409580da) (w 0x288c4e6897306da 0x25cc20d84190a3a 0x25fa39ac91d139a 0x285c26188ff11d2))))))) (q (q (q (q (q (q (w 0x25cc04a89cf0e6a 0x256294891d139a 0x240239ac3d11399 0xdb41af897f13b6) (w 0x2544e6897d0e6a 0x1cd648e89730836 0x235c24582ed0fed 0x25fc1af891913aa)) (q (w 0x103439a83a90696 0x27344b9897d0836 0x30ec2334735923a 0x12f46268c3706da) (w 0x27344b9894d0972 0x8c15e4773923a 0xaf61af8a0707b2 0x1dcc4ec83250fc5))) (q (q (w 0x25cc4be82bd13b6 0x25448e806d139a 0x2b8c5eb406d8e6a 0x273c28b8b3b0696) (w 0x1b43f7836b12fa 0x25cc2068419139a 0x2fd42344095923a 0xb8c4ec42bd88c6)) (q (w 0x1d343fb89d51896 0x25439acb3b11b6 0x25f428b8545057a 0x25cc03687ef06d6) (w 0x273448e83a9139e 0x106439a88c4812b 0x24744be83a9012a 0x273403687ef06d6)))) (q (q (q (w 0x1b43f78c3912e6 0x3140e8406d89ea 0x1cd615d829e812b 0x11aa3b9c5e50bba) (w 0x10642f248e99412 0x177415d85e49203 0x8e44d0491d8832 0x247414f85e492e7)) (q (w 0x85c10049758832 0x1ec229dc53b0a8a 0xb7c16e8897091e 0xf640d0846912f3) (w 0x225a4bec3291066 0x25e4419497f85be 0x5340d149798652 0xb0449e880f01ca))) (q (q (w 0x2b34099843b0182 0xb7431187b1021a 0x25f41b683291066 0x1b44db891b12f2) (w 0xca441982df112e 0x354099480f80da 0x203e277880e9237 0xdb4506843708d1)) (q (w 0x25e60498990927b 0x25f62338a07141d 0x161a4dbc3650a75 0x21124e6c58d1702) (w 0x273e279806d064e 0x27563d781150f49 0x1b24ebc36b0a89 0xd7c01e49d98342))))) (q (q (q (q (w 0x1d142478469026e 0x25040ec808f05be 0x1ff403680910126 0x1b44e780930122) (w 0x2443d2832913b2 0x250603689cf0126 0x574193843312b9 0x1b44e7880f1282)) (q (w 0x26ec418494193b2 0x574194843313cb 0x1b44e784f1101e 0x10ce4a0812513b2) (w 0xca44ecc2dd0ff9 0x10cc03680930122 0x392219c9cf1282 0x123c5668133081a))) (q (q (w 0xb7416f87a50e8a 0x4da4a0c7fd03ba 0x26d424784690042 0x26cc16e82df0f5a) (w 0xca427989411812 0x203c0d1815f02a2 0x4da4a0c06d0866 0xf6401083631686)) (q (w 0x21fc4e389511376 0x203c0d1815f125e 0x1b419484f11062 0x26724a0c4331282) (w 0x194449789c70866 0x10cc278880f138e 0x19444ec49b59282 0x46c278810d13aa)))) (q (q (q (w 0x1eb24ddc1190ca2 0x43427989c785ba 0x203c21989bb1366 0x250403689b50236) (w 0x13ce1b2834a8237 0x68c08a810313c9 0x10cc08d815d0652 0x46e278880f00da)) (q (w 0x1632219c36b0a75 0x7c44d044f1874e 0x66c036480f83ea 0x13a4322419b8236) (w 0x26ce28885ce9283 0x1b24dac58f0b15 0x1e924ddc11b033a 0x25f420d89970ca2))) (q (q (w 0x2baa4ecc7b10f66 0x228a4f2c34b06be 0x10344f24a09931a 0x6ec504879112fa) (w 0x67416e82df13b2 0x13bc0cd811b00da 0x1e4634a8656833b 0x45408c86510ff9)) (q (w 0xca40ce84ef1066 0xea43fe49d980da 0x25f44cb83d70836 0x67441a883313b2) (w 0x1b40cd832909de 0x174e3a985d2833b 0x226a4ecc66504c5 0x2796290852316f2)))))) (q (q (q (q (q (w 0x27c2504c45d07b1 0x26824f8c06d064e 0x28044a249a18676 0x204c4be840d1412) (w 0x14942df889e9027 0x204a4a2c97d0a46 0x265c4a2841b0ca2 0x66c0ce89f11376)) (q (w 0xe3c1c584688337 0x66e0cd89ce833b 0x151215fc63d057d 0x283a409c025004e) (w 0x2516235846706ca 0xd2a4ddc5470b75 0x263c1a549cf833a 0x1b40cf819a93e3))) (q (q (w 0x10e4212411b8236 0x1b4193895c8337 0x104c0df406d8236 0xe2c1ec411b8696) (w 0x156429e419f9336 0x2826544861e92bb 0xde2507c38b06f1 0x158c2df4acd8712)) (q (w 0x12c459d8802963b 0x16242c686450a4a 0x17742ef82f905e2 0x30ac31044b18bf2) (w 0x2e0614f81e91687 0x177406686230962 0x188c60e85f90bbe 0x14945a144b18bf2)))) (q (q (q (w 0x3345c082f90b12 0xbe660e85df0bba 0x2d0e03a80830f05 0x2d0c3f380730f19) (w 0x2ebe041898a9703 0x1f9a604c0fd08ad 0x136c2864c1b87ca 0x30d62d385889857)) (q (w 0x188a61bcc1b0fe5 0x9cc2dd42f985f2 0x2c003870e9873 0x1c4004c3b9142) (w 0x30fe006884b0016 0x310e2598439084d 0x1fb4003800b0dbd 0xba622c7ed001a))) (q (q (w 0x2c241ba4c4786de 0x312e28c85449893 0x183a626c5190a79 0x2db432049f593ea) (w 0x21125b6c51f0966 0x1622627c78b07ce 0x27d43064c518b52 0x27261f389c88c1b)) (q (w 0x27d626584cd0fb5 0x224a629c3f30f15 0x1f1a62ac86d07ca 0x16942e04c57899a) (w 0x316e20e88e898b3 0xf3262ec3e50f31 0xec42614c5f869a 0xd34551870698c3))))) (q (q (q (q (w 0xf943d647078952 0x1f3426d88989547 0x17e432147cd93ea 0x1bee37d8be093eb) (w 0x28aa631c511106d 0x1e32632c39d0732 0x1fc24e4c9c918ba 0x16b43214c5d8b22)) (q (w 0x119c366811e98cf 0xabc1dd881698d3 0x18cc318823d041a 0x56425f48178b76) (w 0x22404686de98d7 0x31be2a485ba98db 0x159c5ec4c7184e6 0x9f413f8c4497b3))) (q (q (w 0x31d601c813098e7 0xb2615480b50591 0x274a63bc6d10cad 0x1702561c5a51586) (w 0xc543214c798ab2 0x10fc3114c7b8c0e 0x5ac24f84e918fb 0x276c56787eb0f82)) (q (w 0x181c3f685c50ac6 0x16f45a64c7f96a2 0x1e8263fcc7b18fe 0x1fb45a28c8185ba) (w 0x159431383250fc2 0x190a63fcc7f188a 0x31fc3f14c838b4a 0x32161cd84ac98ff)))) (q (q (q (w 0xdda643c15b0979 0x2b6e2138adb000a 0x188c644cb3b1841 0x322e2c085df019a) (w 0x2362646c4cb0fd5 0x2732647c38f0712 0x32460fd829f0012 0x3112649cc1f0695)) (q (w 0xc0c0c44c9594de 0x297c3f141898f82 0x105c36f83ab0b1a 0x14f264bc519104a) (w 0x297c622855d1922 0x2bcc2c68aad049a 0x247c3f14a5f8a32 0x180c2ff8a5f0756))) (q (q (w 0xd2c4128c970bba 0x14643f6836f06c2 0x325e02f82309923 0x14643f68a210695) (w 0x247c17f8369075e 0xbfe02f8c910fc6 0x32661ba80050845 0x326e1b8841d0dbd)) (q (w 0xda4546841f0dbd 0xbfc2f288250696 0x14643f6858300be 0xeb436f42ff9922) (w 0x99a58fcb1f083e 0x2d0c13983cd1262 0xe5c4e280530152 0xebc5d686de9263))))))))) (q (q (q (q (q (q (q (q (w 0x1fcc62282131262 0xaec2d285a90c72 0x2c7c2ee85e51502 0xe34584894303da) (w 0x1fb41a2836506d2 0x162464887e7069a 0xdd2498c51905fe 0x1406480c5128a)) (q (w 0x77c61a856e928b 0x1b7c1b8876f14ea 0x177430185ff128a 0x162464883ad0826) (w 0xbfc498834b104a 0x6224a2c5190fda 0x1dac318863309a2 0x1fe42f384490cce))) (q (q (w 0xdd42078af70bba 0x13e4001805300ba 0x20844a287eb075e 0x16242c789310696) (w 0x1f9c28c87ed05fe 0x180c52f41899922 0x20942078af70bba 0xf943f942ff8a32)) (q (w 0xdc417f834a9263 0x1e8217fc1890fda 0x1f844a2c13505c6 0x9343b782910572) (w 0x209460f858d15e6 0xf7c24d4a5f8a32 0x115437c876107c6 0x10f409a87a108f2)))) (q (q (q (w 0x17fc3f985dd07ee 0x307c52f862b0b4a 0x84015834b0852 0x1fa453a83750a8e) (w 0x1fb43f584f905fe 0xd3428c85c90fca 0x2bcc3fb8c910fce 0x17fc3b743df8312)) (q (w 0xd2c20985dd0c06 0x93464887ed06ea 0x14640c4858d15e6 0x2a217fc2ff07be) (w 0x9a41318b8104d6 0xfa42e287f286eb 0xdd21efc0a90f06 0x8844e280510d42))) (q (q (w 0x250c1c681890b1a 0x2c240f683651922 0x13021bac51905fe 0x179454080c90c72) (w 0x25121f1c41f0bba 0xa742f28bf50182 0x31140fd87e1139a 0x1634579824d0c02)) (q (w 0xc944e641fb8a32 0x4d43d082e30fc2 0x7ec5408bf50182 0xdd436f83e31006) (w 0xd941b4838d1612 0x2bcc17f83450712 0x14643f687f70312 0x16341268c948313))))) (q (q (q (q (w 0xe241b48b1f15e6 0x17f42fd8c910a32 0x1fb464d834b0312 0x1b7a0fdc1890bf6) (w 0x14f4599802d0536 0x17ec3f6834a85c7 0x77c17142ff8312 0xe242af8c950a32)) (q (w 0x17f40fd85e505fe 0xbe20fdc1890a32 0x188a171c5df0522 0x33436f83691926) (w 0x1fb40fd85dd0bbe 0x258a0fdc1890a32 0x29c462285a9124a 0x17e425885df0522))) (q (q (w 0x322c2ee42ff8a32 0x16242c683ad0fda 0x14640c481fb045a 0xdd62af862686d3) (w 0xda42fd834b0712 0x1fb41488a71188a 0x2d9a1b4c5190312 0x17ec1a583890abe)) (q (w 0xda40c485190fda 0x62428c836905f2 0x84c10a83de86d3 0x1f9c1268051188a) (w 0xd2c1b28b1e87bf 0xc64887ed0b1a 0xda441285e503f6 0x32441ef43e38a32)))) (q (q (q (w 0x14f402f8af3138a 0xf8c1168c450ac2 0xda42ef85fd03f6 0xd2a0c4c5190312) (w 0x180455681fb8ab6 0xa442ef882506d3 0x17c116853b188a 0x151410b87ed0006)) (q (w 0x8b60c488d90a32 0x8c21efcc2f0461 0xda21f1c5df052a 0x160c62283e30c06) (w 0x151410b87ed049a 0x8b40c488d90a32 0xf8e192823086d3 0x1f841f4c2df0fed))) (q (q (w 0x7941ef83e308f3 0x1b7a1efc519045a 0x130606683e38f0e 0x2094309855f0695) (w 0x8b43f684c10bbe 0xf7c622862b0456 0x236428c8545042e 0xa6c29d44c18312)) (q (w 0xf8e2a283e3000a 0x1c2425484c50c8d 0xda45798397121e 0x107449983f70492) (w 0x107c3f584c10ff2 0x8ac11683e30bca 0x151410b83df188a 0xda60c488d90a32)))))) (q (q (q (q (q (w 0x7fc37cc2df0fc1 0x17e43fb83690dbe 0x177c2f284c10ff2 0xf7c622822b07c6) (w 0x14642a28217045a 0x2512116c18911b2 0x1f842a2853b0052 0x18042ef82910572)) (q (w 0x15bc5eb8c450726 0xbfc2d285a90fee 0x23642a282170fda 0x146411685890312) (w 0x2e0413a869c85ff 0x27141d580a90f06 0x7b446c854707c6 0x163c2c681890a8a))) (q (q (w 0xda628c822d0b12 0x89c16c82e10f21 0x19941318267008a 0x1e0c13a85bb0ea2) (w 0x1f8429d88130152 0x184c2ef83690532 0x1fdc2b783450726 0x7b42a385710fba)) (q (w 0x62446c8545042e 0x8d40f287f30b1e 0xbfc2d8825704a2 0x9d628c822d0b12) (w 0x157c1a585fb05f1 0x1fb428c818911b2 0xbfc14c87e285ff 0x9d42af834b104a)))) (q (q (q (w 0x14640c488d90fda 0xa400f894484eb 0xae43f085450a76 0x311460f88250522) (w 0x156461a81fb0fee 0x151410b87ed04ea 0x1464116818911b2 0x7ee16984688313)) (q (w 0x8b628888f10ef1 0x9d623a84770f79 0xaec2ec80cd0549 0xae61cd88b68533) (w 0xb4e231838b14c9 0x1fa217fc4770f6d 0xb4439a43698226 0x103c23385dd018a))) (q (q (w 0x1fd2168c825183a 0x15942e243df8312 0x130619487e287c7 0x6dc3c145a9864a) (w 0x37c09c469d8362 0x1d46041882e8e6b 0x196a3b7c3611445 0xd2a3c3c6d900ee)) (q (w 0x2d1439a48f18c16 0xe3c1c98138924b 0x111415f49338ada 0x250e0658c42857f) (w 0x2a2a4a2c08f18d9 0xc4c6134a5f8bfe 0x1f7e00687de9517 0x2f82556c4ff1811))))) (q (q (q (q (w 0x13e45224af389ee 0x2b562448ad4948b 0x2c82560c4fb1581 0x13fc59b4b1f89f2) (w 0x9ee27f827a9643 0x268227ac4f5121d 0x260454049a18396 0x27de19c89f69503)) (q (w 0x1dea59bc3371711 0x6cc1df477b89f2 0x24960f48924877f 0xd5239cc4f90e71) (w 0x137c17b435589fa 0x203e0e2880e85ef 0x1df2223c4ff088d 0x13bc2f1477d8a02))) (q (q (w 0x2b562728ad48bc7 0x2e6227bc4f717c9 0x13e45174b438916 0x2d9e4258c3e945f) (w 0x2e0641286130bbd 0x12f2563c023158d 0x90c4774b89898a 0x2eb628885329733)) (q (w 0x1e7e43d83e70f3d 0x2a325f0c3530a69 0x14942e04be58a4a 0xd4c45745c18a46) (w 0xddc2344c0990f6 0x14f4584856e984f 0x22bc2a488c2987f 0x162464b85869887)))) (q (q (q (w 0x322e54e855498db 0x1622648c09317bd 0xc843224c938b62 0x2c0068744992b) (w 0x151264bc8a3000e 0xe6c2bf45459892 0x326e1d38a629893 0xfa64ec5ab0b85)) (q (w 0xda43d04c9f8726 0x16ac3068b7086d3 0x2c00681d296e3 0x732650c521000e) (w 0x10ec3084ca3801a 0x1af634486bc994b 0x1772653c5e9107d 0x10643664ca98832))) (q (q (w 0x4fc09e865a9957 0x32be075865a995b 0x2a1a658c15b097d 0xfbc2f74cb3875a) (w 0x18e03181708bdf 0x1912306c60d0c85 0x28124a1c51f1286 0x119c2358cb58712)) (q (w 0x16b62d6860c996f 0x130a63ec60518f9 0xfdc5c44cb9872e 0x1db63b68ba49713) (w 0x1f9a5d2c55d0b89 0x6243f84cbb86a6 0x1bac1e641898fea 0x4644ea4cbd921e))))))) (q (q (q (q (q (q (w 0x1c3af49d5889a 0x32fe44e800d0016 0x33060068007039d 0x340058007100d) (w 0x7cc4174cc390de 0x15645994cc590e2 0x148c29285be998f 0x332e2fc86209993)) (q (w 0x1eba558cab10aad 0x239a666c0fd01da 0x333e03687a90906 0x1ea43f180ef108d) (w 0x1e9c077883099a3 0x3b43da4ccd999a 0x25945224cd383e6 0x335e005800e99ab))) (q (q (w 0x2c00680070de1 0x3461d489b9136 0x33661cb857c9877 0x22b24ecc9d90c99) (w 0x25f266dc83f03e6 0xe3c4624cdd8832 0xea41694cdf8716 0x178429c80c503a2)) (q (w 0x11144108cab118a 0x280c66f834b140a 0x338620c84bd19ba 0xf3246ec50111b9) (w 0x25ca671c3530106 0x33961338263008a 0xcca628c22b18a1 0xacc0eb4ce784e6)))) (q (q (q (w 0x20c4c14ce98412 0x33b6273818499d7 0x2cd2677cb450c4d 0x148c30f4b358bce) (w 0x8641414cf18a4e 0x119a679c0ab014e 0x9440554cf5818a 0x1cc3f44cf784ae)) (q (w 0x167e3a0859e99f3 0x29a23a0c4d30dad 0x9e43ae4a69860e 0x33f6022822699f7) (w 0x33fe26b84d30db1 0xace1598cfb0be5 0x33ee1318cfd04cd 0x18723a0c4d70e81))) (q (q (w 0x8446454cfd870a 0x7da645c5bb07de 0x34061318265002a 0xb6617082d90cb9) (w 0x27da170c153125d 0x1a446804d038176 0xea452e4d018cae 0x341620f89e294bb)) (q (w 0x2a4a683c08d1321 0x9e45f94d0980de 0x2fce4f3857a84f3 0x2cca685c3a71845) (w 0x2c944734d0d8426 0x2fd2592c6670ed6 0x15643104d0f8752 0x1a1e3438ade9a23))))) (q (q (q (q (w 0x2b7e2e1858307ad 0x14a4442896f0b89 0x345657483d89a27 0x108a68bcae91415) (w 0x1712211c5e5104a 0x1b43264d198ab6 0x347619986cb1a37 0x12aa68fc0f90c9d)) (q (w 0x157462c4d2193ee 0x34962b385c49a47 0x17da693c63f0b85 0xaec322442f885e) (w 0x158c2e245f7856e 0x62e221818a9a53 0x18a2695c5f90c89 0x233c4e64d2d8ad2))) (q (q (w 0xd345ab48cf874e 0x14dc1c085569a5f 0x264c29a4d318a66 0x9a40c882ce9a67) (w 0x347e0798d1e9a6b 0x10be2e8842f0ba9 0x1974346875d0a26 0x14642584d378cae)) (q (w 0x34ee4ed86449a73 0x34f603e80770cb1 0x191269fc0cd053d 0xe142aa4d418bfe) (w 0x8f611e82430b76 0x27c22aacccd0fd1 0x24441324d43887e 0x1a2c38084849a8b)))) (q (q (q (w 0x91c128858a8e03 0x2ce659c85c49a8f 0x352613f827d0d71 0x17526a5c06b0155) (w 0x4144974d4d8a22 0x34ac1c78ace9a9f 0x249a6a8c8ed1996 0xa4457f4d538436)) (q (w 0x355626286448523 0x61a3a1c7430b45 0x9cc3b84d57837a 0x356e1358bca9ab3) (w 0x150a6aec3031a39 0x181c6334d5f8712 0x35863a38c8a98cf 0x34c2568c9ed15a1))) (q (q (w 0x359632e8d638e66 0x15f25b4c29b16d1 0x2cf455c4d099a12 0x35a616f87c49acf) (w 0x225a147c819051d 0x2cda40cc8c30996 0x19c40a44d6b8096 0xef431b4d6d8caa)) (q (w 0x35be16b8c150dae 0x24460cb891104d1 0x102c0a486730ded 0xce422d4d718176) (w 0x2e41474d73866a 0xd341e9428f8392 0x1af635e83109aeb 0x22c26bbc30d0f91)))))) (q (q (q (q (q (w 0xd4c4de4d7987ca 0x35f613f83e29af7 0x31e612a824f18f1 0xf26bfc06f04f5) (w 0x504513403d8726 0x360603e8c12944f 0x188421f838f092d 0x132c5504d838c46)) (q (w 0x36161f2887a9543 0x1e9a3a8c7510fc1 0x35b2601c9b11806 0x3c43d04d87901a) (w 0x30d26c4c44d199a 0x20c0cb4d8b8456 0x33060058cc09b1b 0x3272401c5f91005))) (q (q (w 0x7cc4a74d8f84fa 0xed403e8786929f 0x12b461884070856 0x25941c189050956) (w 0x1334529864d11ce 0x9fc3ef464d8282 0xd3427b478784fa 0x364e184865c9b23)) (q (w 0x115a513c4cd144d 0x239c34186fd0946 0xd4c1164d95921e 0x228461d4d9783e6) (w 0x1e7416f87889877 0x366e19982711b33 0xec26cec9ed19b5 0x2fa02fc05f0b06)))) (q (q (q (w 0x32343fc45838892 0x1f5418688bc991b 0x368602482269b3f 0x136626c84d50db1) (w 0xce442e8a2f10c5 0x368e4828c3090c7 0x193a6d2c2eb14d1 0xf1c25684a90176)) (q (w 0x20ca6d3c08100f6 0x2aca6d4c87d01fa 0x2ace3188635077a 0xd726a5c27d1a95) (w 0xed42564dab86fe 0x36b62648a5312ca 0x311a6d7c06b014d 0xc4087808d03fe))) (q (q (w 0xb860ab82e0988f 0x29a6d8c06b030d 0x15c0534db3806e 0x36de5348cfe9b6b) (w 0x335e003800d19ad 0x36c26dcca491081 0x3840c14db1863e 0x37c0974dbb89c2)) (q (w 0x35ae1da8d6a9b7b 0x33fa6dfc66f0201 0x9fc5d24dc187c2 0x349613f8d249b87) (w 0x9626e2c2a71829 0x966035822b0b4e 0x51e32a8671028d 0x19c60d981b70f01))))) (q (q (q (q (w 0x14da3c0c3e510a1 0x41436f4dc78a1e 0x12b454f84aa9b93 0x2f860f98be0953f) (w 0x372e439859110e9 0x1f626e6c3130d71 0xb7c43c4d699ad2 0x325a6e8c82f1b9f)) (q (w 0x37565e68dd385be 0x2d9a6ebc7811089 0x4ca6ecc31f063a 0x3438c4ddb81c2) (w 0x60a6eec00b000e 0x3272129c32304a6 0xf944034323849e 0x19c13e80aa9bbf))) (q (q (w 0x9440524067810e 0x37861fd86ce814b 0x33ba6f1c54f15e9 0x13345224de58ab2) (w 0x5141d084ae9bcf 0x37ae0f98bac9bd3 0x379c0d48da30e15 0x368e3ef84228e17)) (q (w 0x379e42280830fc5 0x1ee26f6c0750f1d 0x6d43d04def836a 0x3bc6ca4df18362) (w 0x32846d14d9588ee 0x227c6ee4da3801a 0x37ce1a988a89bbb 0xf943d6848310f1)))) (q (q (q (w 0x120c42a48d391a6 0x1e4e3c98cd69beb 0x21ea66bcdf50f51 0x222a6fac7c909b6) (w 0x14326fbc7bf08ee 0xf9466148d391a6 0x372c43d4df99bba 0x30742b484969b97)) (q (w 0x21122b4cccb11da 0xd4c2234dfb975e 0x37f621a849a888f 0x111a6ffc5a518d9) (w 0x307454044478106 0x380604483d8983b 0x74a701cbd708d1 0x380a702c117023a))) (q (q (w 0x2e1a701c36b13ca 0x343c47c4e078756 0x2f5c47d8a8f15ba 0x30fc294836b13ca) (w 0x27962948e0291f7 0x328a56ec22f0b19 0x65a5ebc00b000e 0xe2424e4c3f9bce)) (q (w 0x212224ec46708d6 0xd3453f4c5798ae 0xfac1f78dfc94ff 0x199c47388e50ec2) (w 0x5044244ca38a92 0xb41024d0f8f8e 0x274628889d0805b 0x16326fec5910ee9)))))))) (q (q (q (q (q (q (q (w 0x11dc4424e03839e 0x11dc4234e098f72 0x17a44724e0b8f52 0x383e66788549c1b) (w 0x275264fc21d193d 0x148c67049d5821a 0x33a60e28ce899c3 0x37626c4c2c51b11)) (q (w 0x13ec6f44dd98636 0x338e27e8ce289f7 0x962675c50119d5 0x7945b8425984fa) (w 0x361e42e8d8696e3 0x2ce20eac1d50479 0x13bc513423d83ce 0x14062808bae944f))) (q (q (w 0x365a37dc4ef0df5 0x13e465e44fd89fa 0x13fe27f8a56975f 0x2f3a52bc4f91b4d) (w 0x13bc3264cbd9386 0x96618b82588c9b 0x350a642c4f91909 0x9f411e45c18b82)) (q (w 0x13be2778aa09a87 0x2a7a513c1a9144d 0x6a432644f989f2 0x219427b885a8c9b) (w 0x9346604a9f866a 0x23c647886449543 0x8ca6cbc1e913b6 0x1d4c2b94da7848e)))) (q (q (q (w 0x32ec3f7457392ca 0x37a62ac89f29977 0x211a6b9cd7310b5 0x45be4e1188ea) (w 0x215c52a87c696fb 0x385623a888a9c27 0x205a70bcca3115d 0x85c47d4817956a)) (q (w 0x23ee5bc89d713ca 0x325a4f2c4190971 0x221270cc6b908ea 0x215270dc8bb08ea) (w 0x38344294e1d9c22 0x383642b8851109a 0x2ba70fc1cf1925 0x110424e4e2180d6))) (q (q (w 0x2edc14d81170bc2 0x45c4af4e23883a 0x2b40bd80a892bf 0x3896139826282f7) (w 0x1ea2713c3291be1 0x21a470b4e29836a 0x38ae26288e69c2f 0x23ba6abc0651aad)) (q (w 0x30543b8486990d2 0x239c67f874114d2 0x21a6413886891df 0x2ad2706c3251c19) (w 0x90c43488430ffe 0xbac17385bb07d6 0x199c3a38d590c36 0x142c139847f08f6))))) (q (q (q (q (w 0xc94706885110d3 0x18bc638884c956b 0x356447387471c2e 0x31ba706c5c90cce) (w 0x232c46688e50bde 0x1c9433387470a92 0xca43f745ef8eee 0x17bc19487f89c2f)) (q (w 0x38340d88e1705d6 0x2245da45ef84e6 0xc942f78ab49c1b 0xc94434832510a2) (w 0x13be30c84ee8bdf 0x17be19285ef10a1 0x1926638858f0c91 0x1f44447864d1155))) (q (q (w 0x21a640a88610fde 0x1d1c2f384c50c91 0xc0c33388e511ce 0x2ad60898d4e8c93) (w 0x3562085c10b1b91 0x131453646498c92 0x29b626184bf07ee 0x233417582e71731)) (q (w 0x1c9463883eb1196 0x199c3bb8d590e8e 0x192423d847f0a92 0x17be2f78325109a) (w 0x192606a81bd025d 0x36c40c2831d0019 0x35401b8039159e 0x11d42338846919b)))) (q (q (q (w 0x2ad43d24b9988da 0x6c42604ab58186 0x211a260c3250bde 0xc9442845ef88ae) (w 0x44c66b44c18982 0x39c341836898e3 0x6cc0d887c086d3 0x37260d887e69a9f)) (q (w 0x1fba70bc4e30979 0x6c436f4e2d8362 0x38c66a781531c5f 0x6f4719c039014d) (w 0x130419288549c6b 0xd1421b8c269c6f 0x72c2ea4c27884e 0x1b6432d8e398392))) (q (q (w 0x13dc07d80f506a2 0x15f271dc40115e6 0x10046a64e3d8b1e 0xbac2a788ee9a9b) (w 0x1d8c2f482e70c3a 0x38ec3f348ef8eee 0x287c4268e3b963e 0xca442984f7069a)) (q (w 0x239c54f84c70992 0x1bf4020884708ea 0xc943bb8755121e 0x390652488569c7f) (w 0x44c721c2ed0f51 0x2d4c30b85309c8b 0x119c23483f7069a 0x213c3d4851111b6)))))) (q (q (q (q (q (w 0xbb44a387770e4a 0x390447384c51c8a 0x652723c84d10a6 0x14d412f880f0286) (w 0x9b4173861b1196 0x198c02087e30ee2 0xd343bb8725121e 0xc0c426846d08d2)) (q (w 0xd141a487c30c8a 0x109c21d84390652 0x38fc7238c711732 0x232e1928e370012) (w 0x1f5c71fcb5d1bfd 0x38fc4344e479182 0x391c27b8e3b1812 0x132454f83291736))) (q (q (w 0x1d5426284c7099a 0x1ddc52488e70dfa 0x11d428e8041121e 0x309c4744869908e) (w 0x245cd8e45153f 0xc9446588690a3a 0xd6442648699c6e 0x115c1be87ff1456)) (q (w 0xf32465c84708b2 0x202a613c39b1bce 0x3d432787571bc6 0x210c3ff85a901f6) (w 0x1ddc3b18a490eaf 0x11d447384c9098e 0x1324465c8cb109a 0x243c23a86fd11ce)))) (q (q (q (w 0x378e2e48041108e 0x379c234839b18bd 0xd2c5e3848d108a 0x212c42782ed0f52) (w 0x243c3758e4518bf 0x2f1c61388449c77 0x1bac425884f0696 0x11a45e3c34d121e)) (q (w 0xca41688e3a984f 0xc944348de30a36 0x282c2b3800a85a3 0x1694561892716ba) (w 0x239c42b84c518ae 0x2aca434c84b1492 0x199c3b584cb0c32 0x345a5aec47f08f6))) (q (q (w 0x11a45ae88570b4a 0x21a42368e1d18e2 0x15c42d9884b1086 0xb4619282d11c6e) (w 0x13144e98a3b124d 0x21a63bb88e70ec6 0x17545a9837d17d5 0x243c37e840109ee)) (q (w 0x317a51dc7770eaa 0x211c3d48117130e 0x131c2648a3b05da 0x199c38882c50a1a) (w 0x2c4421890f0dd6 0x28ee426884f0a22 0x335c6388987184d 0xca451d846d1c3a))))) (q (q (q (q (w 0xc94168880110a6 0x115c27d87569477 0xfdc20e88470b52 0x2004427829b0bca) (w 0x13242e4851b109a 0xb442868a49098e 0x199c3b087111476 0xc9448787090dfa)) (q (w 0x211c5db880089f7 0xb4427d846d08ea 0x390227dca3b064a 0x9245b8475788ea) (w 0x215a124cdff1396 0xfdc4e683971462 0x1d5c4238c711732 0x924720851d0492))) (q (q (w 0x13ec19282d10a3a 0x21a43ab4beb9c6e 0x272c5c0475788ea 0x74c0e781dd03a2) (w 0x38dc3ab884690d3 0x236a3abc4fb064a 0x10745db8e231302 0x13ec5f588690eae)) (q (w 0xc9442482d11c6e 0x1b04477870e85a3 0x24b20e1c6f10386 0xd243e144fb8bd2) (w 0x1d5e21286c1868a 0x266c4e7c523139d 0x243ab840d1c8a 0x1d5e1928e3705a2)))) (q (q (q (w 0x2ede4d781c911dd 0xcd4426885310ae 0x243c37e884708aa 0x24e25f5c7770eaa) (w 0x2fac20d81c38386 0x131425e83f70eae 0x1d5e168832511ce 0x21341a98bb710ed)) (q (w 0xe9c22a8c09066a 0x131425e84bf07ee 0x1ddc47386fd0eaa 0x70a5dbc847121e) (w 0x12f425f841b075a 0xc943ab8bb71c56 0x26cc42741c385a2 0x1d5430c884d10a6))) (q (q (w 0x31c45cc47578eee 0x211c3ab83f71367 0xeb43d24bb788ea 0x120c5cc84c30226) (w 0x11b423a884712be 0x1dac30c863097d7 0x1efc71a879e9813 0x13b41eb834b1812)) (q (w 0x144292858f098a 0x16342c384bf138a 0xeb43338483139a 0x2edc5f5840d1002) (w 0x11b423a884712be 0xb44192851d0386 0x1eec4e887b680a3 0x44c2f741c38f6a))))))) (q (q (q (q (q (q (w 0x262410245ef81ce 0x3342fb82a48f3f 0x70c2f7879f05aa 0x131425e83f705da) (w 0x243c37e82d111ce 0x294c39b87770eaa 0x38dc028851d0492 0x26cc4234051864a)) (q (w 0x2aa416a41c388ea 0x31c43cf88530c32 0x11d442381c307ee 0x38dc3bb875500a2) (w 0xd4c4264051864a 0xea440045ef908e 0x1bf422a85ef108a 0xc944238475121e))) (q (q (w 0x12fc1fb841f0832 0x26ce1688051097a 0x211c20c8c7108cd 0xc94473846d08ea) (w 0x26cc26282d100a2 0x7340e882d480a3 0x271657483d09367 0xee2b3803b0729)) (q (w 0x223c44a88ef1131 0x109a2b3ce4110ba 0x159c0e180cb0d82 0x14471b83250ffe) (w 0xc3426d876c8acf 0x59438e870f1272 0x384a360c15b02c6 0x554709485d82b2)))) (q (q (q (w 0x23be360885d1002 0xda45cc83f70ead 0x57c23a84830276 0x1d5c55a89b28eaf) (w 0x11d4241884712be 0x159c36088ef08da 0x26fc028456780a2 0xb522b3c5670a3a)) (q (w 0x1b0606180c90f3e 0xc942b388011c6e 0x28ec424456780a2 0x159c28e8249064a) (w 0x1dc23abc3251c6e 0xc0c19086d71b8a 0x191419a837d0b56 0x27a421484550c82))) (q (q (w 0x56425c8b1b07ee 0x1ffc423880100ba 0xeec48786fd098a 0x1d5c71b805111ce) (w 0x14436083250ace 0xda416a43219c6e 0xca40e881cd05da 0x23be226813b11fe)) (q (w 0xb5249cc2ed06d1 0x9ac3b883031286 0x1dc60ce879f0b8a 0xd2c226813b1272) (w 0xca44778a37081a 0x239c26286c1128e 0x159c3ab832100a2 0x1dc41a543219c6e))))) (q (q (q (q (w 0x119c259840d128e 0x120c423832906d2 0x4ec190846d08ea 0x1d5c1928e3700a2) (w 0x159c19282490ace 0x232a190ce370a3a 0x36b42e488010082 0x1ddc42489490276)) (q (w 0x17921b4c84708ea 0xda4259c0c90196 0xc9419080510a36 0x2bdc1948e3a86d3) (w 0xc8419288491c82 0x2f1a2b3c51b06d2 0x31c420784690652 0xc8442483690386))) (q (q (w 0x70e2b3846d064a 0xda623a885d1001 0xb5428f8b6d1929 0x12e41fb845701ce) (w 0x1e7c400805d02b2 0x1ddc4738949098a 0xda428d829108ea 0xc840e18325108e)) (q (w 0x239a148ce3700a2 0x131465b811319ae 0x26040e8805d0972 0xa4420c89011452) (w 0xc8428d81c30966 0x17bc59141c380a2 0x25242628df50972 0x211c23a877711ce)))) (q (q (q (w 0x270c5324291976a 0x12e42768345087e 0x162c2d282910832 0x17402a805b02b2) (w 0x38dc028832510d2 0x1b0416883210386 0x1dfa028c0511c6e 0x1f9a02dc1b7036a)) (q (w 0x32340e1c7f1190a 0x6c43f142918fd6 0x144194832505a3 0x353c0ab8e3080a3) (w 0x6cc38e432185a2 0x5640aa8e2e86d3 0x159e41084e68a3f 0x37822f7c1b10fd9))) (q (q (w 0x351c11846c1880a 0x283238ec5c30b16 0x1d5e002893d084e 0x1dc61af88fd07a1) (w 0x1dfe3e185231335 0x2ed23cfc38b06ed 0x74c4eb47c38122 0xaf61b58bd5057a)) (q (w 0x156c1b281fb0a85 0x28dc1d684b88fdb 0x15566c4855490bb 0x802465c0e70e99) (w 0x150c1ca8989003e 0x235c08f401f8ab6 0x23f62098a3691df 0x20ea49cc0910345)))))) (q (q (q (q (q (w 0x4545e0493d85be 0x26ce0ed8e1e9287 0xeca4e8c327108d 0x74c4d949e98006) (w 0x28a627988c49367 0x2efa51dc5591681 0x84c1f14aa99992 0x84e66385590a7a)) (q (w 0x2a324e0c36f1381 0x8c2344ab58b4a 0x28bc3f84b23804e 0x1e325b6c7eb0fce) (w 0x6c4498478d836e 0x2ede0d887ea976b 0x239a5dfc1b10fe1 0x14845f24bc180da))) (q (q (w 0x2f561a284e6978f 0x29e25f2c1b71b31 0xfdc5174a798bfa 0x1c163828c8497d7) (w 0x9a2592c06d1649 0x1a8603681f30d42 0x3112604c5190acd 0x17142e185650b4e)) (q (w 0xf741f089f6984f 0x31743f94c5f8856 0x22d416f883898bb 0x325616f883298e3) (w 0x7a118c2310b15 0x156c1b2854303f6 0x345e1b3891883f7 0x1eb2333c06d0ccd)))) (q (q (q (w 0x325444b4a6194c2 0x7ec6648ace992b 0x354083813083f7 0x146457b84e89a8f) (w 0x2cc608e8b309b13 0x22ea6e2c5a51415 0x2c441a5493d927a 0x2c5e2d28bc7162e)) (q (w 0x21bc4c08beb1139 0x37bc1f28a60913b 0x11b444e88e711b6 0x3354529489d80da) (w 0x29866bb887a9303 0x1f6c45b8a450ff1 0x2b043f347db90f6 0x2b043f84a458f92))) (q (q (w 0x12a4522839b0fa6 0xb7441d4a4580da 0x1ac46734bc78f72 0x1e540f987888d63) (w 0x335621f84e697d7 0x16ba67accf518d1 0x4445874d7799e2 0x27dc0a18c849bc3)) (q (w 0x11ec23f870907ba 0x378e52484f5145e 0x340a6f7ccc90b5d 0x1fdc5b6829108f6) (w 0x28bc2368b548523 0x21144278e0f11ce 0x1c140ca4b5580da 0x9fc5b3470580da))))) (q (q (q (q (w 0x378c3f14d0384fa 0x1314226885516aa 0x215c422884f0b92 0xa425aac84b0b5e) (w 0xf844738a5312ca 0x26e2148c06d07ba 0xe6c51783cd07ee 0x2d7445a49b980da)) (q (w 0x11b437480e71372 0x239c3bc850110c6 0x1432431c06d0106 0x259438884a918be) (w 0x19ee036867b0cf2 0x119c23483f70e0d 0x218c148470780da 0x16cc2e4844d1ba2))) (q (q (w 0x218e2628b55064e 0x27da5aec46d0e0d 0x10ac05b847f07ba 0x230c51788e70a02) (w 0x218c43d88b70ff2 0xc9c2e484c5089a 0x2d54192806d16aa 0x2d5666a8d7690c7)) (q (w 0xc9464a486390c6 0x218c44685af1092 0xca416f882a8b5f 0x218e42a81b10fc6) (w 0xc9c62fc1b108f1 0xc942d78c9590c6 0x16be5aa85af10c6 0x159a431c1b116d9)))) (q (q (q (w 0x16be2d78b558a36 0xa424e3c9c7105d 0x33562e4844d0a02 0x1ba41f289b91161) (w 0xa443bc80e70106 0xc9c6e88c5f19aa 0x375c2e484c5089a 0x239a148c06d0b5e)) (q (w 0xa44236832718be 0x1b42d78dd7098a 0xa462d78dd7064a 0x35e24dcc39b1af1) (w 0x14e431347398e72 0x35de148846319ab 0x26e603689b90799 0xa442908b3b1aed))) (q (q (w 0x1c446f8850c9aef 0x4ec0a784ab0e06 0x88439c414f80da 0x123c4e3814f0602) (w 0x175c192862308da 0x375c6bb83f70bb6 0x16bc27582910a1e 0x339c45e414f898a)) (q (w 0x176c5bb892c8bb7 0x37c4286871b0d96 0x11b42b08303064e 0x3284537806d091e) (w 0x375c0a783170626 0xa4426285af09d6 0xa4635889fe829f 0x1fcc3dc80ed1b19)))))))))) (q (q (q (q (q (q (w 0x159a275c06d1076 0x2d542d78c55029e 0x159e16f8854829f 0x38a466745af9056) (w 0x10e421f8a648bb7 0x30245ea84e70d63 0xb7c464414f829e 0x7cc41d47399816)) (q (w 0x379c38548c99152 0x1ea2496c8450fc6 0x1e025aac48f05ba 0x212c567884515ce) (w 0x1ac42744b77829e 0x20ac5aa88ec97ab 0x1dda5aac14f0b5e 0x26043fb477780da))) (q (q (w 0x260603687d9116a 0x11ec4b280f31a41 0x294c3418dad0706 0x1f9c0a0806d11ce) (w 0x113443688790f92 0xc9c6a784c50b92 0xb7c4c04c0996aa 0x30245aa8327098a)) (q (w 0x20c385497f92fe 0x20cc3e283270fc2 0x2d544bf882f1072 0x26066c4814e92ff) (w 0xf94604c2df1175 0x26045ea4c559ba2 0x1ef24bfcba712fe 0x19ec10089231a2e)))) (q (q (q (w 0x1e740a18d1904fe 0xe6c04183e70e0a 0xb7c44b88b50fee 0x1134193855b0a86) (w 0x13146e783650b92 0x28bc44e8ad88cf7 0x19ec1f288931162 0x2b3c1b284c51b9e)) (q (w 0x53c4bf831b12b2 0x1234601467b96aa 0xc6c4ac8acf03f6 0x2d5433d882f0562) (w 0x171a0fdc14f12fe 0x179416986390f0e 0xfdc236879d0bba 0x22d451788e707ce))) (q (q (w 0x13146e882df112e 0x2c544bf831b12b2 0x2d540a781fb0a36 0x1f820fdcc5500da) (w 0x301464289f70286 0x32dc4b283dd08f6 0x28bc1fb8a5311ce 0x20cc417883f1072)) (q (w 0x1724262844d03f6 0xc6c4ac8acf06f6 0x1b40a7897f16aa 0x7ec58b873883f7) (w 0x25fc5aa831b09ca 0x6c43fb41fb829e 0xb4e0d887e08563 0x28b20fdcc9503f5))))) (q (q (q (q (w 0x25646e2467b80da 0x227621f8c3c8f7b 0x1f7c473c5651995 0x248e548851b12c2) (w 0x37e24bfc5611995 0x25824fbc319062a 0x27dc4bf851b05e2 0x18fc18a83191246)) (q (w 0x2d544c6889d1282 0x22760a781fb0bf2 0x248e4c08ba717a9 0x25646a8489d913a) (w 0x2d540fd889d0636 0xca449641fb829e 0x213c42481fb0f8e 0x2cc43f68050913b))) (q (q (w 0x12342ed47ed80da 0x2b3c3c088550fda 0x13144258845113a 0x7ea2edc1fb029e) (w 0x248c2edc5db064a 0x14468b8e428fdb 0x53c3f68acf16ee 0x215442585db03f6)) (q (w 0x176e0fd832500da 0x53c2ed8b3b11d9 0x53e0fd83251096 0x65a0c9c06d0325) (w 0x1b422a419780da 0x1156036850c83f7 0x6620cac06d0329 0x1b4256419980da)))) (q (q (q (w 0x12ae03684aa895b 0x1162254c06d0951 0x1b422d445980da 0x115e036845688b7) (w 0xf32257c06d095d 0x1b44c543cd80da 0x176e03689828a1b 0x1b223f6c06d11a1)) (q (w 0x1b452946c980da 0x2346036890e913b 0x2c023bcc06d0ef1 0x1b4341490f80da) (w 0x248e0368b968d07 0x8b21dfc06d077d 0x1b45a9422d80da 0x239603688e4925b))) (q (q (w 0x1db23bac06d0ee9 0x1b44ec476d80da 0x253e036894e92ff 0x234a4c0c06d1b59) (w 0x1b46ca48d380da 0x262e0368d589307 0x37f24ecc06d1945 0x1b448849f780da)) (q (w 0x28b60368c2a9223 0x30fa529c06d1bf5 0x1b452a4ad980da 0x2c060368d7294ab) (w 0x13ea2b9c06d0ae5 0x1b402844fb80da 0x2c5e0368e3680a3 0x3632260c06d0981)))))) (q (q (q (w 0x1b45364b3180da 0x29b60f985da80db 0x1f825a9c6fd08b1 0x2a0a2aacccd0aaa) (w 0x252c22d4a838b4e 0x20c453688809297 0x33e43c74a6d8fd2 0x2dde039819696ab)) (q (w 0x1b625cbc0650305 0x214a23ec47d0902 0x45c4c24481864a 0x26441d4870e930b) (w 0x4745fb499187ae 0x2fde192883c97ab 0x188c16a83250531 0x15ae0ce856a8533))) (q (w 0x1b3a602cd45032d 0x98a367c42d0176 0x8244b94c2b8412 0x99405980490032) (w 0x19940cb819504ce 0x1d3200cc2af120a 0x16ac61d49738836 0x187b)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(12,1072076023547881927912548720654),(15,8892371093802672767158),(22,126457193234599),(29,72845750580094885512421521),(30,1049431081818857606),(40,1117019163707097209),(45,10201727009),(47,130305953980587),(49,386605299826214757733571640212996262854666),(51,8892109854235140694155),(54,66196141802109452939427862),(74,98416425255046),(82,71635238106271946609098888),(95,116560246309013),(133,6752197464743073595422),(141,9335147001365508194458),(163,163418362162067680691423887366),(167,1094496220117393614),(182,386576056749450359067077563939874865913882),(189,6973661979718022447240),(191,121508719665298),(196,1040418382992457758),(197,66498926925102680015872140),(201,1288047087694594070),(202,1288047087694594062),(203,1288047087694561294),(204,1288046537603203086),(205,1089992620221554834),(206,128107534688406),(207,9298244509316563935374),(223,9335079442422691332250),(225,856725236946700783730016108570),(230,91819019944070),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,111234457600773039487164461),(235,1819482839713120290),(236,92918531571846),(237,95117554827398),(238,99515601338502),(245,194621209362531),(251,10847144912192706764806),(253,1540279456911474758),(256,100066833784966),(257,126456052383911),(258,126455112851590),(261,891425031574052344718489616454),(265,1121528813870399670),(275,1342130966025822218),(278,517972787932479526),(280,8707921659766498492554),(281,128654404575370),(286,1121528812594921645),(292,76473708765689471985008826),(297,5111711970866114490478215791067284),(300,8892389092256384262289),(314,136349643120727),(316,34155253781413117934575650),(317,10551929453568162258958),(326,1378131176279400466),(327,34456821063449881121734662),(328,4612194984015327363104),(332,9187451442237627744406),(335,837769598330101906),(336,1089973376620331187),(337,1089971177462849682),(338,1089973376486105234),(344,136350046027809),(345,36272091640024608841015330),(346,63140865398124028220995211697345593410),(348,9298212923638247186507),(350,8523368657784717525126),(351,134706416558269),(356,20535730199),(360,12483543073),(361,100066161770529),(364,1842038771739361314),(368,7896048723000072126550),(369,9187577560622870315189),(379,9335147000265996673211),(380,9187577560622870315190),(383,1053925882802675799),(400,86871821565985),(401,139104395698349),(417,1805989635164799042),(426,103375480398456633684475911),(429,12027664488512367419398),(430,12027736546106405347334),(436,702641815480746017),(442,136904701575369),(465,12175256455500821782538),(466,12175328513094859710474),(479,68725382709277),(486,1504245711217672206),(490,113813011087375),(495,1058472916629209118),(497,136905372336297),(500,136350045495326),(516,12470512451469814947858),(517,12470512453668838203410),(529,8966135553199758000274),(535,921139219441970303187357696050),(537,8523413693780991590534),(547,31133086873890274568036377),(549,73752592536779443454320793),(554,193520221224992),(555,1540279456911474710),(556,1540279456911376406),(557,1540278906820018198),(562,8412683686993449918611),(572,136351656951838),(574,1837517581335412761),(576,16241844338),(588,136354006220952),(589,62476231120297846563851675032787419202),(590,9150553451042148909206),(596,1558296054712647754),(597,1558296054712647706),(598,1558296054712582170),(599,1558295504352788506),(600,9335174031210683580598),(601,133605830647955),(602,1026938926769234119),(608,131956831871097),(620,1837519780090232861),(622,307037240588872625725987373084),(629,708174244735740890134583304224),(631,563016479982428220),(632,1058470171944542378),(633,1040456872678293703),(634,3506207),(635,12618090910408166268998),(636,7017998476881165118530817162952710),(637,37783396492987540009615392),(638,4243233078744013463607),(639,8296213655892576140887563882962958),(640,43432857034774),(641,136904768684149),(646,17594266599438),(649,194620672491619),(650,194621209395299),(651,16242262243),(653,15705358563),(654,16242229475),(655,8080385559347973898273),(669,1040455772025569414),(674,8523413693231168536710),(682,963870386419859479),(691,16644522039),(692,76473745663672971284521112),(693,8855486620552029077654),(694,1117020816129196200),(695,1117024664621220008),(697,1032479775976032704315389599826),(705,134702188167317),(719,14905473674646081077292),(720,307042076882410852608354091042),(724,1499166),(726,626472622208523650349258932396),(727,16644522166),(728,138554573168812),(736,132505983983792),(745,1878064824006098994),(749,1771058585456223633422),(753,156547503123609431374476603121202731696160),(759,15369224225),(763,139102986346675),(774,9335169527061367193780),(775,1117027414004367540),(776,1135041812513849524),(777,1135043461982617780),(804,5792966772361025167496),(806,4243161000805453258781),(807,14351864145614343323654),(808,120410415939723),(809,14499438098204019736582),(810,14647012050793696149510),(811,1747425245675192354),(812,14942159955973048975366),(813,15089733908562725388294),(814,1842000837849972770),(815,3449143),(816,3481969),(817,3514655),(818,3547439),(819,413),(824,10470162465),(825,3350811),(826,3416349),(827,3514653),(828,3383583),(829,50583642456090),(832,36269767071010208436469784),(833,17594266632214),(834,277330306866150144393414508578),(835,277331515939561726010775109666),(836,1805972040831008802),(837,1769960838145835074),(838,3187043),(839,990912324880752787),(840,3186983),(842,3186987),(845,3350827),(846,10604380193),(848,56628540162062),(850,136353803845687),(851,3186995),(854,3350835),(856,8486497687635838484680),(858,1292563332980850710),(859,3547447),(860,963869287847886934),(862,37478951145041869544898588),(864,2332692531074792741319984908681222),(867,270242368471695374),(868,414379548256632864),(869,3547457),(870,118761685926023),(871,1886469614158373923633565035216902),(872,3187015),(873,1787975236655317058),(874,3285329),(875,1824004033674281026),(876,1837514832556392514),(877,3318087),(879,711649014735487006),(881,3187019),(884,3481935),(885,3514703),(888,1035908187906162790),(889,3187027),(892,100066162319390),(893,34760011924706101771370518),(894,3514711),(896,297132511201196016307943260184),(897,3383643),(898,264946977058585738679398121486),(899,534855082268526168386226962446),(900,3514715),(901,3948013102772724670478),(902,1040449725516931207),(903,1089951383434608754),(907,3514721),(908,1080944184179867760),(910,8892393622246237094026),(913,3383655),(914,3449191),(915,3481959),(922,7969808679346547925128),(923,3416427),(924,136355549659318),(928,1824026574803501122),(929,307042983687456028022492430370),(930,1116972981198831736),(933,8892371093803075444872),(934,1040449725517127830),(936,927841589400092687),(937,3416435),(938,3449203),(939,8929206034605582499975),(943,1053922586415644778),(945,3449209),(946,118211594215559),(947,10551929453568162258970),(948,396364600662482975),(950,563016481593065532),(951,1058472920723611849),(952,118211393167499),(953,8966135548799832473746),(954,68727262249052),(955,420),(956,424),(957,4243215057748501389391),(958,27506272499040244306853919),(959,9298276038364058403016),(960,16107651151),(963,8892357563211104788625),(966,113259361976353),(968,1346604878839218210),(969,810742502202146832),(975,1049465170840576134),(978,684627416971264024),(990,76473708761182573486997692),(993,129206509101195),(998,138553096110173),(1005,7018337715373039016012984512905307),(1007,1026919683100868776),(1014,68722698223645),(1022,819735405792378934),(1024,102264380407942),(1025,76473745663672971553325268),(1027,927821796849270862),(1029,1747442840008982594),(1031,31132275059505803405967370),(1033,127008760782983),(1035,34714767393885933500573474003527278662164968439842),(1036,1135043460169924701),(1038,86441553801710807428620317),(1040,133605831188693),(1042,133605831123122),(1044,1135006073687965820),(1070,990912328639299723),(1073,70730204155700334916419617),(1076,74962367019223544285446278),(1101,1035926881885814886),(1102,416),(1122,1094495120471548102),(1123,136353267253361),(1124,1080990366620844071),(1125,1040449725517127703),(1126,5132014178744612506526785484234889),(1127,1058470171944542394),(1128,428),(1129,106394622792125097779626016),(1130,2941215),(1131,118761685901447),(1132,1094503917638443206),(1133,125358889951385),(1134,23879015370781403396653070),(1135,13872496542763753201752),(1136,2892063),(1137,13893189647),(1138,544999334170386520),(1139,1139547611231821993),(1140,8486470663288824971398),(1141,131951999713310),(1142,139104933011672),(1143,534855084371860353594118299794),(1144,9335079442971775959221),(1145,1058466323519676623),(1146,968389932254576791),(1147,13893189703),(1148,127008023109834),(1149,74962330121229603585056975),(1150,8966171583096624423118),(1151,13892804747),(1152,1094498968963571890),(1153,120960977592459),(1154,3547423),(1155,113812742217863),(1156,1360143716006101034),(1157,113812742398087),(1158,1080983767806247005),(1159,846853145309220565352855535686),(1160,1549697656571709014030),(1161,13892698183),(1162,113812742332561),(1163,13892116495),(1164,1026938925829267591),(1165,7969714102104837243027),(1166,1094498968963571893),(1167,1094477525801844870),(1168,8043712770668483002454),(1169,846849518089030855946956030024),(1170,9187293788211378331784),(1171,139104396075240),(1172,136904768675993),(1173,1139547611231568050),(1174,63779392733266),(1175,963850593868234838),(1176,131951999180830),(1177,74961998034765641493454996),(1178,86322065752154),(1179,3394610785512663023642),(1180,7637672709877644050571),(1181,837756952402681990),(1182,136355549462640),(1183,3481903),(1184,9335151499467107565724),(1185,1094493471136538771),(1186,932325396946477086),(1187,16980418780),(1188,3449175),(1189,1292580927314640918),(1190,990912328639307915),(1191,56628540211214),(1192,136353804632150),(1193,1117010367546597430),(1194,2892119),(1195,3416445),(1196,16980418748),(1197,12215115830),(1198,1121528813870399654),(1199,986407080079843475),(1200,1139547611231699122),(1201,1094504467595583658),(1202,3416411),(1203,127008023109774),(1204,118211393167502),(1205,1139547611231748312),(1206,2744607),(1207,9187528005075795230806),(1208,8486484121853924925523),(1209,8523382168583599734931),(1210,73450582456316567458594962),(1211,8633787858466026315806),(1212,127007485845639),(1213,1117027414004408500),(1214,8412701704141543784598),(1215,3221569574),(1216,6107537434),(1217,409875396994261017),(1218,972895731307700371),(1219,118211795427475),(1220,16174620839),(1221,7583793184),(1222,2040037),(1223,132505715417264),(1224,73148535468849246529241202),(1225,16174678121),(1226,16174678125),(1227,118211392684167),(1228,1035947773277192231),(1229,138554640253160),(1230,113809588076679),(1231,139104060383445),(1232,29922832695026112912244742),(1233,32341200879119882891968518),(1234,837748151007035408),(1235,9298275992726473170974),(1236,16175169585),(1237,136355146186807),(1238,1630414672786972770),(1239,13651153631026661179442),(1240,16644243511),(1241,9298240006262598221958),(1242,129206173646957),(1243,8523413693780588937350),(1244,100954161428869262558674958),(1245,1657452763561164848),(1246,1612345298024710199),(1247,129207784136843),(1248,8671010166567827783815),(1249,129207314800782),(1250,1085497266461556937),(1251,113261912719438),(1252,16107815056),(1253,1139543212648317098),(1254,1058470170803519626),(1255,128107534778518),(1256,14362599510),(1257,1139544862318485724),(1258,968361341193633816),(1259,1040455773166624934),(1260,307045703955184262901943255072),(1261,1139536064883155144),(1262,9335079442422691348680),(1263,986406529451647123),(1264,1053969321029198031),(1265,990912328639144083),(1266,1094495670428688586),(1267,3481963),(1268,128657491845255),(1269,127007486189710),(1270,132506990731465),(1271,1630433364417462346),(1272,1085492869086216368),(1273,16175136817),(1274,1139547611231781052),(1275,563013732679901276),(1276,1058466323049865370),(1277,1139547609218121885),(1278,16107307057),(1279,14020088508102268911676),(1280,972895730905194646),(1281,1094495120404332698),(1282,125359158403272),(1283,118211594494102),(1284,108208048433055081740124230),(1285,9150670557827942875336),(1286,968389382498336903),(1287,1049465171377447046),(1288,125358889926855),(1289,1914089222441615402),(1290,113812742332567),(1291,968389382498762887),(1292,233649442471950),(1293,990912329109119178),(1294,1094495120471548054),(1295,128657491878086),(1296,1094498968963555482),(1297,129207314800838),(1298,819734300642762767),(1299,409875946682949654),(1300,73450766964291902237237460),(1301,225331384349017657608356577286),(1302,1585335794216992797),(1303,481935743771099215),(1304,68725584314442),(1305,225330477507074490447171829766),(1306,1099011915513651410),(1307,1053963273782313166),(1308,1558314196654440474),(1309,75264524642109967430238414),(1310,13356005721448725102666),(1311,7342524800849396482188),(1312,136905372786864),(1313,16174096433),(1314,7018293141067373108565363972071506),(1315,262466865186225991416331493382),(1316,68725584363552),(1317,1085494518957400233),(1318,1837514832757751874),(1319,5903665248452677296264),(1320,1139544862251368668),(1321,927843779967442966),(1322,68725382578205),(1323,963221926042033299858917703695),(1324,1855551773738893372),(1325,75264524642054433703165984),(1326,120410415964299),(1327,1139544312226996437),(1328,1135020366264647741),(1329,13893189767),(1330,8486475169637500305608),(1331,1035945575932575944),(1332,1842040971165237282),(1333,13208413754460270772294),(1334,4665484102188652691194402668986382),(1335,136904701575337),(1336,1121523315976364201),(1337,1121529913046130869),(1338,8560329705974331457736),(1339,1040455772629557383),(1340,9187573055923462799541),(1341,1139547611231781084),(1342,1121529911972389045),(1343,74961333870937287085711431),(1344,9298276039463033012434),(1345,132506923385005),(1346,136905573965977),(1347,986403780672577675),(1348,1612416766616289350),(1349,8117409665079062012051),(1350,1062978719844090062),(1351,1040450275608510671),(1352,136905372827879),(1353,13892698187),(1354,9187573055923462799573),(1355,1630427866926506058),(1356,12507189738243388162054),(1357,12175256455500821782571),(1358,1625828055736188962),(1359,599232500292500697545736077446),(1360,1067478468093370536),(1361,113259899133976),(1362,8634112174271495790792),(1363,132506923172013),(1364,1135044011470176468),(1365,1139544860908806301),(1366,12617969311018801094687),(1367,1135039063265132746),(1368,297139463225635075226660782120),(1369,7707625169460437423097580949667906),(1370,9335137998015014060238),(1371,2068998919981883390543564107759622),(1372,76473745650166571388862664),(1373,120410079993883),(1374,9335174027361923064008),(1375,118761684885527),(1376,12765709898993713274909),(1377,1139543212648267957),(1378,9335169527061367455961),(1379,118211594018951),(1380,7383693401798483610300883088785451),(1381,931039717331005828323848421448),(1382,1035947225669755014),(1383,1139536064882999453),(1384,76473450484245344258850973),(1385,1139543212715376813),(1386,9335146994218279608473),(1387,14020088509751939129436),(1388,86445796998760748584001558),(1389,4908912642396202648349303235002568),(1390,1058470170803527819),(1391,8892389103251701981326),(1392,1085494518957547718),(1393,1085494518957662409),(1394,9187573052624927908041),(1395,8966203116541158547657),(1396,132506990485703),(1397,1026938925829316761),(1398,14905532195049333653538),(1399,1040450275608436886),(1400,623996742166823858302160109778),(1401,12618090910408166268950),(1402,931043344219167655751412547668),(1403,1139544311555875029),(1404,1044962120432017577),(1405,972895730301067417),(1406,1044962121573015718),(1407,1139544311555596466),(1408,188030850195478),(1409,1058466873409249419),(1410,990912328638914717),(1411,8892371093253520957623),(1412,127008761258150),(1413,1139540462862295195),(1414,128656484958379),(1415,1040450275608019079),(1416,9335137998014275797193),(1417,1139543212648243401),(1418,1139544311555645621),(1419,136355549855927),(1420,63475173277808086433841299),(1421,8929215044004330766538),(1422,136905372827849),(1423,103367400792108542938767439),(1424,12618090908207934595091),(1425,118761685377159),(1426,563016480049299488),(1427,1135039612953878729),(1428,120960977158219),(1429,73148646153823890047664334),(1430,1026942225773822109),(1431,1139547611097555175),(1432,1288072926284996630),(1433,1044962122311057576),(1434,16711065689),(1435,32039633624114613744893962),(1436,1121528813668958384),(1437,136904500256983),(1438,1121523315976560841),(1439,1040450275608289415),(1440,8560329705974532849870),(1441,9187568539678377894089),(1442,136904500256921),(1443,136905372786904),(1444,136905372664009),(1445,1094495670428213395),(1446,139104932921525),(1447,1139544860908806325),(1448,1139547609687875765),(1449,1932092624492609558),(1450,963857191340261391),(1451,1612416766616059942),(1452,108208048433055081739894822),(1453,1139540462862180509),(1454,532359555005559852862892752910),(1455,136905372663977),(1456,7969754636150751019153),(1457,129758144053347),(1458,136905506881717),(1459,102266662387880),(1460,1094498968963309715),(1461,1085497268139040913),(1462,70730204155700334916419614),(1463,53199119357155448965939336),(1464,9335169527061702738093),(1465,1094500068475166920),(1466,1598806457971965986),(1467,1288047087694561297),(1468,1044962122311327951),(1469,1035947225669820618),(1470,163424407602926079720237907974),(1471,129206509420683),(1472,9298276039463032750258),(1473,596758130817680525437699489946),(1474,139104932790485),(1475,932356186828841099),(1476,120406858768467),(1477,921139219441970303187357958226),(1478,132506990256273),(1479,120410416398475),(1480,69521204585161304847884436),(1481,8412701696994047139994),(1482,13651153627726985224245),(1483,66496823744058005491163275),(1484,945858186396508249),(1485,129207784562827),(1486,9335169526511544508630),(1487,127007486197961),(1488,1058472920723677391),(1489,64383048328715367900954771),(1490,132506654736553),(1491,121510666248348),(1492,297140974714950986839901093940),(1493,13893156879),(1494,13208386729564038815782),(1495,409871001766641678),(1496,129207314800711),(1497,116006866083914),(1498,131951999180833),(1499,119857371365409),(1500,1121529913046376658),(1501,1121529913046393045),(1502,1094495119531794579),(1503,128653464518689),(1504,6174736416),(1505,1139543212648333529),(1506,1117020815256895700),(1507,131953610391664),(1508,113812742193227),(1509,139104396075184),(1510,819754099772031030),(1511,886441239347352598115571785826),(1512,544759813907237043329574289551),(1513,1089990971155439762),(1514,972895730905047175),(1515,1026919682631073959),(1516,1085494518957547689),(1517,100067437764751),(1518,136905574113449),(1519,113812943519879),(1520,13208337187767973437495),(1521,5903674262249538740366),(1522,136351656837153),(1523,8966104026902922125513),(1524,9335137988668561154249),(1525,1035927979517337616),(1526,139104932790453),(1527,1139544312226742453),(1528,1135041812513890484),(1529,1914089222441812010),(1530,116009685147786),(1531,133053457252406),(1532,1751958532116537354),(1533,32038452879353364712013834),(1534,6973711533054328791094),(1535,131953610326070),(1536,113261912399926),(1537,16644489368),(1538,1771076599854733115406),(1539,1094503917571096746),(1540,136355548889143),(1541,131955221250102),(1542,8043600130098720235574),(1543,208915598639157),(1544,213308745850914),(1545,122407096840658888262115334),(1546,222104838873122),(1547,7637771786870221488182),(1548,113812741644303),(1549,113260301787166),(1550,9298276039463033053394),(1551,1094503917571219669),(1552,981904030141407378),(1553,120960977551507),(1554,1139544860908757149),(1555,75264524660099074420359198),(1556,7637771781922016583734),(1557,166029477363753),(1558,601707171482019217629267410998),(1559,1121529913046163637),(1560,10551947455322220896270),(1561,1040456872476926151),(1562,1085496717980573866),(1563,131955221053470),(1564,202317723697256),(1565,1089970077414260850),(1566,76473487400254785128300658),(1568,118211392708743),(1569,9298276032309361516649),(1570,810742502202261534),(1571,8523328107792261324935),(1572,13355924648408021327914),(1573,1094503917571063974),(1574,1094503917638443174),(1575,13825949840),(1576,1139539913509134509),(1577,12483428465),(1579,119859250954333),(1580,1139543212648366256),(1581,73450730012249808406995078),(1582,8855491084563197567006),(1583,136351656951841),(1584,8634062630277010899082),(1585,8486321992267675230262),(1586,225331384349031170059056463878),(1587,76473745650166568704188588),(1588,65289927304997658451706002),(1589,990912328102027403),(1590,1062978719843827884),(1591,13577348635934797389872),(1592,136355146809450),(1593,8892141388778314014750),(1594,65289410570967669760229521),(1595,1472705668405592098),(1596,1121528813870096557),(1597,1139547610761617589),(1598,139104932831445),(1599,9335174030106943537182),(1600,86871619592222),(1601,1139544862318485692),(1603,990912328639144093),(1604,9187505489283728957586),(1605,7464223873909382567507512227364898),(1606,1135026963468754974),(1607,1094503917571219657),(1608,113812943659143),(1609,9298240006267967209642),(1611,1116991675178483832),(1612,65894353330339971014918343),(1613,129207314800775),(1614,139104395591853),(1615,128103306305670),(1616,124806650757288),(1618,1135041812513841332),(1619,9150404784419448447030),(1620,1099011914909573335),(1621,1094495120471548039),(1622,123615100178952994481725446),(1623,1012654900665982928595003260938),(1624,990912328102273181),(1625,1058466323049701515),(1626,125359158403271),(1627,1026942225505468566),(1628,120410617364555),(1629,8486430102296889712670),(1630,886441239347285044121161228386),(1631,1053941280395296874),(1632,1026919682631098536),(1633,927840490828922958),(1634,1035941176207327271),(1635,9187564043226314096808),(1636,1974501),(1637,139104933011688),(1638,963870386016215063),(1640,963872585443115031),(1641,8486186851288941322263),(1642,1121523316043743431),(1643,136351925338201),(1644,1630414672786972714),(1645,1117019163639873575),(1646,8966144560948835467414),(1647,1094502817254269129),(1648,1094502817254269082),(1649,12322888959833657655327),(1650,50179695630958817811905676715346771974),(1651,175929444237344),(1652,222109200908327),(1653,2914801757321091604502),(1654,623987674079266907793443209364),(1655,136904768782489),(1656,16711983320),(1657,8855211862487154671756),(1658,65289927304997659861041304),(1659,1067448230181216398),(1661,11143175551486863441958),(1662,1693419988130136137),(1663,1837537373685612610),(1664,6125540256393235927986283150114850),(1665,1085469776858718353),(1666,1094495670428459155),(1667,127007485730951),(1668,13356375013869389955087),(1669,1058466873409659027),(1670,8560329705972183736487),(1671,981886983817388059),(1672,136905574195431),(1673,9187518997880835539030),(1674,1085497266461548686),(1675,1026938926030594183),(1676,132506654941360),(1677,432),(1678,4026925088),(1679,117570471175457090184601610),(1681,9335137998015349260457),(1682,132504641413265),(1683,1139543211708489904),(1684,136905372541104),(1685,1139547611231649980),(1686,1121530462131003561),(1687,1612416773058781222),(1688,891425031574052344718489354278),(1689,13208954221050171277350),(1690,767614100285683726121861111835),(1691,503638508511097502809358106138729496510498),(1692,9335174031210683621558),(1693,9335151504965135564988),(1694,14942159955973921456143),(1695,950361788171845811),(1696,1139544311153205436),(1697,1121528812594897041),(1699,65289927079803932852248712),(1700,8892294512816187121750),(1701,8892109854235006476430),(1702,111829881547431942942285874),(1703,10604478497),(1704,9335174031210213507229),(1705,1139543212647915689),(1706,139104597016669),(1707,66497856761726133561598091),(1709,139104396075057),(1710,12683968544),(1711,1044962121707233446),(1712,8356649896470056066161191283949602),(1713,1010267275345448851108805279782),(1714,59485386977857125768472547715988111394),(1715,5132066196407620030196674308309199),(1716,136351656935452),(1717,3911088088881111302171),(1718,222849155601896803509655912454),(1719,63140865328790317749084123742456913954),(1720,34457706651298199509360650),(1722,113813010628679),(1725,13208332681419566997559),(1726,136905372278929),(1727,10552181672741024563231),(1728,122407096840658888262115343),(1729,1121530462466654360),(1730,138552290541681),(1731,65889777709046191922167814),(1733,1085496717980688557),(1735,139104395567249),(1736,12618469225971206258775),(1737,15089711400461669777437),(1739,1139531115671290037),(1740,136351656837136),(1741,11807033199946923212832),(1742,74962293209710562028486695),(1743,1135039057962598461),(1744,1342130966025822235),(1745,73450656238788712510881960),(1746,1842040975191941154),(1747,128654740119690),(1748,8043744286519219970071),(1749,12027736552154121953286),(1751,6383294111765278867592),(1752,76472675437228434505547921),(1753,6235720156976579199116),(1754,6309507128873035325576),(1755,37782363281650332834529314),(1756,9297978718315480530976),(1757,66196547657538609962229900),(1758,6678442016945168629896),(1759,118477903405421912725274630),(1760,1837537373685669954),(1761,132506654679185),(1763,1612413468081176614),(1764,113260301500449),(1765,9298240005716868702286),(1766,64684505060910222651138134),(1768,136353267761230),(1769,1116991675178483767),(1770,1116992775227015336),(1771,16107815098),(1772,139100905865373),(1773,7969952794534623781014),(1774,1080962878159519856),(1775,927821796849270897),(1776,1040450275608043655),(1778,1121528813870416025),(1779,113262181203983),(1780,136905372786737),(1781,13208386729564038815799),(1782,963849490866495503),(1783,1135044011470176487),(1784,10604445729),(1785,8855473044873370263623),(1786,1135020366264770638),(1787,1135024764043100249),(1791,9335137998015013798060),(1792,113812742217867),(1793,8670987639219748421766),(1794,1022435325195247754),(1795,1058459725174284427),(1796,1080981568514555993),(1797,117660227666009),(1798,129206508986507),(1800,117660227412057),(1802,1135024762164027481),(1803,1139531116342124698),(1804,9150548929847785488473),(1805,1117024663345430617),(1806,136353804664921),(1808,6494033124652764766344),(1810,166033839439910),(1811,12282167329),(1812,12483493921),(1814,126454441230369),(1815,711649014735487009),(1817,7416311777693990502540),(1820,203417369329699),(1822,1630433364417265706)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94654882511481 0x340261fc27d1875 0x85c2b54c2b9856 0xa6623386270532) (w 0x6636580190665 0x192214cc48f0531 0x15ae06a8183013a 0x214a62ac98f0261)) (q (w 0x6c4642c7f5064e 0x328e0bc80a6992b 0x2272667c66311a1 0x4ac0574cf992ae) (w 0x124c0714d018306 0x3572071c2c10c1e 0x9cc2208645192a 0x10fc4508bc31172))) (q (q (w 0x110421f85b314a2 0x1b641c28af48c1f 0x9bc173865d0eba 0x34743b083bb04da) (w 0x325431586671782 0x10a4236881f10ca 0x110421f86450606 0x128412d857c9a43)) (q (w 0xe140fd890f0a6a 0x305437986d706fa 0x290417288ab1822 0x279c37e83bb04d6) (w 0x23445e08d1d0e4e 0x221c3dd81b50ef2 0x348445f8b3b0922 0x1904322858f0606)))) (q (q (q (w 0x183c45c89d31166 0x11b440f88651142 0x6d621f84410852 0x3182250c3891445) (w 0x19ea307c163018e 0x1bf427b46418802 0x348620084ae93a7 0x22d26a2cc7f0fed)) (q (w 0x27a45bd4d598a22 0x27a650f8b3b159a 0x108204bc0970345 0x5043ec442195b6) (w 0x35ce2d58b1c95b7 0x23726bbc55914e9 0x12e40df83970276 0x23762d58b5a8973))) (q (q (w 0x189c2b18b850695 0x1cc0ca4b5b9992 0x21344a7882a9af3 0x7cc288883c9b13) (w 0x12aa6c6c5350a62 0x1bc2864d958802 0x3716200845a9b5b 0x69c03b8d1f0325)) (q (w 0x378e1a885309b9f 0x22726fcc6fd08b5 0x72c2bf45d38ba6 0x20c0cc4dfb838e) (w 0x6641e5845a9bfb 0xc9c3f44e0f895e 0x387e0d88e13908e 0x29a509ca130ef1))))) (q (q (q (q (w 0x43c0974e238046 0x132c22a4e2b8066 0x387c07386829c63 0x38d609d89d10fd2) (w 0x38c271bc5c51109 0x38ee3888e1f08da 0xf944428d49015d 0x3906046886b1c7f)) (q (w 0x390e4a8887f1689 0xb840198e35026e 0x29435c4033908e 0x4c2052c0df02ea) (w 0x2b40ba8e358046 0x292722c031015e 0x390c09b81390046 0x211c17080310066))) (q (q (w 0x5d47118136814b 0xc409c82e10062 0x5e43234e2385c2 0x19e471d80a71116) (w 0x387c07380230326 0x56c43e813b0fd2 0xb8401889d105ea 0x195a0bcc0a5108e)) (q (w 0x11c723cd1f05b6 0xc1c0ca81931472 0x38ec36486790e06 0x191c11a888b0996) (w 0x4bc06f81770d72 0x2024711846d02f2 0x4ec3f48e1f10b6 0x274417a815b10fa)))) (q (q (q (w 0xb8401880331062 0x2ba019c0a5108e 0x9ac170803102ea 0xc40bc812e814b) (w 0x211c01980a505c2 0xb84019826b1c8a 0x6468d4033908e 0x5d618b8dcc814b)) (q (w 0x4da0bbc1bd0065 0xdc09c80d50246 0xe541a54179837a 0x5e4011813685eb) (w 0x5e67218037037a 0xbd26e6c0d50305 0x38406a81230056 0x86c7218139026e))) (q (q (w 0x2b401b81bd10fe 0x27440bc8037037a 0x388e719834a82f3 0x21fc035818101c2) (w 0xcc423817902ea 0x24944a84e3b837a 0x5e40de8e438d72 0x11141614e459c76)) (q (w 0xa4c72280390696 0x6140c08065125e 0x21fc71d86b901be 0xcc423817902ea) (w 0xc47224033837a 0x27472140338066 0x48c06a818100d6 0x27440de802305c2)))))) (q (q (q (q (q (w 0xcc423817902ea 0x4c42368bc08587 0x6140c084c5013a 0x5e40ba81bd1c3e) (w 0x5d61618033108e 0xd2a161c0311c81 0x21ac71f82e18072 0x1ac161892f0112)) (q (w 0x38406a80df0d72 0x5e4019817702ea 0x772019c87f037a 0x14e430f41758196) (w 0x5e601987ae82ef 0x2962161c9e70ef1 0x391a52cc5910cce 0x262c3418309060a))) (q (q (w 0x38fe5a288ec9c77 0xcc3e581411c75 0x216c40482dd0f5e 0x2d54720c8311c3e) (w 0x390e4e887e900ee 0x25fc71d813d1345 0x216c40489c31106 0x38ee0f982731c3e)) (q (w 0x38ea722c9c30a35 0xcc3e582db05ae 0x1bc41882dd0f5e 0x21ac03e807716aa) (w 0x21f44e887e90106 0xc9c5aa4e3b9c86 0x65409f8d1e9c87 0x216c40487e914da)))) (q (q (q (w 0x195c19388311c3e 0x198c01987cb0612 0xb6c16b86a30f5e 0x9cc13386c705ba) (w 0x14a470f8809108e 0xce71d883103e6 0xce01983f30f1d 0x5e63e582dd02f1)) (q (w 0x1f2e4188e1f0fda 0x30cc1ec4a6d84e6 0x274472087e89c77 0x2ae447986229c83) (w 0x1a9426f83450c0a 0x21ac720887d1c76 0x20c4037808300ee 0xcc44085b310fe))) (q (q (w 0x29b444589d10fd2 0x387c42d8809014a 0xce13989d10fd2 0x292066c0cd0545) (w 0x27443f4803316aa 0x387c139880910b6 0x2960f28c668067 0x18a2342c20f0d09)) (q (w 0x18544a849d1968a 0x2d561638d3094db 0x169428e8a9112a1 0x319e01988850a2e) (w 0x190c35c860712a1 0xc5401988850b4a 0x2d1a720c8470d72 0x29b44448d1117e2))))) (q (q (q (q (w 0x319c28e8033110a 0x14740198d1297e3 0x2fc40f281e10502 0xc340bc41e192a2) (w 0x5e64188e1f0666 0x78463387cb1115 0x14744a8855913e6 0x39020f0c033110a)) (q (w 0x2f2c493822b0436 0xcc44288471396 0x37b413249f383c2 0x1ebc018802e97e3) (w 0x24bc16782dd01ce 0x1e3c4d080b10516 0x20403a826f04da 0x98c299806f00f6))) (q (q (w 0x1a841b98203054e 0x15642b186b903e6 0x29b4444856512de 0xcc44288310a8e) (w 0x346c35b8665110e 0x80e43587790e4e 0x171413587cb17e1 0x884117822b0406)) (q (w 0x222c0198885108e 0x21ac68d866513e6 0xeec19686368407 0x199c3b58c150dae) (w 0x1f2c6f6894e86e7 0x14d4214834f06e6 0x1ae40f9834b054e 0x22242b2896f0ac6)))) (q (q (q (w 0x216c404854714da 0xcc442887f1062 0xd3e44587790e4e 0x1e3c03a80191c25) (w 0xdce2e2826b0f96 0x387c42d8809069e 0x21ac68d89f31116 0x163c0198885186a)) (q (w 0x80e0f082030b12 0x181c63d85bd13a1 0x22044b7853c869f 0x1d4133894f03da) (w 0x1ebc1a78d490f1e 0x9ac16f888905ba 0x346c332888510fe 0x37ac4b7895080eb))) (q (q (w 0x1d42e2834f8a8e 0xcc4428831108e 0x1c9c44181e1110e 0x1d643582030ef2) (w 0x221c019834f1061 0x222c1b987790e4e 0x80c4418d1b00ea 0x387c42d880910d6)) (q (w 0xf6203ac033110a 0x1eba0f0c53f17b6 0x21fc41882dd19de 0x2542101c8310d4a) (w 0xcc44282030ab2 0xdce3928776869f 0x14fe44388831bd6 0x16f64188bab129d))))))) (q (q (q (q (q (q (w 0x1a963508da10329 0x34f460980f30325 0x24543f486a500fa 0xa9c60a8c110d2a) (w 0x170c3c785a70d72 0x16f4135827104da 0x202453688890aca 0x24142b88e1f10b6)) (q (w 0x14d41a68a2310fa 0x346c03a87790e4e 0x7cc10185470a7e 0x22141a788811062) (w 0xe6c50940758066 0x221447389508407 0x25421a7c0750066 0x221418c85ab13ea))) (q (q (w 0x14fe42380750066 0x169e2ec82fb0979 0x16f61808b0d097d 0x1a9603a85f912a1) (w 0x156c4a88ccb00e9 0x178428d84390696 0x1d4322887f0bbe 0x221435286430b4a)) (q (w 0xd3c35c46a58066 0x211c3528295069f 0xd3a352c53f00ea 0x211c29f86a5062a) (w 0x52605c8148869f 0x1ebc43f8b450c45 0x14fe418895105ba 0x17f42fd823d0d71)))) (q (q (q (w 0x22142b280750a7e 0x253a11ec03312a2 0xdcc299453f9c86 0x14fa352cc2f0a1e) (w 0x25bc0f986a51a92 0x151c42380751062 0xcc442823d04d6 0xfc43a0407592a2)) (q (w 0x189c0eb846d1782 0x222416d82d70616 0x5e416f8d1d0f1e 0x20c470f885b1012) (w 0x199c361826b00ea 0x38da0bcc34f1116 0xce0bc80750066 0x1b6203ac3b50745))) (q (q (w 0x23420bcc46f08e6 0xd3e1a9823d96a6 0x7ea29fc5e90ee9 0x32d41ec46a59456) (w 0x14540fa85368f1f 0xc5418c8ddc8f5f 0x20260d387ec8f97 0x1faa161c2c30afd)) (q (w 0x20c627b84591b52 0xa0e0ed81d90505 0x20f43fa8c9504f5 0x21ae5e18b5a8feb) (w 0x272c6ff82471795 0x21f66678194848f 0x4d2347c0c30d1d 0x6f463a487f806a))))) (q (q (q (q (w 0x22266818bca9103 0x2812445cd531795 0x239e09781330722 0x28609a80a10265) (w 0x602497c26b1a45 0x5cc651495182a6 0x1814508862682e7 0x20c1e6496f8c42)) (q (w 0x27ce03985da93a3 0x2aea0d6c1ad16ed 0x252c13d4a11872e 0x10dc3114a1381fa) (w 0x2f045c484569457 0x3712536c7771292 0x92c1194abb86a6 0x1e1c054424b8152))) (q (q (w 0x10ee21d84268f0f 0x22f2586cd9f0665 0x9cc43a4b5384e6 0x2cc44b689d096ef) (w 0x1a740ab8b9692db 0x1fba5c4c1a51a9e 0x17f46884b978106 0x30d64a4877697e3)) (q (w 0xb6102802d1215 0x11aa102c3f703f5 0x242e1b5841d022e 0x18161a286051a75) (w 0x6fa633c47508a9 0x81263ac345081a 0x2cec5ad420586a6 0x32d60468bde9947)))) (q (q (q (w 0x1782550c5251541 0x2142677c5ff0826 0x353a689c26704e6 0x16ac5694d239c2e) (w 0x42e087810a9a77 0x38a6a4c5f90bb9 0xd2430240e38886 0x18164a68a368887)) (q (w 0x183a42ec94d10b9 0xd2463a460f8012 0x282e6648a0a929b 0x1ac256cc18d15b1) (w 0x6ac4c146b1868a 0xee1a2803a9307 0x20c2367c3390d9d 0xce43604831889a))) (q (q (w 0x1b061968d6e8673 0x65c33c86c30665 0x14630a805098eb 0xa621a3c3471a2d) (w 0x373c0ca42998226 0x354e2478caa9a2f 0x35be1ec834d08b5 0x32826cfc5610a35)) (q (w 0x12f218cc319062a 0x18ee31e863b1616 0x191231ec26d0d09 0x298c3fe46858632) (w 0x10cc40989669617 0x36a603789669027 0x20ca546c5b11519 0x22626e2c7b101da)))))) (q (q (q (q (q (w 0x94c0c247db8fb6 0x1ea4176885484a7 0x107414e85e49b9f 0xae615c88989bdb) (w 0x1f7a6ffc2a9051d 0x25846958a7b04aa 0x6940c38d4e94f7 0x38de08386489c27)) (q (w 0x21ea720c8db1a8d 0x20c43a4e438996 0x41c0674e478fe6 0x1f1c18688569c93) (w 0x39363008c249c97 0x1782721ce4310d9 0x7ea727c41f053a 0xba40eb4e5186a6))) (q (q (w 0x130a729c7010dae 0x1cb20cdc4bf0336 0x163272ac9230da2 0x1a722c3c5871542) (w 0x37cc43a4e578652 0x20dc07e87ee9be7 0x20dc07887b49cb3 0x7ea078ce5108ae)) (q (w 0x17f4171495592aa 0x111e0d5844685c7 0x25406181d30bc9 0x1b341d68467097a) (w 0x115204ac9e50832 0x90432b49e59b82 0xccc1068637181e 0x5b61c1816c9b83)))) (q (q (q (w 0x1974069823f02e1 0x34e1a186d90cda 0x11b423a8cab108d 0x8fe06a895082e3) (w 0x116a1a1ca05168d 0x16ac4f6466d91ee 0x1fcc0d387d491ef 0x25463748778834f)) (q (w 0x23e41ec80590579 0x1462d4e5b91ae 0xed41de857898b7 0x84410485329cbb) (w 0x398628c84b29cbf 0x398e207848908cd 0x3502732c365003d 0x27840a74d4189ca))) (q (q (w 0x1d9458382009ccf 0x18043228e670832 0x23dc2a189891942 0x2f0c1b2855b15c6) (w 0x21322a1c9590696 0x20e247bc84f0a22 0x12841a5495998c6 0x1ccc2ab48f391e6)) (q (w 0x399e37583cc98c7 0x1ddc2bb87251af5 0xd4c4a883cd0d42 0x39ae34c82269cd3) (w 0x27ba736c5c513f9 0x38fc6c14e6f872e 0x6cc3644e718bf2 0xf610e803c9ce7))))) (q (q (q (q (w 0x307e60f8c8f0695 0x39d604581090345 0x39de13880730031 0x92a73cc4370261) (w 0xc343e8424b9b4e 0x1cc3f94da7915e 0x8c4ce47998f32 0x6f42c18622933b)) (q (w 0x346a09ac137026a 0x1ffc3c585839cee 0x214273dc7e31086 0x158c09a8c5398a6) (w 0xa942fd834b0726 0x2d1431386230576 0x43c16a898d000a 0x7fc0164135864a))) (q (q (w 0x16a2016c13503f2 0xf641a6845901de 0x65c03784f50dfa 0x1ea47058cd10fc6) (w 0x4d60168325108e 0x4d20ffc32518a5 0xb46f888d10cc6 0x2cec5ea41358652)) (q (w 0x7fe0ff8cc9026a 0x4d60ff8c410269 0xca42f7836d1231 0x3841b1849483ff) (w 0x7e47158b61005e 0x17bc6de8daf000e 0xc40ff83291a9e 0x4d40d28e57011a)))) (q (q (q (w 0x10f473c402f821e 0xd8c01a8394821f 0x7e608e8a0c806b 0x2f02017c02f1c4d) (w 0x1bc50941ff89de 0x307436642a5869a 0xe4c10e856e85ab 0xbac30d8816843b)) (q (w 0x21c0d1439385ce 0x32844ae44ef829a 0x343429e456f97ae 0x24664b38032902f) (w 0x396c4f08c8f1409 0x188a4c6c14f06d6 0x314e1a58c1d8bf6 0xd14243840f14c9))) (q (q (w 0x13be0dc84ee991f 0x11aa0bbc17708c5 0x17742f08539018a 0x14344f38d088a73) (w 0xb7441e4d098ef2 0x32c23ddc7bb064a 0x1eec4294cb189c6 0x35f461e85c28f77)) (q (w 0x1206240883c987b 0x30f66be8c3f1879 0x11f45e084c71499 0xc94151447d87ba) (w 0x1ac06a80df0b7a 0x6f40ad8187030a 0x29c0be81388b7b 0x2cb45e0803908da)))))))) (q (q (q (q (q (q (q (w 0x6f44e185bd098a 0x345c09e864e8b7b 0xc245fb82db0cae 0x1eec45085bd0fae) (w 0xabc18188d10cc6 0x1f403b806f1316 0x346c00c808310ee 0x207c64a827310ca)) (q (w 0x82467d45bd90a6 0x12ba526c69903ae 0x19645fbc683016e 0xf5c1cb8a4d1826) (w 0x24fc46887090ae2 0xa6458b4a4d8ef2 0x3d441e888712ce 0x32540a1868301e6))) (q (q (w 0x12b214cc8950f76 0x50413185bb0aea 0xc441048211099a 0x1c2452688b303ae) (w 0x1de449f866111a2 0x1dc037898b055e 0x64041887700fa 0x325413988651a36)) (q (w 0xa0a188c6bf103e 0x4e4056803501aa 0xd2c5e0803908da 0x1b640328429098e) (w 0x6f41f7854719e6 0xc2412187d70b76 0x1eec4508865046a 0x1de4330898b0b66)))) (q (q (q (w 0xd664a827307d6 0x5e4729843115ad 0x38c42658cfb0706 0x75c188820905d6) (w 0x24fc4688717006a 0xfac44e89570ef2 0x196c44a898b055e 0x34f434c807d00ee)) (q (w 0x20c43b85bd0532 0x346c00c85b300de 0x207c64a827310ca 0x1c240a18bf6806b) (w 0x188c45f428391a2 0x221c5c884750892 0x1c3c65a8c410696 0xa0c44a8a5d1322))) (q (q (w 0xe5c1ec88a10162 0x11b464a87bb07ae 0xb7c028883c8533 0x221c242836b06da) (w 0x2302188c7bb024a 0x22fc2f98b5b0eea 0xd041de831118ce 0x11b41c1850507ea)) (q (w 0x234438b88b9192a 0x2d4442943118786 0x230457a88bf187a 0xd445c890f0996) (w 0x13143bb87630dfa 0x3254468871708aa 0x1454121857c8683 0x14d42988261101e))))) (q (q (q (q (w 0xd04443836b1156 0xeec1fa833f070a 0x1bfc37a831108aa 0x438f875b0dda) (w 0x1c5c04d8d3d0c9e 0x279c3bb872511a2 0xf5c1cb83c30ef2 0xabc01a83d9069a)) (q (w 0x6403e80771a3a 0x207c64a8d1b10ca 0x221c07a84588623 0x225452e870f1882) (w 0xc4405882830532 0xe5c46886fd192a 0xa661ec834d07ae 0x13fc3eb8c8710a5))) (q (q (w 0x1bd437b800100ee 0x219440f88950816 0x22ca188c3f7192a 0x2f2c2e1825d1c7a) (w 0x132c25188c1032a 0x3d407d842d0622 0x1bf4331845903f6 0xf5c1cb877913ce)) (q (w 0x131413583d9069a 0x3254468871708aa 0x2ac03283b28623 0x23043eb8bcb037a) (w 0xf5c24f84cb099a 0x261c1a5433f8f76 0x225452e83418e1e 0x221c1b6835f067e)))) (q (q (q (w 0x325445084550622 0x1eec1ec88d10e2e 0xa6413580351172 0xdb41af83408623) (w 0x36321a0c7bb1142 0x22ac1bc8547005a 0x2d6c520899b033e 0xd044438475117e)) (q (w 0xd3452e89c31166 0xb623687bb07b2 0xecc18982931705 0xdc032870f1876) (w 0x352c05680ab0062 0x4ec0a087d7037a 0x225419f84ad10a6 0xa641358311005a))) (q (q (w 0x1c243dd83d7072e 0x22e43bb872511a2 0x354050402d806a 0x198c3dd8c310fae) (w 0x224046870f11a2 0xb4037850d01ce 0x2cb40c14299992a 0x3540988881013a)) (q (w 0x2dc46ea4311837a 0xec1928d2716b6 0x278c1e7834b09da 0x36406080d70986) (w 0x225418888530142 0x22e43dd88a10532 0x224046870f006a 0x346c432801904d6)))))) (q (q (q (q (q (w 0x4ec28680e7103e 0x3254016806f032a 0x27c2050c8d10cc6 0x228451688c1036a) (w 0x15aa06bcc9508da 0x131406b87d7037a 0x4ec050846d08aa 0x654387826b01ce)) (q (w 0x23404480190a1a 0x219440f802d00de 0xd445c8c950f76 0x234438b86631a36) (w 0x87c0708bc4805b 0x36f40358c3b1c56 0x6f40188025015e 0x6f468040258f76))) (q (q (w 0x1c3c01280ac8143 0x1eec0de80d50256 0x1b5c214834a804b 0xb9c0978c150072) (w 0x1fd40508065004a 0x236c5a28887117e 0x1404073818d1142 0x346c432801904d6)) (q (w 0x20c0ca813b103e 0xf743dd81bd0cc6 0x1314016887707c2 0x3254468871708aa) (w 0x1ac01d8c3a804b 0x2b4057834b004e 0x9e0de88a10062 0x1c3c03282e1015d)))) (q (q (q (w 0x35407080df004e 0x22840128133004f 0x140407380351172 0x346c432801904d6) (w 0xb443b8083103e 0x963dd81bd192a 0x4cc0de88a1004d 0x1eec0de802508da)) (q (w 0x140407380351172 0x346c432801904d6 0xb443b8083103e 0xc140314025992a) (w 0x136460a866901a2 0x32b432c864f0db2 0x27441be801b07ba 0x9e09f80b304da))) (q (q (w 0xc3431a843101a5 0x15dc29b4063981e 0x7cc24040a184d2 0x346445988ab0142) (w 0x18c46089db1796 0x2f041f083dd078a 0x9c1cb84bf098a 0x943eb8141112a)) (q (w 0x9ac137813b0166 0x20c2808019032a 0x24fc4ab802d10ee 0x19dc33186eb0e4a) (w 0x1ddc3bc889d1a36 0x2284432881f11a2 0x26c3dd8c95024a 0x1e6a012c0351172))))) (q (q (q (q (w 0x219464a80250b06 0xe5c51c4025903e 0xe1c30d8ab0804f 0x94642402d8422) (w 0xd61de85a0804b 0x383a02fc05f0c8d 0x2f02031c40301ea 0x75c3a086d708f6)) (q (w 0xbac13b83f107da 0xffc2ea409b85ce 0x1cfc32786d30512 0x16dc2d187430e7a) (w 0x11c00b8241041e 0x2eb4134897f0702 0x1de43938d1b0cca 0xb0c1dc889d0ea6))) (q (q (w 0x17a452c40a18a22 0x34e1b58e5a81a3 0x9206bc75b1715 0x114425540d99896) (w 0x1324405412b8a0e 0x1ebc63241b5898e 0x1a3452b83cd0736 0xf841ee85091016)) (q (w 0x23443bc87090e4e 0x87e1a983f90802 0x9de6f883271c51 0x2452144cb3b18a5) (w 0x12c40124299869a 0x138459d8a2885c3 0xc464808024860b 0x2faa04acc1f0129)))) (q (q (q (w 0x99a19fc8c907e6 0x19fc49f81ef041a 0xd061a68bc8841b 0x2eb21b6c19f0efd) (w 0x179401243bd8a8e 0x15b41c58a1e879b 0x143c2e683cc879f 0xd0429b43ff87ee)) (q (w 0x120649580248893 0x92242c55f1abd 0x29e42b744ab98b6 0x20c43e44b184a2) (w 0x13fe0db800e8993 0x133e267859b0ee9 0x28d2031c14300c5 0x922b5caf10c06))) (q (q (w 0x2d5c313456d92c6 0x106620c80248aeb 0x9214ac2950049 0x17f40124297852e) (w 0x168e30080248b43 0x922dbc5df0049 0x178401245bd8bba 0x146628c80248bbb)) (q (w 0x922efc5c90c21 0x172428b45e1923e 0x175e2eb80248a2f 0x109a151c5c90545) (w 0x17e401244278b92 0x17e62ff80248bcb 0x92207c40f0049 0x105c01244138826))))))) (q (q (q (q (q (q (w 0x10962e48424882f 0x9220fc41f0049 0x1764012441d883a 0xa862e482a08bb3) (w 0x922fdc5fb0049 0xa6c012429d853a 0x17f650180248537 0x25ea28ec5c90a39)) (q (w 0x288401245ff8b92 0x180e54080248c03 0x92308ca7d0049 0x2a54012461b95e2) (w 0x19a657b80248c6b 0x9235fcae70049 0x2b5401246ed91b2 0x1bfe41080248def))) (q (q (w 0x92387c8250049 0x2eec012473f94be 0x1e6e57280248eff 0x2caa3d7c8c50049) (w 0x172458d47bb8b92 0x1fd65b980248faf 0x9240fcb650049 0x17245624821977a)) (q (w 0x20f65f38024904b 0x92429c5c91685 0x2d2c01242f785ee 0x21de4ba802490cb) (w 0x92443c91d0049 0x30bc01242f985f2 0x46e08d8024912b 0xafa450cc2d0049)))) (q (q (q (w 0x258401242bf8b92 0x22ce5c080249157 0x9245cccab0049 0x17245b848bf9952) (w 0x23164fa80249183 0x183246ccaff0049 0x17242d6460d8b92 0x240666580248b5b)) (q (w 0x923b9c7730049 0x3374012491d99c2 0x24ae58a8024923f 0x924b0ccdf0049) (w 0x23b401249639a56 0x25d66a8802491db 0x924bdca730049 0x34e401244238846))) (q (q (w 0x27c660380249323 0x23ea4facd050049 0x28d401248fb8b92 0x15a62b480249407) (w 0x922510cb690049 0x21a401242498b92 0x1d5e2e4875690d3 0x92516c5c9153d)) (q (w 0x53c01244b38966 0x23f647e8024829f 0x92514ca290049 0x172407149439286) (w 0x28d66d1802481c7 0x92210c5c90841 0x352401248039006 0x25ae4b58024949b))))) (q (q (q (q (w 0x9252bc5c91949 0x31340124a5f9c7e 0x169e2d3802494e7 0x2f4a53ccbf10049) (w 0x354c0124a7d8b92 0x2a5667780249503 0x9221dc5c90875 0x2ee4012490b9216)) (q (w 0x66e2e4819a953f 0x92558ce4d0049 0x29ec01242e385c6 0x5c60b8802494f7) (w 0x92562cded0049 0x26340124ad59c9e 0x150e2a18024931b 0x9256bcd410049))) (q (q (w 0x39840124ae59ce2 0x14e629c802495cf 0x92578cc1f0049 0x28740124af7983a) (w 0x2bfe7318024943b 0x92066c5c90199 0x323c01242d585aa 0xa2614480248b93)) (q (w 0x92182c3050049 0x2fbc0124095812a 0x12c62588024962b 0xaf2012c56b0049) (w 0xaf600480051676 0x2fca2b5c1e911e1 0x225a478c7790a22 0x80c4244b1b88ea)))) (q (q (q (w 0x146c4bd4203908a 0x8b44264a7994f2 0x15245d64b2b909e 0x21346f5882a9687) (w 0xfbc13c4b4b909e 0x2d9662b8bc084f3 0x1fc25b4c759085d 0x2f020d4c7d30352)) (q (w 0x2dc623687d3898a 0x2cea5b9c8f31801 0x13345e04b81906a 0xdac61483d89707) (w 0xf941f9882f0f12 0x236c17687a69717 0x2e045c8c83f106a 0x2ee646d8c029703))) (q (q (w 0x1f1423681b314a9 0x286e50d87d69777 0x2ef651b84370f75 0x18741be85cb03f5) (w 0x171432e854709b2 0x15f42bc826b046e 0x277418183970666 0xd1422084370c8a)) (q (w 0x234437e86670ec2 0xb9c175877913ce 0x25622e5c4c508da 0xe244c7857903c2) (w 0x1f5c1a58bc5072e 0x1b2c4f38bbd0b96 0x20e428b8d1b0ef2 0x20fc4128b9d0b1e)))))) (q (q (q (q (q (w 0xcc41a882d0ff6 0x133441984c51702 0x25644f741e18f8a 0xd2c1cb8b3d163a) (w 0x145c41c88350fae 0x9ac52089588713 0x163c19983970af2 0x10dc4cf830313ba)) (q (w 0x279c1c483450886 0x20e433387790d86 0xe265c0883511e6 0x2f0c1c48b811779) (w 0x1334419883b03c2 0x78641a84c50f8a 0x16e41c4cd5d0c8d 0x25641cb85790b1e))) (q (q (w 0x2ae41a28b3d0fae 0x145c41c85b3106a 0x3472221c77913ce 0xb9c13c865d0612) (w 0x23cc221883f05d6 0xf941f7882f09b2 0x20d441687fb03c2 0x20cc26a84c51702)) (q (w 0x1f140d987c5099a 0x1f140d98bc083c3 0x21020f0c46d03c2 0x2bca0f0c1e11776) (w 0x2cec6014279986a 0xcc6668a6c8887 0x16e441a84428b73 0x56c23687a70356)))) (q (q (q (w 0x20d446d444383c2 0xe4409745b98886 0x10dc212849501aa 0x29b426280e7190e) (w 0x7840ad846d1782 0x110c0d8812f8066 0x20d42218b450b72 0x6540238d208887)) (q (w 0xdf40da864f028a 0x9e407a80fb1782 0x125646887090cc6 0x234437e88310362) (w 0x11b441687fb0066 0x20d446d88330fc2 0x38e0718c248b73 0x4ec34180e70939))) (q (q (w 0x2a2c53e80e3030a 0x6ac22184990636 0x78441a834b0f4e 0xc6c32284410bfe) (w 0x20d459d84c503c2 0x20cc3d389830066 0x6ac2368bc10886 0x1e9c0d58db90f4e)) (q (w 0x11b422188330b72 0xb4a071c82b0fc2 0x4ec43e41ab92b6 0xfbc30c82b485a7) (w 0x199c3b587751782 0x16e61088db68887 0xfac2dd8443070a 0x110e33387471a3a))))) (q (q (q (q (w 0x36622e5c9610b7d 0x36744f945ff87ce 0x215419387f701fa 0x9f433882df0f3a) (w 0x138c2d582c504d6 0x16ac16280330b86 0x276c2e581e713b6 0x16ac56985ab03ce)) (q (w 0x2af42b185c68b97 0x79c2e588c5049e 0x35cc4ed424f8b56 0xb1c2e845c783ce) (w 0x171e2e38d3a8b97 0x93c2e383231181 0x171e18f88c0849f 0x28523ebc06f129d))) (q (q (w 0x1a742df819d15d2 0x53c4c6827d1416 0x79c46086470b86 0x162c28d48258b56) (w 0x1644f688c10846 0x61c0d18acf00ae 0xc9c0a68069053e 0x1a62d581e703ca)) (q (w 0x1a42c5cd8f0ce1 0x694127882503b6 0x239c0c24069858a 0x363c33880d50296) (w 0x20960d289b103ce 0x2b3c64883e70f19 0x79c6cc867111ba 0xc9c0b4487d858a)))) (q (q (q (w 0x39d4045803116de 0x1a4001887d04fa 0x6944d8824f104a 0x76c0338be480d3) (w 0x26c403481090206 0x1a72033c2c5034a 0xc8c03385ab171a 0x1a60d987c680cf)) (q (w 0x23720b4c56316d5 0x16ac0f38169159e 0xc9c0db878a82d3 0x19c2c581690d3a) (w 0x79c6b98ace80cf 0x2ba4570432391ba 0xb6c16b86bc8b17 0x346c3658b8d1b36))) (q (q (w 0xb1431582df1046 0xc8c0b58067046a 0x38445b243238b56 0x2d54217482590aa) (w 0x1a2432e87590e66 0x359243ec2d705b6 0x3472460c1f304de 0x19e64e826b00ce)) (q (w 0x93c321844509d1 0x19c18183230c8e 0x39c13c40678b56 0x1cd43248e1f08da) (w 0xe40d28b151c6e 0xa5c2ee424f863a 0x18e443183f70802 0x2edc262824f0b4a))))))))) (q (q (q (q (q (q (q (q (w 0xe47208e1f09c6 0x69434e85ef159e 0x27c2e2424f9be2 0x30c0c083d7079e) (w 0x24945f481370e96 0x16ac31f83b3001a 0x35427180090b4a 0xa5e5678d250072)) (q (w 0x27b42df8b1d1265 0x2b3c0d28d25052e 0x37c406a869d0bde 0x9f4710424f849e) (w 0xa5c692800c852f 0x37c45678039049e 0x353c0d2869d0bde 0x3e0d7800e849f))) (q (q (w 0x1cbc3ad85f51595 0xfe410f868b0dae 0x2db43b083dd0802 0x2fa433386eb1b92) (w 0x18ac63982a711a2 0x1fac3ee87e50b66 0x2c4c236869d06f6 0x263c6f8848d1c3e)) (q (w 0xa5c6a284e3098a 0x13941a58df10072 0x6c40d28d4f0d3a 0x251471a8098835f) (w 0x2bc056817d00ca 0x2b439a8c72815b 0x1a746f88039035e 0x6c41a5824f034a)))) (q (q (q (w 0x2b62f78d4f09ca 0x5f600184f30a75 0x29c51f839108c5 0x143c2f388be835f) (w 0xd3441b8a6b11be 0x2dcc41a87af1452 0x137c20c8b111076 0x1c44391883513b6)) (q (w 0x131422a87150ec6 0x247a10fc83f0356 0x21dc18884b3018a 0x20ec3c38788849f) (w 0x14c41a83e507ce 0x1ff41c6882f00b2 0x2e0445c87af107a 0x221c30085fd0696))) (q (q (w 0x146c1278311053a 0x169c45f4297906a 0xc8e41a824f0622 0x28a43fe8cb3052d) (w 0xa7420c8b3b1172 0xf3e41a824f0622 0x32dc48280e70325 0x22e423684550e36)) (q (w 0x5940b088a10fc2 0x20d412784190356 0x87c14b4161898a 0x1d94015846d0a82) (w 0x20d448f891d1172 0x106437f83cf0c06 0x32cc0be82968057 0xa7420c802b0ffa))))) (q (q (q (q (w 0x1bfc41a824f0622 0xac09d81608057 0x305c4fc402b8646 0xac20c8a8f0a36) (w 0x5865c08a1d1172 0x30c3fe8cb31055 0x10645c08a1d1172 0x4544b687e082fb)) (q (w 0x17f41cb83ad03a6 0x22e401581ab02fa 0x287407387af069a 0xae0b0882f1702) (w 0x1ff4543839712d9 0x20ac193860f0fc2 0x22e420c81ab0056 0x287407387af069a))) (q (q (w 0xae0b0882f1702 0x169439f858b0695 0x143c50441618a32 0x87e3988aca82fb) (w 0xd2c21b8c871055 0x2f04262883503c2 0x15e214bc46d0356 0x20dc4ac88f11536)) (q (w 0x20ec37185911072 0xdec59e8aa91016 0x20bc315882d068a 0x23cc14b85171072) (w 0x227439b83bb105e 0x20cc5e084d3106a 0xa5e0d5846d1492 0x9ac19982e91b6d)))) (q (q (q (w 0x6ac41687fb1482 0x1552191c6670d86 0x3c41a783f7160a 0xf8441d8323106e) (w 0x2924419829707ca 0x6ac5e084c503c2 0xcc3bb894908da 0x20d45a287a71676)) (q (w 0x2c7c1fd84dc852f 0x28ec416883701e2 0xf8441d8bc30a2e 0x5ac23683c307ca) (w 0xcc5a283bb03c2 0x3c642088351676 0x29042ac8517102d 0x210441a8bc30647))) (q (q (w 0x145c6b343cf852e 0x13dc14c87e087f3 0xa6647988331306 0x20ec1f9878907f2) (w 0x2cec01984c5079e 0x210441a8b450f4e 0x252414b80f1105e 0x6ac2368bc10eee)) (q (w 0x2cec14c8032879f 0x20bc41a8b450f4e 0x1ddc4a4829701e2 0xa660d5846d1782) (w 0xfe641a849f13d1 0x12ce1fd84351259 0x137436b840101ad 0x1e2414c89590966)))))) (q (q (q (q (q (w 0x5ac41683ef07e6 0x6ac5e083bb03c2 0x18543bb875508da 0xa5c41a8b3b0066) (w 0xe146f140d7879e 0x256425984dd0533 0x35c41d8bc307f2 0x3c441783cf106e)) (q (w 0x2cec01982971082 0x7840b58835105a 0x11b40d58bc10776 0x35e3bb87251292) (w 0x174415484050519 0x1b5c65386ab125a 0x2564259829909ba 0x7840b5882d106e))) (q (q (w 0x11b40d58bc10776 0x3c63bb87550e4a 0x1cc45658db701a1 0x18741c282110dae) (w 0x20b43fd84d3194e 0xa5e41f83bb08da 0xcc14cc4011245 0x127c294882f13c2)) (q (w 0x1d04653821e879f 0x2ef210fc83f105a 0x1374214834b15c6 0x14a428b80d7043e) (w 0x20cc41a882d0786 0x1d8c26281e102d6 0x20ec5e083bb0eee 0xfe623681ab07ca)))) (q (q (q (w 0x10d42168e551595 0x202c36883ce8967 0x204c01984b309ba 0x1ddc3b189490776) (w 0x18ac5e185171782 0x6ac416852908da 0x20bc0f0816b106a 0x1d8c10f43cf8b66)) (q (w 0xf3c4208bc10eee 0x6ac294846d0b66 0xa5c41c43cf907e 0x14a4524883311e6) (w 0x6ac5e0882f106a 0x35c3bb876308da 0x20cc097882a852f 0xfcc3c48499037a))) (q (q (w 0x4be0d5883b03c2 0x4bc0da86d10531 0x25245e0882d0066 0x11b40d583ef0eee) (w 0x193c0da412f9076 0x65441980eb028a 0x1bc3f088f30a1a 0x24543d385170162)) (q (w 0x236c47d8b8b07b2 0xfbc3c4812f06d6 0x234406b866307e6 0x1fec294846d1782) (w 0x20bc41a81ab105a 0x365c41940eb9076 0xcc5e684f7063a 0x171c3c488131b86))))) (q (q (q (q (w 0xdec1f8837d0a2e 0x252442083cf1786 0x1ddc06b829701d6 0x78441a846d105e) (w 0x3ac1f083f881d7 0x2f0c10f8840825f 0x35c097876307c2 0x11b424f8bc10eee)) (q (w 0x3ac41a81ab0a52 0x1254418412f8b66 0xa5c5dc8032852f 0x35c4a4895b0fc2) (w 0x1fec23688330eee 0xa5e41a81ab105a 0x3c21e7c0d71721 0x20bc075c0eb11e6))) (q (q (w 0x38c0de878907ce 0x20d41e780330932 0x35c14b849f03c2 0x20d41e180ea81c7) (w 0x3ae06b8297093e 0x4bc41b82050979 0x3ac41783e51076 0x131441a88db0066)) (q (w 0x25240d5846d1782 0x38c0f081510eee 0x35e06b8c03052e 0x4da071c2b70541) (w 0x10042e940eb8062 0x35dc51d8b4881e3 0x78667c89fe825f 0x89a102c59111e1)))) (q (q (q (w 0xc9c2f742978476 0x37521e7c84b0543 0x18945bc88a30982 0x2f041f2846d10de) (w 0x78c29185270a42 0x227c1e781e703d2 0xfbc2dc43f19992 0x217c408862f0b76)) (q (w 0x1d1c1e7898b04e6 0xfc4664889f0cce 0xfe432588a487f3 0x262c18183f1098a) (w 0x227c2928527079e 0xa844c543f19992 0xfe64258cc9113e 0x1ae423b80ef14d9))) (q (q (w 0x31141e7815b07e2 0x223426d87cf064e 0x13144a388290996 0x7a40f381e31096) (w 0x109419684428933 0x6f40c280d5190e 0xfcc3c984990f66 0xfe4181862f079e)) (q (w 0x136c44687cf02b6 0x13144a388290996 0x227c42f88110692 0x79c1f8884b1992) (w 0x38621a4c1e303d2 0x78c0f4846d19e2 0xd245e083f103ce 0x28620f1c84b0542))))))) (q (q (q (q (q (q (w 0x25143c1877904e2 0x22471741e780de 0x16447a41e98d3a 0xa8601180c70dbe) (w 0xabc13381f10d01 0x1de468e8239127e 0xa8409081e7024a 0xb1403787ef00a2)) (q (w 0x31c13880230fba 0x31da0f3c783036e 0x741ae82390412 0x116c132826708e6) (w 0x252449f82af08ae 0x9c43bb87791a3a 0x1e0c3ee83f7036e 0x1bc07387e90a52))) (q (q (w 0x1b7c02c81e711f2 0x7606380230786 0x79e3bb89491add 0x252422d834d1c01) (w 0x8263f483f70eee 0x39c104801d03cd 0x42e08587e907ee 0x31c085899d0241)) (q (w 0x118400e83d88217 0x1b7c2308e010216 0x31c085845f17aa 0x78c3b8834a803b) (w 0x4865d5850c8217 0x6c400e81e781ce 0x1740c1401d803a 0x37e4468405d80a6)))) (q (q (q (w 0xa8619288468413 0xfdc1a4c34d0411 0x7423080e70542 0x31c4ce8122803b) (w 0x385446142a1803a 0x31c00e88ee879f 0x1b7a1f8c2a108be 0x44434e812116fe)) (q (w 0x118406380e707e2 0x48436f43f18542 0x118406380e70222 0x310408f41218542) (w 0x31c00e812107f3 0x38ba090c3f10542 0x31c15081210222 0x110e38484ae8243))) (q (q (w 0x74063812107f1 0xfc470383f10542 0xa82090c2a108c2 0x3c6d643f191ea) (w 0x31c073899d07b2 0xa841f883a908c2 0xe5439283bc801f 0x1bc401c877703e6)) (q (w 0x32d408f875f0ffa 0x118422f80c7001e 0x2fd44eb840d0696 0x48428b83f10752) (w 0x78c1508419003a 0x1b7c0118bde801f 0xfc41d4834b001e 0x78c15080c7081a))))) (q (q (q (q (w 0xa8423083d8801f 0x185c31287f6872b 0x25dc4968deb0a8e 0x1c943f883f70876) (w 0x235c36f43bd8eee 0x1fbc1de840f0216 0x484150845f018e 0x396c00e87e1001e)) (q (w 0x3e150846108be 0x760d2805d1a9d 0x2245c380531c45 0x11840f3405383c6) (w 0x7a2007c2a1001e 0x3c06383950046 0xca02ec329001f 0x39c1a6846108b6))) (q (q (w 0xf6446886fd07ee 0x3e007805d0342 0x1594494405d88c6 0x42e0f1834a818f) (w 0x276a090c1e311b5 0x78c23241a183c6 0xa860f1861a83cf 0x2a006c1e30019)) (q (w 0x78c003400b83c6 0xd2e0f18b3a800f 0x2f0a1cac1e31571 0x78c3fa43bd83c6) (w 0xfe60f18b2c87e3 0x25f221dc1e31689 0x78c575446583c6 0x12ce0f18ace8933)))) (q (q (q (w 0x46a272c1e30fbd 0x78c4ee411b83c6 0x6fe0f181be89d3 0x3222279c1e31865) (w 0x78c502452183c6 0x14960f18cb68a47 0x25d2293c1e3123d 0x78c568454183c6)) (q (w 0x169e0f18cc08b17 0x2e4a2dcc1e31bc9 0x78c25a45bf83c6 0x171e0f18a28896b) (w 0x28d225cc1e30971 0x78c4f445ef83c6 0x180e0f18a5e8beb 0x38ea307c1e30f1d))) (q (q (w 0x78c435461783c6 0x18960f18bd68c37 0x328a31cc1e312dd 0x78c59c463f83c6) (w 0x192e0f18a7a8c87 0x263217ac1e305e9 0x78c572468183c6 0xd0e0f183428d73)) (q (w 0x15ba371c1e315e1 0x78c479456f83c6 0x2560f180948e6b 0xc12144c1e30511) (w 0x78c012430583c6 0x12c60f184b0804b 0x233215ec1e30579 0x78c720473f83c6)))))) (q (q (q (q (q (w 0x93e0f1824e8e97 0x102a0b0c1e302c1 0x82421580bb1532 0x10c03f8353069e) (w 0xaca0f1c50d0d06 0x29640f08d1d086a 0x102e3b783f88567 0x2c0221ac45d1599)) (q (w 0x34a3afc85b01fa 0xb7c43347658696 0x1dc64a889d08edf 0x22fc08584450129) (w 0x1dc204ac5190d7e 0x82219bc337066a 0xef406946bf81fa 0x1dc61b98536877b))) (q (q (w 0xcd619d83351379 0x34c24782dd0f55 0x21643af833510c2 0x1ddc19b89490e4a) (w 0xcd63b783270fca 0x36219bc23917f5 0xcd4421433b83fa 0x1d7e28c88ce866b)) (q (w 0x20f23b7c5191025 0x10641d384e90942 0x20b419288428943 0x137c1ca4335866a) (w 0x13a664d805089bf 0x2a0c5af881f1941 0x1e3e3718b468f0f 0x23b23c9c5591201)))) (q (q (q (w 0x2e7c2df47ab8696 0x117622e8c988f67 0x1f3e03c81450329 0x3a619a80e9195d) (w 0x1f7e2e98b3504f1 0x1972304c6090215 0x12f23f2c26d04de 0x1192358c40d0d62)) (q (w 0x308c0b347f58836 0x2e5c6624167897e 0x205e1a586269023 0x2e8a049c093132d) (w 0x10e429248298822 0x120c5e0482d89ce 0x20d636784568907 0x9ec16780431bfd))) (q (q (w 0xcd448286b70ece 0x15a46cf8900907b 0xdac3b480328ad3 0x45c4b94769869a) (w 0x9cc1378742822f 0x1b8c57742418482 0x1b8c58748438216 0x210c20784669097)) (q (w 0x339c49e48438dc6 0x6242cc6670d86 0x346c0418267038a 0x216e19a8779127e) (w 0x1fca42fc3e51ba1 0xc9c4284861864e 0x219e0dc8be290c7 0xcd40cb8d810325))))) (q (q (q (q (w 0x50c00b8ab690d7 0x1a0c10484730086 0xcd420082790a1a 0x14c41bf861c90df) (w 0x141425445318a9e 0x942d18a0290ef 0x1f3c68f81b4804b 0x23445e0866307c2)) (q (w 0x67457e488d866a 0xa41b880d8913f 0x37c427540299096 0xf646678875064a) (w 0xdc401181110232 0x13ae16e87b88047 0x8c587893d091e 0x1c62011c3251076))) (q (q (w 0x167a425c16302ca 0xee402382450cb2 0x5bc31b80b70026 0x255c0c98ac1095a) (w 0x1b1433c87030cea 0x5be19a84d10d86 0x12aa122c16310a1 0x32406183111c8a)) (q (w 0x3260d887f28187 0x27f401c817b09d9 0x1ee406486c704d6 0x42c181863b05ba) (w 0x111446483011c8e 0xc9c28c85850132 0x20ec25e89f915aa 0x142f083cd064a)))) (q (q (q (w 0x91420f84c310a2 0x1bc30b40998012 0x3f43f9851b0a1a 0xc9441d82bd110a) (w 0x318425e85dd088a 0x107c1e680990a36 0x1400488510bc2 0xc9449e87f3048a)) (q (w 0x266428832710a2 0x2640bdc1b110c1 0xf2411e409990a2 0x134607e850c857b) (w 0x19b22cfc7f31c8e 0x1bf412284c307ee 0xf62336c7f301fa 0x1fcc33180c91afe))) (q (q (w 0x1dac3608b0c8ceb 0x69c23986670d86 0x206c0df83f9117a 0x11644f184c5048a) (w 0x3f437e845b07f6 0x264442883b0fe6 0x2cf470d41a7866a 0x1bf422c81a70cf3)) (q (w 0x221441d87f301fa 0x69e04c83a70a2e 0x22140d3834d0ce9 0x19e408541a79076) (w 0x69c1fb8415155a 0x1bf404c83a70a2e 0x19b4442883b0fe6 0x69e193883b110a)))))))) (q (q (q (q (q (q (q (w 0xa964e182a51445 0x3f428689170411 0xc9c3f980c907ee 0xc9441d841b110a) (w 0x41c292466d90a2 0xd3419386748a4b 0x69c45488c9045a 0xc9441d88b1110a)) (q (w 0x19b44fc88d110a2 0x2f1a0d3c099048a 0x2324116834d03ce 0x1419284331152) (w 0x27e445880990a2e 0x69c336824510a2 0x264064859e8133 0x221419383251076))) (q (q (w 0x3240738500834f 0x1fcc0d3841b08ca 0x26443a8245064e 0x1444458409990a2) (w 0x6ec04781a2834f 0x79e247893c8377 0x3122122c3350b05 0x119a232c39b1592)) (q (w 0x10747244583820e 0x19b619a89a28b3f 0x232ac3350ca9 0xcd432c4001866a) (w 0x196e19a865a8cb3 0x1b4a26ec33509b9 0xcd436b4675866a 0x1b1619a880a8cf3)))) (q (q (q (w 0x1a2a363c3350db1 0xcd4327468b866a 0x194e19a86528c9f 0x2ea215ac3350569) (w 0xcd460946d3866a 0x178e19a85e28daf 0x203a24dc3350935 0xcd465646d9866a)) (q (w 0x1d0619a87408e07 0x33fa405c33519c9 0xcd469e480f866a 0x221619a8d1e90c3) (w 0x1b0226cc33509b1 0xcd46b646c1866a 0x229619a8ab29147 0xa3a326c3350c99))) (q (q (w 0xcd40a3428f866a 0x233619a89d8828f 0x1c0200cc3350031 0xcd40bc4701866a) (w 0x5b619a816c82f3 0xe4a46bc33513c9 0xcd423e4393866a 0xb619a802c88fb)) (q (w 0x2df246dc3351ced 0xcd405048df866a 0x26e19a809a8143 0x6d2473c3351b6d) (w 0xcd424a41b5866a 0x78e19a81e2892b 0x200c287826d1181 0xb5c3dc848f0922))))) (q (q (q (q (w 0xc94454883b05ba 0x1c4439186210ac2 0x24343118e7308aa 0xc0c18d87cb0faa) (w 0xcd62f286151036 0x22f419a87d312c5 0x149a19aca49093e 0x2a0449e47239096)) (q (w 0xc9441d82dd0f72 0x118c1a6896c8fab 0x1fcc064811f0242 0xea41928875064e) (w 0x1c6426180e7072e 0x10643ea884b0e46 0xc9c72347238132 0x210c46886eb1372))) (q (q (w 0xd34391889306ee 0x11a420784b510ea 0x2c5c39c47d588ce 0xad411789b49097) (w 0x255c1cb83991162 0xfdc44e8a31145e 0x23b445e84cb0c2a 0xdec1b2884b066a)) (q (w 0x5ec44987190faa 0x107420784b510ea 0xdee391846908ce 0x253c60888850a01) (w 0x303c1e383270fe6 0x21dc45e839d0996 0x224c40d833511da 0x1c24454887502f6)))) (q (q (q (w 0x1c8c44e895711a2 0x8c192883b0e72 0xfdc20784b506f6 0x24f2011c46908ce) (w 0x8c2368335064a 0x8e0bd87231126 0x118c1e6834d1b8d 0x1ee4167848f050a)) (q (w 0xb7449e865f0e4a 0x39c45488c90eee 0xc9441d8023001e 0x34c19281e6866b) (w 0xc9441d84eb066a 0x1ee408687f283cf 0x39c0bd82dd0a02 0x79c43a883b0046))) (q (q (w 0x16cc2604023864a 0xcd623b844683cf 0x39ea02ac0550ca1 0x29741eb81e9064a) (w 0xea419480090006 0x3f44a5876686f7 0x10dc21e81328733 0x111e12287888267)) (q (w 0x254c23a80fd0fed 0x283c0fd845b0c3e 0x7a2260c033069a 0x194404880030012) (w 0x103425a8b8e89d7 0x1b2391c3a90986 0x25ac09b855504ea 0x13cc5078acd071a)))))) (q (q (q (q (q (w 0xc091803309d6 0x66c328809106f6 0x130c21c87230012 0x48e1d484bf0342) (w 0x1bc07e833f0bb5 0xf4213acbff13fa 0x22427181c10246 0xea425f86510122)) (q (w 0x284c4a98bc08247 0x9d41e8834d1552 0x13ac328808900de 0x13141fb87230066) (w 0x130c09184bf0872 0xf420e0c37b0752 0x12fc21c81c109e6 0xde20e0c3a90986))) (q (q (w 0xf442c78def15d2 0x23ac1f682b50fee 0x2f043b5847308ea 0x7043c187f90cce) (w 0x24404480030246 0xdec01984eb0ca2 0x131439180090336 0x1302044c3a9097e)) (q (w 0xd3429b87290dfa 0x1f843f781f307a2 0x254c4aa8c668247 0xd34507861f107e) (w 0x48c01983d1054a 0x2e6c28785d70e6a 0x1314044805713e2 0x66c26183f7097e)))) (q (q (q (w 0x24427587230012 0xc1d4837b0ca2 0xa2c167405580aa 0x1546858e028113) (w 0x246611805503a6 0x1b12091c4190979 0x2b1412741c18c9e 0x9d60d887f8849f)) (q (w 0x1b3a152c3731759 0x143219fc37d0776 0x14ac2dd42bd857a 0xdce333897f0e8e) (w 0x347418582eb0cad 0x259c423437b85ce 0xfb632786568753 0x10e664d83a70121))) (q (q (w 0x1dca00fc361003d 0x341c38c44c18a32 0x13ae08188668987 0x161a09cc43b0271) (w 0x3154085452b9942 0x1bea081c10301aa 0x284478461f8996 0x194628386408143)) (q (w 0x11cc37dc46f1465 0x1dec20080630efa 0x1c2437e866306a6 0x11f4080406391a2) (w 0x1c8e1ee81788203 0x1ca61a98e6711a1 0x1e82253c4a70411 0x19dc0b6477d9252))))) (q (q (q (q (w 0x5b627a8bc11a3a 0x15ae18e84b30ad5 0x1a0c03f81430cb5 0x1fec23e80e90a1a) (w 0x3a646886630f9e 0x1fe0ca807f09f1 0x1b1227cc6531b7d 0x1f3c442888d08f6)) (q (w 0x2bda33bc8d10cc6 0x21840eb47d5890e 0x21de28c8b329097 0x23b236ec6530db9) (w 0x123c5f648c1891e 0x23be1b2810a91d7 0x22ce0e981d11165 0x2c8a479c10f084d))) (q (q (w 0xca45f248f5891e 0x11aa47ac08b11ea 0x17fa486c46914fa 0x23cc48bc6cd091e) (w 0xca4002890d0042 0x19c40a889970f1a 0x69408c88f50346 0x245e48b878c91e7)) (q (w 0x8448b845d026d 0x861a38aff034a 0x1e521a3c5ff0f19 0x123c1a3445d836e) (w 0x544479802108d2 0x265c0d183290ce2 0x3ac0d2811911ea 0x16ba010c1a50232)))) (q (q (q (w 0xc9c1948021091e 0xd1e6f8802184ee 0xd1c08880eb0d39 0x37c40908021034a) (w 0xc0c06840218042 0x2c0c0ac8bbf030e 0x1a746a781a500ca 0x106c0aa84ba81a3)) (q (w 0x5646358e2e82b3 0x2bf20accd4f0042 0x2f6c4a78e2d0ab6 0x29c057806f04d6) (w 0x847178065034a 0x1a746f880391a9e 0xd1e6e48bb5058a 0xd1c0d58113026d))) (q (q (w 0xfe401c8121034a 0x56402a869d1be2 0xd1e6a780211c5e 0x3541fc81211101) (w 0x37c40ac8347020e 0x9d20acc69d1a9e 0x353c20d81551a46 0x12ee719810a868f)) (q (w 0x19400e805901c2 0xd1c13a8e2f09c6 0x353c6f88021034a 0x12ea00ec1590d3a) (w 0x69403280591b76 0xd1e34e8d4f1be2 0x12ee1fc80390e95 0x12ec0c282b704a5))))))) (q (q (q (q (w 0x38bc06a841b1c92 0x37c401081a5068e 0x147c315869d1a9e 0x846a78159003a) (w 0x4540ae87f4803b 0x564010880082b3 0xe3409b415d803a 0x1642df848d0932)) (q (w 0x9dc0d2810d0346 0xda20aec01d02ba 0x19c408681a3010e 0x564010815d04ee) (w 0xda20aec01d034a 0x5640ae815f02a2 0x34a00ec021003a 0x43413b415d88da))) (q (q (w 0x6942448dda868f 0xda60348277068e 0x840d2893b0345 0xfa1c6c347011e) (w 0xfe05380ab0432 0x2004714814b1b99 0x281c08540ab834a 0x109e00e84270433)) (q (w 0x2ac433809d0e95 0x840d288011c52 0x276034834709de 0x109c0a5873f0e95) (w 0x2740a784e704ee 0x740d2838d068e 0x24e204ec36900d2 0x48406940ab829a)))) (q (q (w 0x16c4a7845d068f 0x171401e810286d3 0x1bc1b4826b13fa 0x13fc0a581a3130e) (w 0x69405583290356 0xf602d810d0042 0x840d2814b012d 0x16c086802109fe)) (w 0xd94259882c812f 0x25c0048a2d121a 0x434010803d029e 0x3d80b6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,14161666199),(12,15975096559308430893070),(14,120410953170977),(15,8892371093803075444918),(16,14429511713),(17,1080982120619196528),(18,9150643533480057020530),(19,1558357079889764378),(20,1058472920454586482),(21,986406528108871734),(22,504460888599330892),(23,113811735502881),(25,14362787926),(26,37480722275671723854856226),(29,8892303531561723437201),(30,66801195282485740863356961),(31,60452194623461913275760774),(40,126456119214201),(41,64080706283422559432220811),(42,14698537099),(45,10201727009),(46,972895730905170071),(47,9335043406478376927403),(49,284757342233191817943758135302),(51,139104395567159),(52,12483526689),(54,66196141802109452939427862),(58,1486237360290619402),(63,470998318052133057068914682586814413529114),(68,11437499269896189689875),(72,8670960626971927199878),(73,118211392823431),(74,8892389116448727556210),(75,64987363579003348555218977),(76,131956093378672),(77,4612230980922616578065),(78,968376185137537057),(80,307043890308155370334700486690),(82,9335174029561348718773),(86,1139543211708235809),(95,116560246309013),(97,69521315270104604231188594),(99,1121528812796190873),(100,131951999451169),(102,950359589014364275),(104,4462672378298273122475626348814369),(105,127008090284239),(107,119309226369078),(108,1058472919313989746),(113,851282596369686643),(116,55009482455701102111481881),(117,7969714099905612619911),(120,522480784801194034),(128,67796266520231606652361717588768735238),(133,1736904),(135,7859263322892843270280),(139,8523382168583600005267),(141,1139531115671011442),(144,14564384921),(145,990912328974418034),(149,104575441104955036557066263),(151,9187564043226314358990),(153,959382729845317782),(154,136903090692231),(156,1121484278414344328),(163,10276976397484404739489798),(164,10404369009578076233738),(167,995415378846400626),(172,120410952949907),(174,127008023109721),(176,9335137998015349612658),(179,66499000662538279307149450),(180,9335174030107010637969),(182,27807507613565297761689626),(183,3579439764158967585178246059538173872339894287),(184,8080511648040630501465),(185,8154168030943002083464),(186,950359037580492934),(187,75264635322574959376261330),(188,224306345467980),(189,131953945608225),(190,108208048433061136637419590),(191,121508719665298),(196,1040418382992457758),(197,66498926925102680015872140),(201,1288047087694594070),(202,1288047087694594062),(203,1288047087694561294),(204,1288046537603203086),(205,8080637785666051260531),(206,128107534688406),(207,9298244509316563935374),(208,139103053766856),(211,8855491060922825105507),(212,1053929184693141537),(213,12214255649),(214,157232243326993),(215,532377692914555063382530179212),(218,213311497658440),(221,7637668203529170501777),(223,1139531116342476954),(224,25390246441284282597064710),(225,856725236946700783730016108570),(230,91819019944070),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,111234457600773039487164461),(235,1819482839713120290),(236,92918531571846),(237,95117554827398),(238,99515601338502),(240,563012083009683516),(241,2312449737668424247267662166745110),(243,126456119107697),(244,7637663695530825400353),(245,194621209362531),(251,10847144912192706764806),(252,968389382498607239),(253,1540279456911474758),(255,4612231004565942009888),(256,100066833784966),(257,8043708259922432843818),(258,4612203994514123972650),(260,47834259308566),(261,891425031574052344718489616454),(262,157783609909262),(265,1121528813870399670),(268,118211728785558),(270,136355549880457),(271,511825889608668849076150633834767496839222),(275,1342130966025822218),(278,517972787932479526),(280,8707921659766498492554),(281,128654404575370),(286,48384350666774),(287,56826413324833400894414988),(288,4575283464424284102690),(290,18693845409809),(291,1139543212648317114),(292,76473708761182573218447475),(293,8633846421756474114184),(295,8338914727844826472562),(296,136905372786861),(297,623988277582909994478114914452),(300,8892389092256384262289),(314,138549069316129),(315,1245217),(316,517963990832963606),(317,10551929453568162258958),(321,409868250168680467),(324,136903627702386),(326,1378131176279400466),(327,4206091864025759563782),(328,4612194984015327363104),(330,102816485367922),(331,1342132619454013450),(332,6937391256114866212516770131591240),(333,100617327632498),(334,102816350888050),(335,837769598330101906),(336,76171477279255118197964914),(337,819754100241612915),(338,517972787999858726),(344,136350046027809),(345,309521281802300121991591772192),(346,7707625170669437038695704552898632),(348,9298212975317508284491),(350,3247018813573319352342),(351,134705007009907),(353,58830449360938),(356,20535730199),(360,12483543073),(361,85214298890254),(362,76171477238713925323776114),(364,1842038771739361314),(368,9335174026812032729202),(369,1121525514999603314),(378,1044953875034456200),(379,9335070435223637811314),(380,9187577556224219463794),(383,1053925882802675799),(386,75264155662188648540119154),(392,1017933926738837618),(396,1139535512979595432),(400,86871821565985),(401,9187564044875917082739),(410,463918595676823577),(411,32038784956775488502906890),(412,284752506234715910803514540038),(413,8671010155020405497970),(415,28110587785330631150485510),(416,113808983547975),(417,1121528813870358728),(419,127008023109785),(420,109407246106646),(421,16711885015),(423,463919145969901590),(426,103375480398456633684475911),(429,12027664488512367419398),(430,12027736546106405347334),(438,76171477306278366437564558),(441,4169450606049607680042),(442,136904701575369),(445,14315236417675708350496),(452,1139540462861156384),(457,63145794036039231885188840001519550498),(458,9335174029561348980936),(460,26297162157928485549760538),(465,12175256455500821782538),(466,12175328513094859710474),(468,1040445325859471446),(478,9335137998015349579983),(479,68725382709277),(486,124258908258418),(487,1135043459901522009),(490,113813011087375),(495,1058472916629209118),(497,136905372336297),(500,136350045495326),(502,15717659148631343712256006),(504,120410684850290),(508,121510733349021),(511,97863179329587),(516,12470512451469814947858),(517,8671010167668145250461),(519,118211795902578),(521,120410819158130),(523,117112149532786),(524,120410953375858),(526,118211661160562),(527,120410684416114),(528,569518312498392242719450267763),(529,8338910223695174844530),(530,963886882650996851),(535,921139219441970303187357696050),(537,8523413693780991590534),(538,1035947225468428422),(540,129207382008015),(541,16711884953),(545,1932094273424539674),(547,6715263390865714053151),(548,108206498447123605403295782),(549,73752592536779443454320793),(554,193520221224992),(555,1540279456911474710),(556,1540279456911376406),(557,1540278906820018198),(558,126453501706273),(562,7383693401798483610300884095459404),(572,136351656951838),(574,1837518681048088601),(576,1139547609016713330),(577,66526627758105),(578,1121523315372531878),(586,284753715345052505215930204191),(588,118210788843673),(589,7626493056676983223126425174900808),(590,9150553451042148909206),(592,9335110967620418527346),(595,3357699275819103510550),(596,1558296054712647754),(597,8486470661086043594866),(598,1558296054712582170),(599,1558295504352788506),(600,9187564043225642893426),(601,139103053611165),(602,118211728761031),(604,42041298039091981039655947453574930446),(608,71032915243979706371031154),(609,72544072504965201241653360),(612,43432857034778),(615,563013732679770189),(616,391843406298734606),(620,224306613780509),(622,37480131907821365445066780),(623,76473745650166570784825544),(626,98968060395688),(628,8671005662968200749177),(629,5866771764703640297614),(631,716158662482206859),(632,1058470171944542378),(633,127007821783239),(634,3506207),(635,12618090910408166268998),(636,212942008510136900825406062598),(637,37783396492987540009615392),(638,4243233078744013463607),(640,43432857034774),(641,136904768684149),(646,17594266599438),(649,194620672491619),(650,194621209395299),(651,15705333875),(652,129208120270962),(653,15705358563),(654,15436898419),(656,1121516168547033234),(657,14832836808),(658,995413729242980499),(659,986406526230118514),(661,1058456975187476648),(664,113652235457531251960594505),(668,73753072219680453824766066),(669,1040455772025569414),(671,563016481593196636),(672,1139547607540146290),(673,626470506182407361891413753970),(674,8523413693231168536710),(682,963870386419859479),(691,16644522039),(692,76473745623133974548381810),(693,139101644169373),(694,1062978720179241074),(695,9187564043223227007144),(697,1032479775976032704315389599826),(698,13208990271837422796838),(705,972895731106128019),(707,1058470170803470504),(709,9335137998565105172637),(719,64986330538815023928729714),(720,136905640812658),(721,139104664068210),(723,98967590625448),(724,1499166),(726,626472622134709627167352127603),(727,16644522166),(728,138554573168812),(731,134155586650226),(732,136905372786841),(734,134155586912370),(736,132505983983792),(739,8523382169133892927602),(740,9187514494833447780466),(741,13651113095330338889767),(745,63779392602162),(747,134705409843314),(748,134704335839346),(749,1771058585456223633422),(750,134154512908402),(751,1135041810500321395),(752,842271545871089778),(753,19109802627393729415829663466943430688),(754,139104933027954),(759,8043744285425212391538),(762,9187532517478630105295),(763,139102986346675),(764,139104664330354),(765,136905641074802),(766,986406529451376754),(768,1017933926604423282),(769,139104932274290),(770,1053963273782313099),(772,136905640968373),(774,9335169523759611019379),(775,121510599188622),(776,1121511768218574962),(777,1135043461982617780),(779,127007821783182),(781,139104932995307),(783,37783175023970065347510294),(786,98967590600871),(794,9187564043225643262066),(796,139104932921543),(797,9335156003616356540603),(798,33853797224871843798065186),(799,139104932995287),(800,517964540790104090),(801,136905372631216),(804,5792966772361025167496),(805,76473745587108476802629746),(806,517963987208626205),(807,1751918947952836614),(808,4243161013453393764378),(809,1769933346462318598),(810,1787947744971800582),(811,1747425245675192354),(812,1823976541990764550),(813,1841990940500246534),(814,1842000837849972770),(815,3449143),(816,3481969),(817,3514655),(818,3547439),(819,413),(820,1139534964968824946),(822,3947837442596651810822),(825,3350811),(826,218258695880776),(827,20106419331138283333920285662514503703),(828,222656742391880),(829,50583642456090),(832,1040453024588947570),(833,17594266632214),(834,9335151504415446753448),(835,277331515939561726010775109666),(836,1805972040831008802),(837,216059672625224),(838,3187043),(839,120960977133715),(840,3186983),(842,3186987),(845,3350827),(846,10604380193),(848,56628540162062),(850,56826342736982829723679274455858757638),(851,3186995),(854,3350835),(856,8486488680436583743642),(858,1292563332980850710),(859,3547447),(860,1139547609755205746),(862,37478951145041869544898588),(863,391858252256043039),(864,940872212183331217602410586146),(866,213310893555784),(867,224306009833544),(868,414379548256632864),(869,3547457),(870,118761685926023),(871,230281935322067111757144473606),(872,3187015),(873,36272091640008665385730100),(874,3285329),(875,14942272545964605792262),(876,3800263490556664102922),(877,3318087),(878,1472695771055865862),(879,711649014735487006),(881,129208120189042),(884,3481935),(885,3514703),(886,1058473471284658290),(888,1035908187906162790),(889,3187027),(891,9335020892325443477618),(892,100066162319390),(893,1845919653556346306259519323389958),(894,3514711),(895,124259646742642),(896,36271058496239748084465688),(897,15089589791726120427526),(898,264946977058585738679398121486),(899,534855082268526168386226962446),(900,3514715),(901,3948013102772724670478),(902,1040449725516931207),(903,124259109585010),(907,3514721),(908,1080944184179867760),(910,8892393622246237094026),(913,224306345467983),(914,3449191),(915,3481959),(916,463918595677175822),(922,129207314882767),(923,3416427),(924,136355549659318),(927,626446022704158281875865084041),(928,222659493994568),(929,307042983687456028022492430370),(930,1116972981198831736),(933,7932820613957418115208),(934,1040449725517127830),(936,927841589400092687),(937,3416435),(938,3449203),(939,8043748803866770071667),(943,8671010166567828144242),(945,3449209),(946,136904701567183),(947,10551929453568162258970),(948,69823103931107737904537631),(950,563016481593065532),(951,8671010164368804855922),(952,56631426072614),(953,8338874179505261527154),(954,68727262249052),(955,420),(956,424),(957,4243215057748501389391),(958,9187523502029010092056),(959,1121520566459342962),(960,16107651151),(963,75264524660124915628327026),(967,1121528814138876018),(968,1346604878839218210),(969,1139547611097522290),(972,1080950781652107279),(973,9187537021627811831922),(975,1049465170840576134),(978,684627416971264024),(981,139104932782194),(983,986407080079966322),(985,8523382164185217736858),(989,70730278001254219290099827),(990,76473708761182573486997692),(993,129206509101195),(997,9335133469124001595504),(998,138553096110173),(999,10551947481160811274251),(1001,14831779872),(1002,136903627808882),(1003,78621994049584),(1005,7018337715373481954044637315301468),(1007,75259875432023019672190998),(1010,224853617942562),(1014,68722698223645),(1022,819735405792378934),(1024,102264380407942),(1025,76473745587107379573063794),(1027,927821796849270862),(1028,68722698215453),(1029,6125438744705404007011741067264006),(1031,224308761436232),(1032,69520835506141546326319119),(1033,1040455773166624950),(1035,16712007895),(1036,1135043460169924701),(1038,86441553801710807428620317),(1039,136903694655602),(1040,986399381619105906),(1042,9150566962938932068384),(1044,64987621918987124745617555),(1048,846816880043695580120248672326),(1050,465521732008362287325348680160725941960710),(1054,8782565635006296249892509514383366),(1057,1058472920454709362),(1061,15717659148631344584736783),(1065,9187460451637516640371),(1068,1117024661197520928),(1069,43433930784799),(1070,120960977617035),(1071,136353267761265),(1072,1823976542863245327),(1073,16107430000),(1074,990912325082046578),(1075,5866771763054372855950),(1076,74962293205176722878677106),(1077,122414291183437625738649622),(1079,2332729671694228797331117286088726),(1083,8671014676762847412338),(1086,503677388511116232134092336718140540289058),(1087,7969898747490334834823),(1088,65289410557456870878118033),(1090,14351814606019314769930),(1091,1017933926738862194),(1092,9335137998012329394321),(1093,139104396075177),(1094,225331686432804012192944087063),(1098,1121520564580032626),(1101,1035926881885814886),(1102,416),(1103,1040449724912812182),(1104,559615093345517799776568885302),(1105,27202085446041802861789190),(1106,940872213068901052624216424520),(1109,1139547610090455154),(1113,76171477031510404481728626),(1116,986407080079450226),(1119,1099002568590942322),(1120,1139547609352052850),(1122,1139547610761625714),(1123,136353267253361),(1124,1080990366620844071),(1125,1040449725517127703),(1126,37481165033591828967522336),(1127,1058470171944542394),(1128,428),(1129,106394622792125097779626016),(1130,2941215),(1131,15054128499941211496480),(1132,1139534962686836850),(1133,1950077332496834577),(1134,1139543211641249949),(1135,16322417255883433553510406),(1136,2892063),(1137,13893189647),(1138,544999334170386520),(1139,4612104892779245928482),(1140,8486470663288824971398),(1141,1139547609352282265),(1142,139104932790386),(1143,127008023150791),(1144,517973337956999210),(1147,1053968769125081187),(1148,127008023109834),(1149,74962256293718162583183475),(1150,8634067138824910782578),(1151,13892804747),(1152,139104932921458),(1153,120960977592459),(1154,3547423),(1155,113812742217863),(1156,1360143716006101034),(1157,8523364149785433104498),(1158,8043748798918967836787),(1159,846853145309220565352855535686),(1160,1549697656571709014030),(1161,13892698183),(1162,113812742332561),(1164,1040445325591035990),(1165,7969714102104837243027),(1168,8043712770668483002454),(1171,139104396075240),(1172,136904768675993),(1173,1139534963089514610),(1174,63779392733266),(1175,9335137998015349202993),(1176,131951999180830),(1178,86322065752154),(1179,3394610785512663023642),(1181,837756952402681990),(1182,136355549462640),(1183,3481903),(1184,9335151499467107565724),(1185,972895727683526770),(1186,932325396946477086),(1188,3449175),(1190,1139531116678127770),(1191,56628540211214),(1193,1117010367546597430),(1195,3416445),(1196,8634112154473641828406),(1198,1121528813870399654),(1199,986407080079843475),(1201,1139547609687883890),(1202,3416411),(1203,127008023109774),(1204,118211393167502),(1206,2914918868503589281814),(1208,8486484121853924925523),(1211,8633787858466026315806),(1212,127007485845639),(1213,1121520564311597170),(1215,3221569574),(1216,6107537434),(1217,50033617788953),(1218,972895731307700371),(1220,16174620839),(1221,7583793184),(1223,132505715417264),(1224,9335174026812368273522),(1225,16174678121),(1226,16174678125),(1227,118211392684167),(1228,1035947773277192231),(1229,138554640253160),(1232,29922832695026112912244742),(1234,837748151007035408),(1235,9298275992726473170974),(1236,16175169585),(1237,136355146186807),(1238,1630414672786972770),(1239,13651153631026661179442),(1240,16644243511),(1241,9298240006262598221958),(1243,8523413693780588937350),(1245,1657452763561164848),(1246,1612345298024710199),(1247,129207784136843),(1248,8671010166567827783815),(1249,129207314800782),(1250,1085497266461556937),(1251,113261912719438),(1252,16107815056),(1253,1139543212648317098),(1254,1058470170803519626),(1255,128107534778518),(1256,1504245711217672223),(1257,15827824379233628250182),(1258,968361341193633816),(1259,1040455773166624934),(1263,986406529451647123),(1264,1053969321029198031),(1265,990912328639144083),(1267,3481963),(1269,127007486189710),(1274,990912327095312498),(1275,563013732679901276),(1276,1058466323049865370),(1277,1139547609218121885),(1280,972895730905194646),(1281,1099007517198532722),(1285,1117025214578606280),(1286,968389382498336903),(1288,120402764980251),(1291,968389382498762887),(1292,233649442471950),(1293,8117553800061971415155),(1294,986407080079573106),(1295,128657491878086),(1296,1017933924591100018),(1297,129207314800838),(1298,819734300642762767),(1299,409875946682949654),(1301,136905573966035),(1303,481935743771099215),(1304,68725584314442),(1305,225330477507074490447171829766),(1307,1053963273782313166),(1308,1558314196654440474),(1310,13356005721448725102666),(1312,136905372786864),(1313,16174096433),(1314,7018293141067373108565363972071506),(1315,262466865186225991416331493382),(1316,68725584363552),(1317,1085494518957400233),(1318,1139547610090717298),(1319,5903665248452677296264),(1320,1139544862251368668),(1321,927843779967442966),(1322,68725382578205),(1323,1135041810433212531),(1325,75264524642054433703165984),(1328,1135020366264647741),(1329,13893189767),(1330,8486475169637500305608),(1331,1035945575932575944),(1332,1842040971165237282),(1333,13208413754460270772294),(1334,8080367507011749019670),(1335,136904701575337),(1336,1121523315976364201),(1337,1058473471284396146),(1338,8560329705974331457736),(1339,1040455772629557383),(1340,9187564044872695849074),(1343,74961333870937287085711431),(1344,9187464955233519591538),(1345,132506923385005),(1346,136905573965977),(1348,1612416766616289350),(1350,76171182131347190468690092),(1352,136905372827879),(1353,13892698187),(1354,1139531116543623282),(1355,1630427866926506058),(1358,1625828055736188962),(1359,1121520566325100658),(1360,130304208887976),(1361,113259899133976),(1362,8634112174271495790792),(1363,132506923172013),(1364,1135044011470176468),(1365,1139544860908806301),(1366,12617969311018801094687),(1367,1135039063265132746),(1368,1139531664151781490),(1370,9335137998015014060238),(1373,103367400792108542871592982),(1375,118761684885527),(1377,1139543212648267957),(1378,1017931725836279922),(1379,118211594018951),(1381,931039717331005828323848421448),(1382,1035947225669755014),(1387,1139527816330846322),(1388,10552465453941830967318),(1389,9150287688078612226075),(1390,1058470170803527819),(1391,8892389103251701981326),(1393,1085494518957662409),(1395,1058472916428152946),(1398,14905532195049333653538),(1401,12618090910408166268950),(1402,931043344219167655751412547668),(1403,136903694917746),(1404,1044962120432017577),(1405,972895730301067417),(1407,968391028141899890),(1410,990912328638914717),(1411,8892371093253520957623),(1412,127008761258150),(1413,7637861873705840361526),(1414,96723363809133163582980128),(1416,9335137998014275797193),(1420,63475173277808086433841299),(1421,1117012560395837527),(1424,12618090908207934595091),(1426,563016480049299488),(1427,1135039612953878729),(1428,120960977158219),(1429,8634112156672664846374),(1431,1139547611097555175),(1432,1288072926284996630),(1433,1044962122311057576),(1435,32039633624114613744893962),(1438,1121523315976560841),(1439,1040450275608289415),(1440,8560329705974532849870),(1441,108203325485551235583762470),(1443,136905372786904),(1444,136905372664009),(1445,108207494967665988297711720),(1446,139104932921525),(1447,1139544860908806325),(1448,1139547609687875765),(1449,138554572242993),(1451,1612416766616059942),(1452,108208048433055081739894822),(1453,139104932995288),(1454,532359555005559852862892752910),(1455,136905372663977),(1456,7969754636150751019153),(1457,129758144053347),(1459,102266662387880),(1460,990463861641951598581708652594),(1462,70730204155700334916419614),(1464,14832836640),(1466,1598806457971965986),(1467,131955220398129),(1469,1035947225669820618),(1473,50033684906013),(1474,139104932790485),(1476,8117409652433872838689),(1482,13651153627726985224245),(1484,945858186396508249),(1485,129207784562827),(1487,127007486197961),(1488,1058472920723677391),(1490,132506654736553),(1491,121510666248348),(1493,13893156879),(1495,409871001766641678),(1496,129207314800711),(1497,116006866083914),(1499,119857371365409),(1503,128653464518689),(1504,6174736416),(1507,131953610391664),(1508,113812742193227),(1509,139104396075184),(1510,819754099772031030),(1511,886441239347352598115571785826),(1512,544759813907237043329574289551),(1514,972895730905047175),(1516,1085494518957547689),(1517,100067437764751),(1518,136905574113449),(1519,113812943519879),(1520,13208337187767973437495),(1524,9335137988668561154249),(1526,139104932790453),(1530,116009685147786),(1532,1751958532116537354),(1533,32038452879353364712013834),(1534,6973711533054328791094),(1537,16644489368),(1538,1771076599854733115406),(1540,136355548889143),(1541,131955221250102),(1542,8043600130098720235574),(1543,208915598639157),(1544,213308745850914),(1546,222104838873122),(1548,113812741644303),(1549,113260301787166),(1552,981904030141407378),(1553,120960977551507),(1555,75264524660099074420359198),(1556,7637771781922016583734),(1557,747746613329252432615513079842),(1563,131955221053470),(1564,202317723697256),(1568,118211392708743),(1569,9298276032309361516649),(1570,810742502202261534),(1571,8523328107792261324935),(1575,13825949840),(1576,1139539913509134509),(1579,119859250954333),(1580,1139543212648366256),(1582,8855491084563197567006),(1583,136351656951841),(1585,15053083657681976754216),(1587,1585333595462623264),(1588,65289927304997658451706002),(1590,1062978719843827884),(1591,13577348635934797389872),(1592,136355146809450),(1593,8892141388778314014750),(1594,2213825479221526577166),(1596,1121528813870096557),(1597,1139547610761617589),(1598,139104932831445),(1599,9335174030106943537182),(1600,86871619592222),(1601,1139544862318485692),(1603,990912328639144093),(1605,7464223873909382567507512227364898),(1606,1135026963468754974),(1609,9298240006267967209642),(1611,1116991675178483832),(1613,129207314800775),(1615,128103306305670),(1616,124806650757288),(1619,9150404784419448447030),(1624,1139531115805499549),(1625,1058466323049701515),(1626,113812943544455),(1628,120410617364555),(1629,8486430102296889712670),(1630,886441239347285044121161228386),(1631,1053941280395296874),(1633,927840490828922958),(1634,1035941176207327271),(1635,9187564043226314096808),(1640,963872585443115031),(1641,8486186851288941322263),(1642,1121523316043743431),(1643,136351925338201),(1644,1630414672786972714),(1645,1117019163639873575),(1649,12322888959833657655327),(1651,175929444237344),(1652,222109200908327),(1653,2914801757321091604502),(1654,623987674079266907793443209364),(1658,65289927304997659861041304),(1659,1067448230181216398),(1661,11143175551486863441958),(1662,1693419988130136137),(1665,1085469776858718353),(1667,127007485730951),(1668,62565896143685233074757654),(1669,1058466873409659027),(1671,981886983817388059),(1672,136905574195431),(1673,1360219041343782926),(1674,1085497266461548686),(1676,132506654941360),(1677,432),(1678,4026925088),(1680,12765664862997775466522),(1682,132504641413265),(1684,136905372541104),(1686,1121530462131003561),(1687,1612416773058781222),(1688,891425031574052344718489354278),(1689,13208954221050171277350),(1690,767614100285683726121861111835),(1691,503638508511097502809358106138729496510498),(1693,139104395952301),(1695,950361788171845811),(1697,1121528812594897041),(1698,9335137963375833579550),(1699,65289927079803932852248712),(1702,111829881547431942942285874),(1703,10604478497),(1706,139104597016669),(1707,66497856761726133561598091),(1708,9150638968851158327395),(1709,139104396075057),(1712,8356649896470056066161191283949602),(1713,1010267275345448851108805279782),(1714,59485386977857125768472547715988111394),(1716,136351656935452),(1717,3911088088881111302171),(1720,34457706651298199509360650),(1722,113813010628679),(1724,1288047087694594065),(1725,13208332681419566997559),(1726,136905372278929),(1729,1121530462466654360),(1730,138552290541681),(1731,65889777709046191922167814),(1732,1035930181090803726),(1733,1085496717980688557),(1736,12618469225971206258775),(1737,15089711400461669777437),(1738,12765664863547799822362),(1739,1139531115671290037),(1740,136351656837136),(1744,1342130966025822235),(1746,1842040975191941154),(1747,1135033560404377661),(1748,127008023109647),(1749,12027736552154121953286),(1752,76472675437228434505547921),(1753,6235720156976579199116),(1754,6309507128873035325576),(1756,9297978718315480530976),(1760,960756330244797690802413518880),(1761,132506654679185),(1762,8043600154838469697559),(1764,113260301500449),(1765,9298240005716868702286),(1767,16644522136),(1768,136353267761230),(1769,1116991675178483767),(1770,1116992775227015336),(1771,16107815098),(1772,139100905865373),(1774,1080962878159519856),(1775,927821796849270897),(1776,1040450275608043655),(1779,113262181203983),(1780,136905372786737),(1781,13208386729564038815799),(1783,1135044011470176487),(1784,10604445729),(1785,8855473096552094556231),(1786,1135020366264770638),(1787,1135024764043100249),(1789,199018785882147),(1790,1288072926217846806),(1792,113812742217867),(1794,1022435325195247754),(1796,1080981568514555993),(1797,117660227666009),(1798,129206508986507),(1801,8117414156033902870561),(1803,1139531116342124698),(1806,136353804664921),(1807,14362001441),(1810,166033839439910),(1812,12483493921),(1814,126454441230369),(1815,711649014735487009),(1816,1585335794418778144),(1819,7932807100959110078600),(1820,203417369329699),(1825,1135026966689980494),(1827,1080977170870697999),(1829,138550948626493),(1832,12618036865563303231567),(1836,8486322015906839584791),(1838,199018786078797),(1839,196819494387753),(1842,8892371093803612315830),(1844,3948067150369521065998),(1845,1819512526527094794),(1846,127555161161777),(1847,1630433370859987042),(1849,414379548256632861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11744a7826b1cd9 0x42c24c819d06ca 0x1bc027818301c2 0x53419481a30356) (w 0x16c08681a5012e 0x74034809d007a 0xd7c099810a803b 0x4340d2849908ce)) (q (w 0x27402d801d0242 0xf62078462803b 0x103c027c5fb0bb9 0x25e08384aa80b7) (w 0x2bc053826b0fad 0xb4204ec0650252 0x1db4158401d803a 0xe402c8a4e8157))) (q (q (w 0x17f429283f91c5e 0x6940ad84190246 0x1a746a78df10042 0x3542cf4103803a) (w 0x8471785e102a6 0x4a66a78df1003a 0x276716809d16c1 0x253c17a83651c59)) (q (w 0x9ac10d81210216 0xc940d581a5015e 0xdc5c480e100de 0x384c18b83130016) (w 0x8403081e9029e 0x1940ab81030012 0x37c400e8d4f0252 0xc4c0c040618d3a)))) (q (q (q (w 0x36cc00540af81be 0x194057822900ae 0x353c09481570d3a 0x15e0d2801d1be2) (w 0x53c07084b500a5 0x2c18b81870302 0x15c03080591b66 0x4a40ab8065015e)) (q (w 0x37c400e81a50206 0xc0202bc69d1a9e 0x37e19280618546 0x8fc71781570452) (w 0x6940f2806b062e 0x353c6f8801d0042 0x37a081c0570d3a 0x37e0d2801d015e))) (q (q (w 0x2d82094c1211be1 0x3845c441338226 0xc6c6f882bf0bbe 0x1314055414d9a9e) (w 0xdc0d28b890272 0x272055c69d1be2 0x38408581ab06ca 0x4a413a81330156)) (q (w 0x2c06f83030636 0x1a7402b80090206 0x37c46a78157015e 0x2eda04ec1a5003a) (w 0x15c068876d0996 0xac2068c01d02f6 0x27401d80d11a5a 0x2ac070817f0216))))) (q (q (q (q (w 0xc6c13a8129029a 0x15c34e80df0606 0x55c057800b0012 0x69400e8df11a9e) (w 0x2c01b8db50206 0x740d28157015e 0x40c34e8d4f1be2 0x3401b8e368077)) (q (w 0xec7178153015e 0x37c400e8021034a 0xee081869d1a9e 0x42c00682931051) (w 0x41c06a8881006e 0x38bc090874b02a6 0x1a74081803b00ca 0x840d28df11a9e))) (q (q (w 0x3600e8327003a 0x11a200ec2dd13a9 0x24a4663848f0f3e 0x1e941f287191baa) (w 0x201c0e987fd05ba 0x740ed81d903ba 0x11a2010c3290ffa 0x1e9424789291a5e)) (q (w 0x743fe82dd1baa 0x76c0f987770e4a 0x10cc37881dd03b2 0xca43fe81d30042) (w 0x23441cd8442803b 0x11ac01483f7109e 0x212408c8371121a 0x340c4c7810a8043)))) (q (q (q (w 0x215c1f28ab110a2 0x11ac23684371492 0x42a01dc00d08d2 0x1dc202bc367081e) (w 0xd3402b87730a1e 0x7cc424814f0076 0x265c4228021109a 0x4640d1813b02a2)) (q (w 0xca4415808b0372 0x15e1d789cc8077 0x243428e834d1656 0x8442681f30076) (w 0x4ec0a8882b108a 0x22c08c89970346 0xc9c19481b9003a 0x864e785c4803b))) (q (q (w 0x9ac010827310c5 0xca447484111b12 0x219c047806f000a 0x227c259403b822a) (w 0xc0c0f6818519da 0x1994139898b04ce 0x56400688631a36 0x219c037814b0372)) (q (w 0x22e0608411022a 0x60c1a18e371805 0x28c5ed809f113e 0x1044060808b0042) (w 0x219c0a581b90652 0xc9c00e803b022a 0x350c13f856e8043 0x36c06e849d1482)))))) (q (q (q (q (q (w 0x14e42e2408b81aa 0x6140c180e3013e 0x33c10c843f0882 0xc9c19481b90116) (w 0x454233814b10ce 0x210c52882528117 0x11040c280e3056e 0x119c0678219087e)) (q (w 0x302c16e8aa2813b 0x22c431809d01aa 0xc9c194803b0042 0x219c047814b0372) (w 0xfa00ec01d022a 0x327c3134021835e 0x434601403b814e 0xfe00e84ef0652))) (q (q (w 0xc0dc845f0041 0x13bc0868065010e 0x6e401d803e8043 0x43403280870006) (w 0x7600e802109de 0x8613980191a35 0xee5df8327109d 0xfe3418abf0cf5)) (q (w 0x1162043c1111419 0x135c407817906fa 0x1b14368835c8117 0x27e09d8a6c813b) (w 0x118c051c34d0ae9 0x35ac51840a7801e 0x2be0a28b368157 0x30633c87310aa5)))) (q (q (q (w 0x8b2067c1430d05 0xb0a00ac015002e 0x2a22068c0490096 0x19e438f40db8a1e) (w 0xb3c14283fe81bb 0x2cc206fc1f31af6 0x146455a40e1920a 0xf8431e861c81c7)) (q (w 0x13d424a89d28207 0x10c1dd8834821b 0x2f0437e837d002e 0x234411e86830a1a) (w 0xcfa08ac279101a 0x5c15e8bc1100a 0x115c341850d0086 0x46611e88d10dfa))) (q (q (w 0x2a7a094c38f0215 0x196c04541338826 0x2f0442b84a3101a 0x1a0c22b80bb0086) (w 0x234437e8459002e 0x187c42b408b8a1a 0x1b440da41399092 0x1bf427b837d0532)) (q (w 0x1faa0a5c8d11782 0x1fa43f787e70ef6 0x243c37986c4829b 0x25241dd84d307c2) (w 0x62a0acc7771782 0x350c63c8635087e 0x12c394406b80d6 0x394419c8079032a))))) (q (q (q (q (w 0x24144a483bb07c2 0x346c3bb8bc101f6 0x291c0ca4079869e 0x1c2433189811a42) (w 0x26438c417b91a2 0x38c4413810c82ff 0x387403c418188ea 0x211c3f188450ffe)) (q (w 0x3d407d865a8307 0x52c437898102f2 0x223c72c886e8297 0x33a20c5c7ef102a) (w 0x71413441a38cf2 0x151c30e41af838e 0x20ac07e886e8373 0x100444e87531c72))) (q (q (w 0x11d446641db8066 0x168c18e8c828437 0x8f640e87d88453 0xa6c08281551631) (w 0x319c43c4155883e 0x564417423f87ca 0xa4e2d2858a84a7 0xc7c199892f192d)) (q (w 0xa661498303063a 0xa9c336801b175d 0x213c5b382030736 0x2f2c5d2858f0b56) (w 0x1b1a101c3c30b86 0x29240ff8a6908f6 0x9bc10188570996 0xf741f0801904d6)))) (q (q (q (w 0x132456c814310aa 0x6bc46886630786 0xb4468d86650106 0x193a0ffc849031a) (w 0x1d0460a42038506 0x210c42342a385ce 0x2eda158c0e701fa 0x370c6ec42bf831a)) (q (w 0x1f1c12282930f16 0x2112149c7ff0c9a 0x387408641ff83fe 0x7fc3ff89e1108e) (w 0x57442342938526 0x215c0c084cb1782 0x7fc468871710aa 0x36441e8415d8526))) (q (q (w 0xa4e03783a88303 0x2be217ac5431cc9 0x2ac45b343178aba 0xfdc465431d91ba) (w 0x315c3e38937144e 0xdac18b831d1a1e 0xcac069846d0d02 0xc5e0ff815d031a)) (q (w 0x209463384c50639 0x91438b878b1b86 0x211c42a87ff11a2 0x12cc5f4801e863f) (w 0x57418b831e803f 0xc7e0e689d6862f 0x200219fc18d0655 0x38c21a1cc411c02))))))) (q (q (q (q (q (q (w 0xd0c3c588db0e36 0x34c1b5890b08da 0xc5c0ff88570ffe 0x3874718415d82ba) (w 0x574333871103ff 0x212419f831710ae 0xc5e0c68dc882bb 0xa0a0aec1b102b9)) (q (w 0x5746eb4343874a 0xd9e0c88020869f 0xa4a1b4c4c90a02 0xf0c294850d10de) (w 0xa4e3ff83670ffe 0x1dc4b3814b108d 0x198c149819500de 0x1ffc1e1852911a2))) (q (q (w 0x11b40698e1c8527 0xa4e149885086cf 0x21221b8c2450f15 0x6c41a7815d0526) (w 0x5c238809c8527 0x82413c819906fe 0xedc68d89051bfa 0x10044688709095e)) (q (w 0x2cdc10140178c82 0xfac1f784c7036a 0x845e0807d00ee 0x15c41e187ff06ce) (w 0x7ac11c857a813b 0x339c346865d0b6a 0x1cdc36286c70936 0xfbc26386cb0ec2)))) (q (q (q (w 0x292417382eb07d6 0x2f0468d8667113a 0x1ffc42a8367109e 0x574428809d0a52) (w 0x6c4424834f0526 0x5763b48baa813b 0x1f1c72584db0ed9 0x1d0429f419990ae)) (q (w 0x215c1738c150d0e 0x9ac137826d1796 0xf846f3801907ba 0x6343ff884510aa) (w 0x80e68d85b30ae2 0x9e6236895f1c39 0x62149c2031bad 0x346c5e083e10546))) (q (q (w 0x1ffc0c68de70547 0x58470e885710aa 0x1e04149809d012a 0x169438e4095908a) (w 0x10e20b0c055074e 0x1f4c0b3429387f2 0x2e8442384750526 0xe9c5cf8055031a)) (q (w 0x25604a809d10aa 0x10e20b3c1a10871 0x2b9c260434f898a 0xdf628c86010826) (w 0x43a04ac1b10129 0x2b8c70e40318062 0x21540cc8bc10342 0x25404e84c50a2e))))) (q (q (q (q (w 0x319c42a410f9bae 0x211c33387110333 0xe3604a851715c6 0xd94469848d15f5) (w 0x319c11f88ba874b 0x199c38883a5108e 0x43c1fc838d0e72 0x43e0d884c5013a)) (q (w 0x1c0c08584290d8d 0x2744135801b1a32 0x20c1cb83dd0032 0x4ec1f084bf14a6) (w 0x346c27a84c90dd6 0x2743ff88450f8e 0x10342a2423f821e 0x15ac0858625000e))) (q (q (w 0xd1457187ba871b 0x237451b838d074b 0x355c400438d8a2e 0x9e43c58303167e) (w 0x2f041f3876d08da 0xea642a84c90276 0xfdc0208149135d 0x9e45cc8b3f1002)) (q (w 0x19cc3988acb08da 0x44c1d4880f0e82 0x17a40b5849f0a52 0x1d5433387610992) (w 0x29d2020c8550eee 0x373c0208e1d0372 0x17a4333876107c2 0x16cc422885510ae)))) (q (q (q (w 0x8fc28b8a4b071a 0xe9404e8095021e 0x43c04a8517013a 0x1060d88dd70b5e) (w 0xf84363847b11ad 0xc24425410f87ba 0x14320a4cd1d0032 0x15f4430866d01f6)) (q (w 0x7da0dcc241182a 0x1f4430880b0d26 0xb9c0dc8d1d0032 0x18ac611839705d6) (w 0x2c416286650a52 0xbac1c280c08373 0x215c2f484d30c3a 0x13141dd88470372))) (q (q (w 0xd9c4008bc1022e 0x15429487ff109e 0x199c3b08d1b0b66 0x732060c51714ee) (w 0x29dc02a89d7022e 0x227439b80c0822f 0x27404a804110aa 0x87e67e821e8183)) (q (w 0x1372060c0c10b5d 0x239c0a486170852 0xfac1f780b100de 0x1ffc0cc88010042) (w 0x199c3888847093e 0x262c42a82eb055e 0x29dc0bf8d1b04e6 0x10447d809d00aa)))))) (q (q (q (q (q (w 0x10604a85170182 0x13741a683fb03f5 0x11d41f583ef07b2 0x1bf4333871118ce) (w 0x1042d740c191a2 0x29fc25c40418362 0x2c1c0d0808311fa 0x38143a641498832)) (q (w 0x45e02a8419022e 0x1a0c262813b0245 0x11b43a680e71782 0x2c9211fc0d30832) (w 0x1f1c42b8e4b09b6 0xf8426a81c084f3 0xf7409e813f01f6 0x387426485011782))) (q (q (w 0x1f1c13c8149108e 0x1ffc42a8041013a 0x1c6a0a4c095108a 0x131466b845501c2) (w 0x149c09180e70226 0x127c20c870d126a 0x340c62740e1908a 0x2ac418e855d0b8a)) (q (w 0x644151411389c6 0x44c42b84c9057a 0x52407088471c3a 0x1ffc42a809d0082) (w 0x6c44228781108a 0x341c3c540e1867e 0x1540dc8801048a 0xdc2089cd1b0ffe)))) (q (q (q (w 0x21943d48801188e 0xeec089827905da 0x22745e08737098a 0x45c423847500aa) (w 0x1a0a089c84f0ffe 0x254089409f813e 0x10442a80e1013a 0x714712881a812b)) (q (w 0xbc0aa8e2e8227 0x63404a8df11a9e 0x27407080550082 0x16ac2d18dd48083) (w 0xcfa04ac6470c8a 0x11d404f40418082 0x3866838744813b 0x1cf208bc15d0a19))) (q (q (w 0x119414180110c9e 0xf741cd87cf00a2 0x2154427882b11ee 0x198c42487ff108a) (w 0x2ad444e873711a2 0x16cc31580410a3a 0x10428e82488293 0x13e4262848282ab)) (q (w 0x4ec06880b3097e 0x11341d885010992 0x1440c180030022 0x213c415884d11ee) (w 0x6343ff884510aa 0x159c020814902aa 0x343c62b84ac8293 0xecc533415d9092))))) (q (q (q (q (w 0x9143c58c41196a 0x21543ff80510006 0x39bc50540038b5e 0x1e2c6208cb514ce) (w 0x21543ff8051048a 0x227439b85af109e 0x5540a4804111ee 0x21440f385ae8293)) (q (w 0x5260a4804110aa 0x1b120aac0f502f5 0x5ee141864f07fa 0x292423d847f1149) (w 0x60e333876b0996 0x60c42484e90b5d 0x21542b888570bd2 0x80c2d981490082))) (q (q (w 0x11ec23f83928373 0x199c47287470ed6 0x214442b884d0bd2 0x1040f3c7ff10aa) (w 0xfd20dcc1b90292 0xdec29f85970136 0x1a9c36a8741021e 0x26e35486ab0d5a)) (q (w 0x2f404d82df0519 0x1d5417385310ba2 0x16cc38b87610e4a 0x234449686670eee) (w 0x213447b81e70bd2 0x1ffc42a884f10ae 0x26e0dc81490082 0xcb463782430069)))) (q (q (q (w 0x229201ac2e705d6 0x1e2a0a4c4550706 0x1ffc11482451112 0x200439f8d468373) (w 0x21140de8e0d1882 0x11b470e8cd70f16 0x214446683f307ca 0x343c42b813b0372)) (q (w 0x4020dcc84d10aa 0x196c56c8ce30cde 0xb1402880110ca6 0x16bc46886eb0cc6) (w 0x21543ff88450736 0x21240a18145109a 0x213c02080030082 0x4065ea80508007))) (q (q (w 0x10404d81b90005 0x21141a689068007 0xe5c4238ce303f6 0x12f425f812307ee) (w 0x115412284c50f16 0x21343ff805102e2 0x1bf437586670e22 0x215404d85af11a2)) (q (w 0xf6443c41718082 0x1ca40c881e28373 0x4ec0b8800283cf 0x149c08e80508007) (w 0x2bd42a781b4823b 0x1bd43ac840908a2 0x12bc000864f085a 0xf5c1cb8283095a)))))))) (q (q (q (q (q (q (q (w 0x1ffc0c68de700ee 0x1bc38486670ec2 0x234433181950026 0x2154424884d0d06) (w 0x80e10d8846836b 0x104001809b0369 0x9264b4810a836b 0x287a13ccb111415)) (q (w 0xa8e28d8669096a 0x249c1ec838b1415 0x249a15ec06f0b4a 0x42a06dcab501b6) (w 0x2004176c5f917be 0x146c25b8a210b7a 0x379c02a816107ae 0x5860ca806f031a))) (q (q (w 0x2002184c18d1bcd 0x15420c80c303f2 0x214418482030187 0x198c0ca806f02c2) (w 0x215c426817111a2 0x6d4001804110aa 0x169413c40038136 0x16f417681d082c3)) (q (w 0x18140e84171879a 0xc2d741b5879a 0x7e620c81608007 0x196a101c34f18cd) (w 0x1c44028810f0022 0x212433381450286 0x11b452442798ffe 0x40642288490202)))) (q (q (q (w 0xc42a84c904f2 0xc02081010082 0x3472080c5af10aa 0x7fc42442798616) (w 0xc08086670e22 0x2924236803e8203 0x47442a41ff8996 0x1d0460a8018823b)) (q (w 0xbb61fb81fb06a2 0x29b42628191097a 0x21343ff8e1d0332 0x234437e87111a36) (w 0x4ec42a866705ce 0xc346e04199908e 0x12fc32788a3098a 0xe5c02580b301f6))) (q (q (w 0x1b0c24f81e703c6 0x79e09d86670ed6 0xc09d811d0331 0x476020809b0202) (w 0x1bc29380c31bcd 0x193c60a837a8187 0x666173807710c2 0x4c061884701ea)) (q (w 0x474341819501ce 0x26c00188d10cc6 0x21543ff818d0202 0x305419940038082) (w 0xe00185ae8083 0x328204dc9c502cd 0x169404d40c39116 0x2804085409b874e))))) (q (q (q (q (w 0x47657f81018242 0x1b60c9813b00d9 0xa0b3c39b0e51 0xc471740038362) (w 0xc261a58b468063 0x189c077843b0f51 0x1564184884715b2 0xc7600188d10cc6)) (q (w 0x1882196cb5f0961 0x6bc00c434f8b42 0xc746eb43518cca 0xd5e1ab89d0863b) (w 0x1f3c232873d0c9e 0x198c375873707ba 0x23441cd889d0506 0x213442288f7109e))) (q (q (w 0x16cc3158ab50ffe 0x2ecc53243678a3a 0x2aec2868847078e 0x292423688d10dfa) (w 0x10a40088a3286e3 0x11a4383842106ee 0x3ec031437794ca 0x39c0c88377108e)) (q (w 0x1fc5a4814306e2 0x198c38483e108da 0x211426588d11492 0xd9c3ff884d10ae) (w 0x36c42740638006 0x1ca43bb839b0e4a 0x21344228de706a6 0x1fe3d58847031a)))) (q (q (q (w 0x36e5af881f16cd 0x207c2c78d030b85 0xf8423682b50f16 0x29241f3876b07ba) (w 0x215c42284cb0cce 0xc74031807f0c2a 0x158c14440638006 0x18c424407f8b8a)) (q (w 0x7fc43d40639bae 0x3f460543679182 0xdde128862486e3 0xdee1a2848b0b8d) (w 0x1d0a1c2cd290341 0x173c2ea8579055a 0x12f425f83f7072e 0x2f2c42788f7070a))) (q (q (w 0x1ddc3aa87ff0b66 0x9ac137826d0c56 0x132400c83dd0276 0x346c3ff818d1bce) (w 0xe2e5a4810a870b 0x132409d86b10696 0x144428288a4871b 0x188c39785e70416)) (q (w 0x11b423784730d16 0xe34423807906a6 0x1cdc1c2885707ba 0x1ddc44e876b0e4a) (w 0x18543ff884d0cce 0x2d2203cc0030b66 0x121c53243858916 0x1e4031438d881a)))))) (q (q (q (q (q (w 0x1e64228dd7063a 0xf9c3c58d0300fd 0x106430883e510a2 0x79c30188568727) (w 0x211c0f184c919a2 0x6343ff884d0726 0x1e418e8003093e 0x18e19f884500c6)) (q (w 0x74a03ccb850215 0x1b34222868f10ba 0x5de206817708ce 0x189c0f1c55f0215) (w 0xdec144417782ee 0x27440d08b2883cf 0x23ba144c34d06ca 0xcfe2338469081a))) (q (q (w 0x7f4312437b8242 0xc7e0e9831e83fb 0x1ea2036c8e100d9 0x3b442380d3091e) (w 0x17ec542439381fa 0x1bc1c9850c874b 0x1b21c9c36b07b2 0x1b61d3820308ea)) (q (w 0xea62ad8bd910ed 0x41e0838111063d 0xea218fc735168d 0xfac15a43a98a32) (w 0x223c0ff88ae8763 0x140466282ce876f 0x21b41b387ac8777 0xf1e1a68d3286cf)))) (q (q (q (w 0x3e407986dd06b5 0x814050435b81fa 0xa2c143866c87f7 0x1434167807d07fb) (w 0xa3a1ffc7770cbe 0xd64336428f8552 0x1534145828707f6 0x7cc5a582cf1656)) (q (w 0x213c415884d0ffe 0xfee3bb87250cbe 0x7cc03e828f059d 0x1964735428f8086) (w 0x253c024c049046e 0x3cc07c81910d42 0x48402e81008813 0x19a402ec10b06be))) (q (q (w 0x64c14781968203 0x21120c9c9050d6e 0x65e42688491576 0x21604286530cd5) (w 0x60a1afc4450bb9 0x1004518440d8bd2 0x109e4a188008823 0x254a216c4751491)) (q (w 0xcb65e0846d065a 0x28c407f80f70df5 0x215c0cb83e11492 0x38e446886fd108a) (w 0x10ce3bb87550802 0x240af83ad0335 0x10e620d858282bf 0x6820acca4902b1))))) (q (q (q (q (w 0x2932220c091173e 0xb0a221c8ab1a7e 0x1d542ea83f71972 0x3470f44458eee) (w 0x143c5d889bc88bb 0x10043ef445f919e 0x11dc069803288cb 0x9ac1c4446b88da)) (q (w 0xcc62c81f9029e 0x1c942998d7b0a8e 0x21e42d282c50eee 0x11c64e188488713) (w 0x11de1a58b8500b9 0xcaa241c07d1015 0xd2c03c4487858a 0x11419b448b90a6))) (q (q (w 0x1ffc426894f1212 0x9cc4c582db055e 0x15c44288d1b0cca 0xc0c2a08940866f) (w 0x258a246c5e51316 0x12564c583030d72 0x16ec2a3863907b1 0x1bc11085890b1e)) (q (w 0x1266139894f1212 0x140a24dcd7b1089 0xfdc29a85d30a8e 0x39c2348467069a) (w 0x1c9468d86b7059e 0x10a4380449d8eee 0x128e1d38aae8853 0x3aa255c2d1066d)))) (q (q (q (w 0x1f0c400843b0212 0x253c03784eb1bae 0x21440db82730f16 0x6944268e2900d2) (w 0x3ae2558567066e 0x11a2084c17d05f1 0x1ddc39280a70146 0x190423780aa8147)) (q (w 0x11b405180330802 0x21242658a490706 0x213442b88cf03e6 0x186c1e18571058a) (w 0x28e2b380eb0a3a 0x29e3bb872508bd 0x28c2049c093084d 0x1b4c08483b5089e))) (q (q (w 0xcc23781490bce 0xe0c23687c30126 0x21242658a49181e 0x213442b8487014e) (w 0x1c442d986150ae2 0x1ddc39286670ed6 0x159c05182c50c36 0xe941c5409381d6)) (q (w 0x104442440a38876 0x26941eb40a790ae 0xf0c05381b7072e 0xb44055c18d08ba) (w 0x147430d88cf0213 0x5262b380eb0126 0x24c0a480a304ed 0x42a049c56701d6))))))) (q (q (q (q (q (q (w 0x5261a58b49071a 0xce4728846f0059 0xf74040807b07c2 0x2134422872917c2) (w 0x234437e85b30ffe 0x27341cb87770e4a 0xb140a4803302be 0x3ac28e80930ace)) (q (w 0xb74214402d890e 0x11b41c28a650842 0x10cc52483e10066 0x2114424885707ba) (w 0x24c0168615058a 0x3ac28e82470ace 0x3dc0a3864082bf 0x65c265839d01fe))) (q (q (w 0x21144248857014e 0x6cc0d8802d0ffe 0x57c22e88d10dfa 0x3ac049851d048e) (w 0x747258332805b 0xf9c03f878b04d6 0xcac33386c3108a 0xb407582c50f56)) (q (w 0x37200ec5670126 0x56428a838708de 0xd4c6bd8be107ba 0x1c94426884510ae) (w 0xb404985710eee 0x76162801d0066 0x231418189a91a39 0x159c075801d0b4a)))) (q (q (q (w 0x126c426401d805a 0xb8c68185c480ff 0x2f84287878b0a8e 0x2134422807f036e) (w 0x159c3bb872501d6 0x24c016801d08ba 0xb62058d0a803b 0xcca03fc3a70335)) (q (w 0x24e361876b0d82 0x87453982151665 0x10ec5f640dd8a32 0x5661ba807881d7) (w 0x159c00e83930639 0x56621d815882bf 0x5f62b08b4114dd 0x159c16e81590f51))) (q (q (w 0x16c46364197803a 0x4ba10ec197042b 0x159c10e831f0612 0xe9c118421d803a) (w 0xd2c0bb423180aa 0x16c41188dd682ef 0x159c5488231832e 0x140cd4247803a)) (q (w 0x2f6c276820102e6 0x12141c889890502 0x286c29185c1087e 0x5dc1238581168e) (w 0x65c2b382c50462 0x188a0b9c21d003a 0x57c0ed41778876 0x14a416288490fc6))))) (q (q (q (q (w 0x20020afc3c3003a 0x25e43c589a509d6 0x392c1f987a90f86 0x74428898b05ba) (w 0x66e0c683c3032e 0x4260cb810902be 0x215a0afc1731bae 0x11b45a341db832e)) (q (w 0x21242658bc10403 0x5cc2b3801d03b6 0x16e4714417382be 0x159c00e815f02e6) (w 0x33ec31685ca82bf 0x19943aa86951916 0x346c3bb86570e8e 0x262c16b82db0cce))) (q (q (w 0x1ffc428885704e6 0x185400e85290ae2 0x233c28781970ace 0x9440af82350212) (w 0x375c0af801d0ace 0x57c00e856704a2 0x6c44d289c282e7 0x5ce0b983c3036e)) (q (w 0x375a0cbc58f1915 0x742b3825102e6 0x944084417382be 0x5cc0af801d0ace) (w 0x159c0af82511bae 0x105c54f4109803a 0xfac53486c682bf 0x262c237847305b6)))) (q (q (q (w 0x215c3b780330116 0x128c15887ff10a2 0x159c08489910a32 0x15c40c482c5003a) (w 0x624031801d0212 0x66c00e81090ae2 0x57c085408b9bae 0xa7c0f2821482bf)) (q (w 0x128c59e815f0846 0x8520b9c5191322 0x42c2af887703be 0x62628c899106fa) (w 0x108c14f81e51519 0x2402b419b8a32 0x5cc0c485190336 0x159c4c8808b001a))) (q (q (w 0x1e3c08482c5003a 0x7600e85670212 0x10e202bc34509bd 0x69c454408b891e) (w 0x1a241458b688213 0x8e400a81738cda 0x339c16b8d131c4a 0x21440f985490a9a)) (q (w 0x213447b8b4b109e 0x199c36182c50ffe 0x1d543928d1b0cca 0x626315801d0eee) (w 0x19b42ea82ad1259 0x3fc07b8e2508a6 0xfec0f989bd0a9a 0x23dc5a5884f10a2)))))) (q (q (q (q (q (w 0x346c33282c5109a 0x743bb87550e4a 0x21120c4c18908ba 0xe5c1e5806f07a6) (w 0x26f451e8d13069a 0x213c428885703e6 0x346c332884d11ee 0x227439b87770e4a)) (q (w 0xe520c4c189003a 0x71c089419b8342 0x6860ac85ae8227 0x69e2c8830b1915) (w 0xb5c3d481a110ae 0x9cc4c582df05ba 0xb143ff884f10a2 0x199c3a381890a52))) (q (q (w 0x35421241a1803a 0x138c70b8185087a 0x341c1cd884483b7 0x24ec0a888491a42) (w 0x21120a8c84f0276 0x12cc2008a2f167a 0x76c6d88849098a 0x10ec5378dd916ce)) (q (w 0x1e2c2b3815101d6 0xb447148069036e 0x69446887090a2e 0x74427845d001a) (w 0x732075c1a10312 0x2ac29e84eb00aa 0x375c3c5808f12f2 0xb447148069036e)))) (q (q (q (w 0x151c0d081890a2e 0x215c2c882730b76 0x199c3a3884f01d6 0x292047c851003a) (w 0xb144558443056e 0x17ca055c08f003a 0x3ae4fb8bc10862 0x159c16e86030f51)) (q (w 0x3cc4054151811e 0xb5c1858d608313 0xb7c139898b0cce 0x239c15a8bc08343) (w 0xfbc1f582db0ed6 0x164416f898b0cce 0x23c0a88857039b 0x214400e884f0ffe))) (q (q (w 0x142419781e0811f 0x159c055885702a3 0x7442788510a36 0x157c48040ab811e) (w 0x2f746ec89630966 0x39c0dd41df8bca 0x25e41a6893b08b2 0x2ac6eb850b122a)) (q (w 0x6dc3c588d10dfa 0x11741688e2900d2 0x123c0694069811e 0x1244209844a811f) (w 0x2ae30b85fb09c2 0x325a00fc4e3003d 0x7e00f8dc31562 0x24220ddca9d0aad))))) (q (q (q (q (w 0x21f20f0c22304da 0x18ac03485b311ee 0x1d5439287ff0c2a 0x346c33281e10eee) (w 0x74427884d0ace 0x188c5b885f6842b 0x8542f288ab0886 0x159c00e82c50a36)) (q (w 0x84c28b8900843b 0x74162821d0ab2 0xc8a10ec56700d2 0x1a42b3801d058a) (w 0x91e0f0887c8463 0x22ac22186b90bed 0x74162851b042a 0x85610e800d0ace))) (q (q (w 0x8542ac89010462 0x359210ac0690ace 0x78416b821d85b6 0x213c47b884d03e6) (w 0x199403485b30ffe 0x743bb87251a36 0x266a118c5670c2a 0x9461ec834d16ae)) (q (w 0x1ea403480a30acd 0x230a118c23105ba 0x4cc554428185be 0x2124582832a853f) (w 0x175c52a8a490f8e 0x34442368b270a46 0x84c28b8857168e 0xb14118821500d2)))) (q (q (q (w 0x290210ac01d0ace 0x6dc1a7878b1a06 0x1a410985170ab2 0x742b382c50462) (w 0x2dc45e8401d842a 0xec2034c41b12be 0x16442658a4907de 0x213c42888571092)) (q (w 0x42a10ac6670ed6 0x8c61c2834b130a 0x142027c417009d 0x1d1c01a402f805e) (w 0x20aa028c66710b2 0xc3f142ad803a 0x1b12001c2ad0652 0x2c4518864f0856))) (q (q (w 0x38341eb8801072e 0xac63ff8a490706 0x6f421d81051235 0x260c1cb87a902ba) (w 0x2e6c42383d71002 0x1dc15888570916 0x25943c5806f00fa 0x2274122802107d6)) (q (w 0x1ffc42887e31092 0x233c001832b026a 0x1f5424641058a3a 0x214400184950942) (w 0x1dc158847082bb 0xfac3c5806f00fa 0xcac09a82450042 0x21443f187ff0006))))))))) (q (q (q (q (q (q (q (q (w 0x416082815d10ae 0x11020aec58116f5 0x6440aa42b1874e 0x2124010886f00fa) (w 0xf0c3ff88510fc6 0x288a0aac765108e 0x13145e0846d19aa 0x4d446783a70122)) (q (w 0x24608280030656 0x14a42b881550005 0x108a048c091020a 0x161c1d5876503a2) (w 0x29c459e897b02be 0x41404885190ebe 0xb44001832b026a 0x237c3ad842e8123))) (q (q (w 0x41603e807710c2 0x262c0108753055e 0x23dc40080b1113a 0x24430a801d0ffe) (w 0xcac001813502fe 0x5563f1862b00aa 0x814058807d0cd9 0x215c40080211cbe)) (q (w 0x1c94427884d11ee 0x44c4c582af0eee 0x5543f18d1b0cca 0xc09a817f0122) (w 0x17520aac0550656 0x4140678407016a 0x262c0108753055e 0x1f8c47b8849113a)))) (q (q (q (w 0x185400e87ff10a2 0x57e0aa80910006 0xfac0eb85eb0cf1 0x132c111877507de) (w 0x16444c582af1cbe 0x213447b8849040a 0x1c94089884f10a2 0x346c3bb815f0cca)) (q (w 0x20020aac1550122 0xc09a80551442 0x28ac246415f8a36 0x214410a85e5149a) (w 0x57c28d80030c2a 0x5fe15a845482bf 0xfbc1f5871712ae 0x8562dd874f0e92))) (q (q (w 0x1c443b583eb02fd 0x2440af832a82ff 0xabc0d3415582aa 0x52c0c8886e82bf) (w 0x57c42b819b1092 0x1bc03b8967108e 0x214467382730042 0x14a430a83c3109e)) (q (w 0x44c33387470d86 0x145c59e8d1b0cca 0x125442b414b8006 0x9cc037815f12ce) (w 0x213c428802119ce 0x1d1c36185290c2a 0x346c33281130cce 0x2440aa814b0006))))) (q (q (q (q (w 0x52e61088ec8123 0x55614d841f0901 0x5540e981d10b6d 0x5562f2813500aa) (w 0x1f8c0d880910fc5 0x299c1cb80a68123 0x38344008231108e 0x914236878b1692)) (q (w 0x1ffc42488571492 0x186c467832b026a 0x29e001851d0122 0x10ec4238cd1013d) (w 0x29c2fa846d0696 0x69e001809116b6 0x158c2c789ad14cd 0x4ec2e285c300d2))) (q (q (w 0xd440ca80e704d6 0x200465e806f0a1a 0x4d4427884d11ee 0x1540d380910656) (w 0x198c44e87371a36 0xc3bb872511a2 0x17ac2b94069814e 0xfd437786750856)) (q (w 0x292426583831cba 0x23dc42b8849048a 0x1cdc1e187ff109e 0x1a404885b3113a) (w 0xdda034c1a7014e 0x186c28b895d14e2 0xd42053c559169a 0x37bc00141a780de)))) (q (q (q (w 0x24403480a7063e 0x4e20e8c0030656 0x16e44238cd11c16 0x1d9419580a703a2) (w 0x1a6001809100d2 0x29e001861b0121 0x146c5268435143d 0x4d45ad8155014e)) (q (w 0x29e04880030656 0x1cd446783a70f0d 0x2a9a09ac0910006 0x1e2c40f80db1a06) (w 0x2445e0824508da 0x212426587ff0006 0x1a409a80a710ae 0x4d628d829e81b7))) (q (q (w 0x11b45b38af71a85 0x91452485650f16 0x215c3ff8a791336 0x24405381351092) (w 0x36c03480030656 0x1e3c3c98dee814f 0x1a40018091014e 0x16a2001c2d10fc6)) (q (w 0x744158003031a 0x7619482ac8007 0xb443f1800300c5 0x18e0b48c7e8007) (w 0xa034c2e70481 0x295443d4003803a 0x254c6dc401d8f92 0x29e0a58a4c8123)))))) (q (q (q (q (q (w 0x22ec45682051185 0x4e614a800281b7 0xa0a5c3150005 0x8ac00141558626) (w 0x636117800282d3 0xa0e8c5e10005 0x58c001416582ca 0x56e0ad800282c7)) (q (w 0xa0abc1570005 0xc04001415382a6 0x8be18d80028457 0xa118c3250005) (w 0xbec0014295864e 0xa7e17e80028537 0xa156c2f10005 0xa7400142b585e6))) (q (q (w 0xade4108002853b 0xa162cb510005 0x2ff400142d185ee 0xbc64f1800285c7) (w 0xa179c8950005 0x31ec00142f79142 0xbf6643800285f7 0xa180ccb30005)) (q (w 0x27d400143139256 0x96612c8002862b 0xa18dcadd0005 0x2e24001431d8c76) (w 0xc6618c8002864b 0xa193cc510005 0x1a1400143299b16 0xcde56280028657)))) (q (q (q (w 0xa19ccaab0005 0x32c4001437593be 0xdf63e5800286ef 0xa011c0230005) (w 0x1840014385969e 0xddc271805e8007 0x25642ea405f845e 0x18607980b5016e)) (q (w 0x93c44382d51165 0x1bfc30240b58832 0x22fc20c80b50c26 0x329c2e740b5910e) (w 0x22b2127c9591082 0x81442042d59ab2 0x5040b64205906e 0xc0c11787d9099a))) (q (q (w 0x1cb410541419046 0x2e0a0b6c88506b6 0x82e3e2883312a6 0x772086c4750219) (w 0x2f3a0abc15702a6 0x81441d43778a22 0x4c34142059072 0xe1e4688663032a)) (q (w 0xe2e0b181650de1 0x2c6c4a984010d7d 0x234437e80331062 0x254c26d84fa871b) (w 0xe4641f88410f8a 0x5960b1816503b9 0x22bc45b8c431bd5 0x69c4e143939082))))) (q (q (q (q (w 0x346c23c873904e6 0xb7c0288836834f 0x24fc712811319b6 0x18ac11083958ef2) (w 0x38b21cec93d0ae2 0x24fc11082731212 0x24f41ce81ab0ef2 0x183412685ac873b)) (q (w 0x2042126c39d056a 0x9cc71282651212 0x14742518738856b 0x21842678342873b) (w 0x75c03b85e90dce 0x99466d89990cba 0x9cc712830b060e 0x24fc42c8113072a))) (q (q (w 0x1ce41e1893d0ef2 0x63c00b434388f2 0x336c4cc87ef1cb2 0x9cc71282651212) (w 0x6ac22e8779127e 0x81c1ce8343127a 0x8842b881690b4e 0x36c16f8204802f)) (q (w 0x88400b80db98e2 0x69c49e4017849a 0x9362048194834f 0x18ac1a1c3951279) (w 0x93428643958ae2 0xabc1308482849b 0x81c49e82730042 0xc19384e50162)))) (q (q (q (w 0x71c42c83030456 0x1de423c893f072a 0x30e21cac0170a3a 0x163c0eb839d8422) (w 0x16b430683ab846a 0x1f403b80b10cb2 0xc0c15780210006 0x199c3a388590226)) (q (w 0x11e449e8779127e 0xe5662f8017072a 0xeae2c483ab1925 0xe4c2c8839d0cd9) (w 0x21841d58c7101b6 0x64001807d0162 0x9cc0898303055e 0x1d1c49f872710b2))) (q (q (w 0x199c3bc8d1b08f2 0x24f41ca80170a3a 0x62c019401798be 0xad43da89c308ee) (w 0x202a1c9c2731212 0x9841cac0030162 0xb6c1c9839d8442 0xabc181801705ba)) (q (w 0x1f4037885b1316 0x24fc0898d1b0032 0x4121c9c2730ef2 0x30e41b9852d1642) (w 0x389413986670e8e 0x21aa1b9c779127e 0x90c0eb86d901ea 0x1de449f8e2506e6))))))) (q (q (q (q (q (q (w 0x6403b898b055e 0x81c1ce82731a36 0x122c4198bcd0066 0x20dc41789c3064e) (w 0x64037807d0726 0x5c30a851d10b6 0x1bf43318d1b0c56 0x44c44e875311a2)) (q (w 0xabc1818779127e 0x33ea1b9c2731316 0xeae11c83938f22 0x1f840f9890905b6) (w 0x44c2b883730fde 0x262c1578779127e 0xe4125437384e6 0xcc0c580550336))) (q (q (w 0xad43da879508ee 0x91442d82211212 0x44c68d801900de 0xb741398779127e) (w 0x75c0f981d48073 0x2c432c880b0e62 0x185416d80390006 0x262c1578303002e)) (q (w 0x6403b807d06e6 0x1de449f81131a36 0xe6333874704e6 0x20cc11080b90889) (w 0x18406780030d06 0x256441c81050162 0x5c30a80190072 0x22743a98d1b0c56)))) (q (q (q (w 0xc0c3bc893f0226 0xdcc139898b055e 0x88400a83948073 0x7cc484894f05b6) (w 0xe43f787e10fe2 0x44c18182af06e6 0x1de449f898b04e6 0x4161938c448073)) (q (w 0x62e11d8791052d 0x305411dc80b1a39 0x3f443580cf05ae 0x122c6ee8033040e) (w 0x1f44e183271126 0x24fc126806f1c8e 0x147446887790cc6 0x20ec3f9881b002e))) (q (q (w 0x15c401c88c91152 0x24fc39382468497 0x22c444e87790ea6 0x20ec454824b0212) (w 0x185431580391036 0x1b5c0eb4039802e 0x128c341830b111e 0x242415a82cb115e)) (q (w 0xb5c16d898b12fe 0x44c139802100fa 0xe74125c779127e 0xc0c16b802100fa) (w 0x9cc4c5811305b6 0xad63bc893f0a3a 0xfac1cb817b0951 0x20cc55784cb07de))))) (q (q (q (q (w 0x1f403b87510946 0xad43fd88410042 0x5ee46887090a3a 0xc1c32b804517f1) (w 0xb6c71282670616 0x1fe40f982731316 0x5ec3ee87ef0fc2 0x5ee2b88779127e)) (q (w 0xad6453815f115d 0x202c11080b10005 0xad40f9890906e7 0x6418182d700fa) (w 0x9cc4c5811305b6 0x24fc33387471a36 0xd043a843958ef2 0x28f4130822d00de))) (q (q (w 0x256410288390042 0xe543fd88371082 0x1f9a1a0c89d0e6e 0x99c1cb839587aa) (w 0x9cc51e834d078a 0x1fe40f98977045a 0xd043f787e10fe2 0x22743bc8737127e)) (q (w 0x33ea0bdc61502f6 0x1a5c60a8d1d0616 0xe5c141865510c2 0x1dc2518893155e) (w 0x15c41268e4700fa 0x24fc3f9881b117a 0x78410e43418ef2 0xd0410ec1091162)))) (q (q (q (w 0x198c49f872705ae 0x22a446488d10ef2 0xe40bd881b1076 0xe600b86150a3a) (w 0x3f455d84991b91 0x1bf4064845d0a3a 0x24fc333874711a2 0x76c5db8e2d0ef2)) (q (w 0x37c40068d4f045e 0x314324417b834a 0x4141158003006e 0x14740bd8e250442) (w 0x1a743bc893f0192 0x7cc6a7822f1be2 0xff201bc1ab1c5a 0x353405083590a9a))) (q (q (w 0xdc01d822d054a 0x7cc5db84011c72 0x37c4716822f03b6 0x340d2862b1a9e) (w 0x1d4c06481ab08ba 0x142431b4037913a 0xcbc16d80450316 0x9cc16b8e2504ce)) (q (w 0x1f743f787f903e6 0x3240d585710362 0x1de449f889d12ae 0xd3460c8cba8077) (w 0x8b41398a3d04ce 0x1fc43fc897703e6 0xdc01d81b10fde 0x22743bc8737127e)))))) (q (q (q (q (q (w 0xe406481ab08ba 0x222c2d34017802e 0x5c28e83291396 0xe616f8cda806f) (w 0xe5c05083db1009 0x144411682c3069a 0x1a8403780831356 0x3e4137866c818b)) (q (w 0x14344a7824d00c2 0xb5c3aa88d10cc6 0x21f2082c1c70eee 0x347416f823905aa) (w 0x3140e3810504ba 0x1d543bc87270b66 0xb7c45640c58eee 0x18ac01c80c502f7))) (q (q (w 0xc0c0348d1c86b3 0xb0c2c783b90c1a 0xd42034c62b11e2 0x14ca1cec26104b6) (w 0x256468d839d1486 0xec641b87790e4e 0x216c00c8bab105d 0xe7429b834d0762)) (q (w 0x256441f883900d2 0x346c1ac87fb106e 0x11e4034c7790e4e 0x216a01bc017006e) (w 0x35f465f43599ab6 0x265447843b18f2e 0x2424039826b0762 0x144412343b58d42)))) (q (q (q (w 0x71c08280730762 0x24fc30a85b3076a 0x1ddc3aa87790e4e 0x1ed40638032848f) (w 0xed66be87948763 0x91c40a889b11b6 0x91e68d862b00ce 0x91e12380d716b5)) (q (w 0x91c3f080671a89 0x5c01b86150c36 0x198c0d7824c806f 0x9363bc893f11a2) (w 0x9e21e2c0831ba1 0x14dc43089a1182a 0xf641cb834d0506 0x81c4e1889707ae))) (q (q (w 0x208c64b887905ae 0x1f4041807705be 0x7cc140824d00de 0x14741948571006e) (w 0x5ec3bc8727002e 0x27e46e8427988f2 0x1b5c025883313a2 0x1fec0fa86d90a5e)) (q (w 0xf566d0826887a7 0x174c2e883f707a6 0x304434a86a7051a 0xd44059826d182a) (w 0x1fec2b8850d032a 0x234437586631a36 0x1ddc3aa8779127e 0xf5c1cb8282851b))))) (q (q (q (q (w 0x1d440cc89c31066 0xb9c146806f00fa 0x1f84420883f194e 0xdc13c87fb106e) (w 0x1de4393825084f3 0x89432d8d6287a7 0x1a8403080f9041e 0x1ddc3aa850d129e)) (q (w 0x1de439381f30a66 0x1bc04181b887eb 0x22d44de83f5069a 0x16cc16f882305aa) (w 0x5ec0dcc7790e4e 0x166402383ec85ab 0x1a8447882c3002a 0xb5616a83e8808f))) (q (q (w 0x1db431983c10d9d 0x2f605e88df0556 0x2f40fa801b0459 0x198c286819501a2) (w 0x1d542e8876b11a2 0x1de439385310eee 0x1d4205ec6670ec2 0x20e405e806f06da)) (q (w 0x21044ac883f194e 0x1fec41b87e1049e 0x9e43bb875505aa 0x127213cc037002e) (w 0xb3c07e80330696 0xaae3bb865f03e6 0xdb629982111a61 0xd345ac43c183e6)))) (q (q (q (w 0xd2c233846914ae 0x7cc07380fd0066 0x151c40b803287d3 0x1de439385350412) (w 0xb6c608823a87db 0x24fc03b807d0c9e 0xa1c1458571049a 0x7240f987790556)) (q (w 0x3b41d8423b8556 0x2344331850d04f6 0xec603983b4850f 0xca411d889b050e) (w 0x8ee28e801704f2 0x1fbc4a7826b184d 0x25fc1818372850f 0x1b0c16b82710666))) (q (q (w 0x1e0c3bc893f0cce 0x9c610387dd1afa 0x35f413880710f05 0x1fbc62281f3050e) (w 0x9e428e83290476 0x14441fa4071802e 0x1de449f81af049a 0x1bc0f983d28477)) (q (w 0x397c336804684e3 0x1a0c16780b90552 0x37ac116838102da 0x21cc43d88050a22) (w 0x1f4041807704e2 0x18542d981f30476 0x1ddc32f87790e4e 0x119c52b8622808f)))))))) (q (q (q (q (q (w 0x3b401987b5091e 0x198c286827b01ce 0xeca0b6c04711a2 0x327c09683790872) (w 0xc05480050012 0x954550825719ee 0xf5c1ec899b0b86 0x1e5444d819f04fa)) (q (w 0x20c03983b110e2 0x26023816d00de 0x1a8410782230375 0xf4c3f740a9929e) (w 0xf243f3412d80de 0xe045ca80a9025a 0x25dc0f98deb137a 0x1f743f787f10ff2))) (q (q (w 0x1ddc39387550012 0xdc2d980710ef2 0x2600b82790c2a 0x2f341228d7d0f11) (w 0x1c63f087fb0652 0x1b642f682c90ba1 0x1aa43bb8755046a 0x63fd81f50002)) (q (w 0x2f341f1826b0031 0x196c631416d8ff6 0x99c00d8381041e 0x5b20cfc22d054a) (w 0x184068819f0002 0x18542d9850d032a 0x198c68d88410ff6 0x1d543bc893f11a2)))) (q (q (q (w 0x20e44ac88370eee 0x1bc1bb87508003 0x1c441c800102db 0x20dc3f087790e4e) (w 0x147401b82790012 0xcc44a74001802e 0xf641a6838c8013 0x1bc04183171386)) (q (w 0xde0d5800d0012 0xfb41a683d9062d 0x218439883c10b9a 0x1854004806f0106) (w 0xb3c0e4828b006e 0x1de43bb87270cbe 0x6ac07e85b303e6 0x38b400b800108ba))) (q (q (w 0xb7c1b640378002 0x1c62d989ab0a22 0x2d6c1ec80071599 0x1c41388d7d00ce) (w 0x2184398869d062e 0xa2c004806f0106 0x340f982cf0392 0x1c9c22e81ab01fa)) (q (w 0x38b43bb865f0ef2 0x1e0008017006e 0x11e46f8843b16bd 0x2628e8329188a) (w 0x1be416b8bab0151 0x8b41c087e7069a 0x243f88deb09fa 0x1fbc0f987790e4e))))) (q (q (q (q (w 0x11740d580070fba 0x600b85b30002 0x18ac2b8825d0685 0x75c36b803e800f) (w 0xb6c44b8121098a 0xb7c60185f70472 0x8840d3822b10b2 0xa9c003897f038e)) (q (w 0x1f40f980010296 0x202a003c571049a 0x216413980098226 0x1d9c16d82cf0172) (w 0x1c019893d01fa 0xa9c12681f300fa 0x24fc46886630002 0x15c43bb865f0ef2))) (q (q (w 0x4a4311400782f6 0x181c1628c7d0c42 0x324a003c001000e 0x1474125401783ca) (w 0x198c0f98340806f 0x88401b88a911a2 0xa9c28e8007002e 0xeac71240078002)) (q (w 0xde139898b05b6 0x1f743f787f303e6 0x24fc00082a7000e 0x18a2003c5710ef2) (w 0xbec303858f1376 0x1fec3158035107e 0x389414186d8807f 0x2abc1858221072e)))) (q (w 0x20cc01f8841002e 0x1bc03b87511386 0x20ec139898b0042 0x1fec41b87e101ae) (w 0xa9c28e8571000e 0x24fc33387470002 0x78ef2 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8486322028005226135667),(1,56826228947471803238989939),(3,594282251735206907325923090464),(4,6125881929959698877265557072265222),(5,98967590600843),(6,1761313),(7,14161666199),(10,517972787932028935),(12,15975096559308430893070),(14,9298086840440665522208),(15,344406966280491762763824093203456446103666),(16,508925451738275854),(17,131955824672880),(18,9150643533480057020530),(19,1558357079889764378),(20,1058472920454586482),(21,986406528108871734),(22,8671010166567827906707),(23,1035941726030602273),(24,35394975372388326405099088443415281697),(25,14362787926),(26,911161350079068966706804662306),(27,747749939793731269509039538208),(28,1117019163639341095),(29,76171182131349387075633185),(30,972895731307823218),(31,500937685324439255453691474191331690463280),(32,14906410396426915037216),(35,343046002966314916616013626080507443019807),(36,32038342194380374152462342),(39,1121513417150193778),(40,41210936098284923925827270653329555488),(41,64080706283422559432220811),(42,14698537099),(43,9335174029561348972757),(45,1121514519010885746),(46,118211728760985),(47,1139531116073803933),(48,916146359717950851494646571027),(49,76473745654628384809033758),(51,139104395567159),(52,42041866001037499677170813510122471455),(53,616566985867926131068355354738),(54,581898014790249660051473293334),(58,1486237360290619402),(60,139104932790472),(63,71032472540147878844317811),(66,193128923104871765245213884422),(67,968389382498361479),(68,11437499269896189689875),(69,1121516718168154259),(71,1121523315238363289),(72,76171477184652579866853408),(73,8356662269522702788168008744583200),(74,626472622171540064920122228850),(75,8486470661086244921458),(76,131956093378672),(77,1139543212648259791),(78,8080218887670598983702),(79,8080070268882895757334),(80,307043890308155370334700486690),(81,136905372147826),(82,9335174029561348718773),(83,76473745587107379572523122),(84,19940691831600253590834419437995835406),(85,616563963110808357464184045682),(86,1139543211708235809),(87,2150160748464547250445959834099739),(90,623996741834741925980799418482),(94,11419330894642318225394078739796773378474461356046),(95,116560246309013),(96,34396654800144120740663952096905920540),(97,9335137998015080857772),(98,2765620475704093335794492169065336953926582303),(99,1121528812796190873),(100,131951999451169),(102,950359589014364275),(103,409845160357314579),(104,58830448975883),(105,127008090284239),(107,119309226369078),(108,1058472919313989746),(109,623996742056138889707431813162),(110,74962256311735307656568946),(111,886458763679773548575596142614),(112,74961924144194459591065720),(113,76473450479741743960539250),(116,55009482455701102111481881),(117,7545365893840223697830371217801248),(120,522480784801194034),(128,9335070433024211624050),(129,62476170260689030679289814082226888738),(130,38884584281562563884103205838370627598),(131,8523364149783419871370),(132,8855491124144945102947),(133,1736904),(134,36574249204354882860220447),(135,15054128499943426088992),(137,20268843043),(138,65890700316498841330507798),(139,571990866776021933899389329430),(140,7600454922966447415318),(141,1139531115671011442),(142,968387729607016562),(144,14564384921),(145,990912328974418034),(149,104575441104955036557066263),(150,5111763977949803382188908650676239),(151,9187564043226314358990),(153,1121520566727778418),(154,76171514199766513856766066),(156,12148170866),(160,76473708526932161615626271),(163,10276976397484404739489798),(164,9187564042676088791246),(165,16980091061),(166,569518312424578215683681878046),(167,995415378846400626),(168,68727060914209),(169,10537361555),(170,12685058205),(171,99516339675270),(172,139104932913305),(173,14698127515),(174,71637525817834145519943887),(175,7464236255425580095622086169853986),(176,76473708761182573487120594),(177,14698111123),(178,120408671215750),(179,3948067152569081389070),(180,15772000427),(182,487326225001291229959941519470338859515919),(183,3579439764158967585178246059538173872339894287),(184,626465971935775482002084544626),(185,33798608172834084827045338062267101984775932755974),(186,950359037580492934),(187,16712106137),(188,224306345467980),(189,136354877718583),(190,9187519004480456212649),(191,8356662277986290514788811025219616),(192,103370795438887662946811991),(193,37783396497502135961477152),(196,411071235719622812320800716229025445634054),(197,32947139528453094243581962),(198,15771984011),(201,130870426294833414276374550),(202,1288047087694594062),(203,7464513553994379998258176773685282),(204,309521581081911140501279596550),(205,9335174029561348972744),(206,128107534688406),(207,3367575879624170479068430188093318584328110090),(208,37783101313562658608529440),(209,4316916457403008253991),(211,74962256311728710586974240),(212,1053929184693141537),(213,12214255649),(214,157232243326993),(215,20267163662),(218,579424250811919991410277793906),(220,41210956509472330447908813402550829087),(223,1139531116342476954),(224,25390246441284282597064710),(225,856725236946700783730016108570),(230,37783138229571552943554592),(231,94018043199622),(232,98415552807026),(233,124804368777350),(234,111234457600773039487164461),(235,1819482839713120290),(236,92918531571846),(237,5131991912145547659635698408038515),(238,99515601338502),(239,1139547610425827442),(240,1360145918250639405),(241,136904835915988),(243,1121523315506864242),(244,7637663695530825400353),(245,194621209362531),(251,10847144912192706764806),(252,626472622171607642006760382578),(253,1540279456911474758),(254,1040430481513177223),(255,7932662951678455308314),(256,136905372786777),(257,106394143082204136831901728),(258,623994323983120690773282439210),(260,47834259308566),(261,74961444560393532481126432),(262,157783609909262),(265,1121528813870399670),(266,2535598340524442603882912573423648),(268,118211728785558),(269,37481165033591828967514144),(270,32704466874513887747130802949670599226344553627682),(271,4192877687674215226488315869319515269430444086),(275,1342130966025822218),(276,9335137998011993661554),(277,103366039781530),(278,517972787932479526),(279,16980091037),(280,183),(281,128654404575370),(285,318542514434572906367846973927593678725134),(286,5801383212056397883288890477117471),(287,69823546725036846611693599),(288,4575283464424284102690),(290,18693845409809),(291,42041886283447103328841237457373757471),(292,118211728760974),(293,2810220605137840506753078704188082482120491039),(294,3911173644626761605134),(295,7505115550092952816780514607906870),(296,886441239347352598115571785766),(297,34231312599528915859304573726594875424),(300,1085496714423672977),(314,138549069316129),(315,1245217),(317,10551929453568162258958),(320,138555109113911),(321,409868250168680467),(324,6774951275103083049049932136308767),(326,2765612300285763634128732635540927705801547790),(327,767557282543071781576851505167),(328,4612194984015327363104),(329,1058466322848481437),(330,159),(331,1342132619454013450),(332,6490997545790706143305672766193696),(333,1466523),(334,12013690994),(335,1400987),(336,76171477279255118197964914),(337,76473192202799566863065202),(341,75262347403824082090082335),(342,1548467),(344,9335110974217756729478),(345,309521281802300121991591772192),(346,61149599552751706422435309837927972898),(347,120410080436338),(348,9298212975317508284491),(350,76473708761182573487054863),(351,119852807495711),(353,58830449360938),(354,139104932823221),(356,20535730199),(360,1139534965237260402),(361,85214298890254),(362,5030634339535196587903134128857120),(364,1842038771739361314),(368,9335174026812032729202),(369,851280391373021238),(374,39555701774915597918469098489818456341225341706254),(376,120960977617043),(377,136904365744242),(378,5132046386646207308121320438808690),(379,68312389301861840631775286),(380,9187577556224219463794),(381,139104932954293),(382,120960977617053),(383,1053925882802675799),(384,129207314825355),(386,75264155662188648540119154),(388,136905372786903),(392,1017933926738837618),(393,139103388999794),(394,120960977100914),(395,113254932422687),(396,139103456174248),(397,129207784521867),(398,1139545410597699773),(399,9187564045425673199823),(400,86871821565985),(401,9187564044875917082739),(402,990878789373354017),(403,139103993348269),(404,132506923581613),(405,1139544861378838696),(406,596756922297662218694423920672),(410,463918595676823577),(411,124259243548786),(412,139104597278877),(413,8671010155020405497970),(415,1040451924943102102),(419,127008023109785),(420,109407246106646),(421,16711885015),(423,136904768397426),(424,1950085029078229006),(426,103375480398456633684475911),(427,12322888955435275247623),(428,9335137998005147533343),(429,193140409412957761349448032266),(430,12027736546106405347334),(431,995412629731557490),(435,41376643466475583386916034032106160152),(436,508950190884126751),(440,8855364996965219950615),(442,120410953302163),(443,7261726632733512483762764874866791),(445,1040451924875485334),(446,1139542659805020272),(450,139104597278901),(451,17594266632199),(452,23112760260770772640990453936902388735205100011552),(453,1035948321221427302),(454,614084153838743819188993310751),(456,5111781303063953162301316228628512),(457,747747822181267054352048373794),(458,7453376405371531542543),(460,26297162157928485549760538),(462,1950082280768929823),(465,12175256455500821782538),(466,136903493099634),(468,8892389116447519326322),(472,75264524637575024002457615),(475,623991301078208245861194129434),(477,6288116491816483679071803713773590),(478,9335137998015349579983),(479,68725382709277),(480,108816532174566936611143735),(482,1117005969499611151),(483,13208954233699454214182),(486,124258908258418),(487,1135043459901522009),(490,91284894117778185890521102),(495,1058472916629209118),(500,59488064595144257863649880303208751127),(504,120410684850290),(508,121510733349021),(511,2332742040212665789989130447609878),(516,32040334496783530580992023),(518,37783396492998536334106656),(519,118211795902578),(524,120410953375858),(526,118211661160562),(527,120410684416114),(529,8338910223695174844530),(534,563016479982411808),(535,921139219441970303187357696050),(541,16711884953),(547,6715263390865714053151),(548,108206498447123605403295782),(555,1540279456911474710),(557,1540278906820018198),(558,704545),(562,9186996512698122256406),(565,1040445325590601753),(572,136351656951838),(574,1837518681048088601),(576,1139547609016713330),(581,9335174017465445900403),(586,9335174015259643879456),(592,9335110967620418527346),(593,9298240006267967594703),(595,3357699275819103510550),(596,1558296054712647754),(598,1558296054712582170),(609,72544072504965201241653360),(612,43432857034778),(616,391843406298734606),(620,224306613780509),(626,98968060395688),(632,1058470171944542378),(633,127007821783239),(636,212942008510136900825406062598),(637,37783396492987540009615392),(638,4243233078744013463607),(640,43432857034774),(646,17594266599438),(649,194620672491619),(650,194621209395299),(651,15705333875),(652,129208120270962),(653,15705358563),(654,15436898419),(656,1121516168547033234),(659,986406526230118514),(661,1058456975187476648),(669,1040455772025569414),(673,626470506182407361891413753970),(682,963870386419859479),(692,76473745623133974548381810),(694,1062978720179241074),(732,136905372786841),(736,132505983983792),(739,8523382169133892927602),(740,9187514494833447780466),(745,63779392602162),(747,134705409843314),(748,134704335839346),(749,1771058585456223633422),(750,134154512908402),(753,19109802627393729415829663466943430688),(754,139104933027954),(759,8043744285425212391538),(763,139102986346675),(765,136905641074802),(766,986406529451376754),(768,1017933926604423282),(772,136905640968373),(775,121510599188622),(779,127007821783182),(781,139104932995307),(799,139104932995287),(800,517964540790104090),(801,136905372631216),(805,76473745587108476802629746),(807,1751918947952836614),(808,4243161013453393764378),(810,1787947744971800582),(812,1823976541990764550),(813,1841990940500246534),(815,3449143),(816,3481969),(817,3514655),(818,3547439),(819,413),(820,1139534964968824946),(822,3947837442596651810822),(827,20106419331138283333920285662514503703),(828,222656742391880),(832,1040453024588947570),(833,17594266632214),(835,277331515939561726010775109666),(840,3186983),(842,3186987),(845,3350827),(846,10604380193),(848,56628540162062),(850,56826342736982829723679274455858757638),(858,1292563332980850710),(859,3547447),(862,37478951145041869544898588),(867,224306009833544),(868,414379548256632864),(869,3547457),(875,14942272545964605792262),(876,3800263490556664102922),(877,3318087),(878,1472695771055865862),(879,711649014735487006),(881,129208120189042),(884,3481935),(885,3514703),(886,1058473471284658290),(888,1035908187906162790),(891,9335020892325443477618),(892,100066162319390),(894,3514711),(898,264946977058585738679398121486),(899,534855082268526168386226962446),(900,3514715),(901,3948013102772724670478),(903,124259109585010),(907,3514721),(913,224306345467983),(914,3449191),(915,3481959),(916,463918595677175822),(923,3416427),(924,136355549659318),(927,626446022704158281875865084041),(928,222659493994568),(930,1116972981198831736),(934,1040449725517127830),(936,927841589400092687),(938,3449203),(939,8043748803866770071667),(945,3449209),(946,136904701567183),(947,10551929453568162258970),(951,8671010164368804855922),(954,68727262249052),(955,420),(956,424),(958,9187523502029010092056),(959,1121520566459342962),(967,1121528814138876018),(969,1139547611097522290),(972,1080950781652107279),(973,9187537021627811831922),(981,139104932782194),(983,986407080079966322),(985,8523382164185217736858),(990,76473708761182573486997692),(998,138553096110173),(1005,7018337715373481954044637315301468),(1010,224853617942562),(1014,68722698223645),(1022,819735405792378934),(1025,76473745587107379573063794),(1028,68722698215453),(1029,6125438744705404007011741067264006),(1033,1040455773166624950),(1036,1135043460169924701),(1039,136903694655602),(1048,846816880043695580120248672326),(1054,8782565635006296249892509514383366),(1057,1058472920454709362),(1068,1117024661197520928),(1069,43433930784799),(1071,136353267761265),(1072,1823976542863245327),(1076,74962293205176722878677106),(1077,122414291183437625738649622),(1079,2332729671694228797331117286088726),(1083,8671014676762847412338),(1087,7969898747490334834823),(1090,14351814606019314769930),(1093,139104396075177),(1094,225331686432804012192944087063),(1101,1035926881885814886),(1102,416),(1105,27202085446041802861789190),(1109,1139547610090455154),(1116,986407080079450226),(1119,1099002568590942322),(1120,1139547609352052850),(1122,1139547610761625714),(1123,136353267253361),(1124,1080990366620844071),(1128,428),(1130,2941215),(1131,15054128499941211496480),(1132,1139534962686836850),(1133,1950077332496834577),(1137,13893189647),(1139,4612104892779245928482),(1141,1139547609352282265),(1142,139104932790386),(1148,127008023109834),(1151,13892804747),(1152,139104932921458),(1153,120960977592459),(1154,3547423),(1160,1549697656571709014030),(1161,13892698183),(1164,1040445325591035990),(1168,8043712770668483002454),(1171,139104396075240),(1176,131951999180830),(1182,136355549462640),(1183,3481903),(1186,932325396946477086),(1188,3449175),(1190,1139531116678127770),(1191,56628540211214),(1193,1117010367546597430),(1195,3416445),(1196,8634112154473641828406),(1201,1139547609687883890),(1202,3416411),(1203,127008023109774),(1206,2914918868503589281814),(1208,8486484121853924925523),(1211,8633787858466026315806),(1215,3221569574),(1217,50033617788953),(1221,7583793184),(1224,9335174026812368273522),(1225,16174678121),(1227,118211392684167),(1229,138554640253160),(1232,29922832695026112912244742),(1235,9298275992726473170974),(1236,16175169585),(1240,16644243511),(1241,9298240006262598221958),(1243,8523413693780588937350),(1246,1612345298024710199),(1247,129207784136843),(1248,8671010166567827783815),(1249,129207314800782),(1251,113261912719438),(1252,16107815056),(1253,1139543212648317098),(1256,1504245711217672223),(1259,1040455773166624934),(1267,3481963),(1269,127007486189710),(1275,563013732679901276),(1277,1139547609218121885),(1281,1099007517198532722),(1285,1117025214578606280),(1288,120402764980251),(1291,968389382498762887),(1292,233649442471950),(1294,986407080079573106),(1295,128657491878086),(1297,129207314800838),(1298,819734300642762767),(1304,68725584314442),(1308,1558314196654440474),(1310,13356005721448725102666),(1312,136905372786864),(1314,7018293141067373108565363972071506),(1316,68725584363552),(1318,1139547610090717298),(1322,68725382578205),(1325,75264524642054433703165984),(1328,1135020366264647741),(1329,13893189767),(1332,1842040971165237282),(1333,13208413754460270772294),(1334,8080367507011749019670),(1335,136904701575337),(1337,1058473471284396146),(1344,9187464955233519591538),(1345,132506923385005),(1352,136905372827879),(1353,13892698187),(1354,1139531116543623282),(1355,1630427866926506058),(1362,8634112174271495790792),(1364,1135044011470176468),(1366,12617969311018801094687),(1367,1135039063265132746),(1368,1139531664151781490),(1370,9335137998015014060238),(1377,1139543212648267957),(1379,118211594018951),(1381,931039717331005828323848421448),(1387,1139527816330846322),(1389,9150287688078612226075),(1391,8892389103251701981326),(1393,1085494518957662409),(1398,14905532195049333653538),(1401,12618090910408166268950),(1403,136903694917746),(1407,968391028141899890),(1412,127008761258150),(1413,7637861873705840361526),(1414,96723363809133163582980128),(1421,1117012560395837527),(1424,12618090908207934595091),(1426,563016480049299488),(1431,1139547611097555175),(1432,1288072926284996630),(1438,1121523315976560841),(1441,108203325485551235583762470),(1443,136905372786904),(1444,136905372664009),(1449,138554572242993),(1453,139104932995288),(1454,532359555005559852862892752910),(1455,136905372663977),(1457,129758144053347),(1462,70730204155700334916419614),(1466,1598806457971965986),(1467,131955220398129),(1482,13651153627726985224245),(1485,129207784562827),(1487,127007486197961),(1488,1058472920723677391),(1491,121510666248348),(1493,13893156879),(1499,119857371365409),(1503,128653464518689),(1504,6174736416),(1507,131953610391664),(1508,113812742193227),(1509,139104396075184),(1510,819754099772031030),(1511,886441239347352598115571785826),(1518,136905574113449),(1530,116009685147786),(1533,32038452879353364712013834),(1537,16644489368),(1538,1771076599854733115406),(1540,136355548889143),(1541,131955221250102),(1542,8043600130098720235574),(1543,208915598639157),(1544,213308745850914),(1546,222104838873122),(1549,113260301787166),(1556,7637771781922016583734),(1557,747746613329252432615513079842),(1563,131955221053470),(1564,202317723697256),(1568,118211392708743),(1570,810742502202261534),(1582,8855491084563197567006),(1583,136351656951841),(1587,1585333595462623264),(1588,65289927304997658451706002),(1592,136355146809450),(1593,8892141388778314014750),(1594,2213825479221526577166),(1599,9335174030106943537182),(1600,86871619592222),(1605,7464223873909382567507512227364898),(1606,1135026963468754974),(1613,129207314800775),(1616,124806650757288),(1619,9150404784419448447030),(1626,113812943544455),(1629,8486430102296889712670),(1633,927840490828922958),(1634,1035941176207327271),(1641,8486186851288941322263),(1644,1630414672786972714),(1645,1117019163639873575),(1651,175929444237344),(1653,2914801757321091604502),(1658,65289927304997659861041304),(1661,11143175551486863441958),(1667,127007485730951),(1668,62565896143685233074757654),(1674,1085497266461548686),(1676,132506654941360),(1677,432),(1678,4026925088),(1680,12765664862997775466522),(1682,132504641413265),(1687,1612416773058781222),(1690,767614100285683726121861111835),(1691,503638508511097502809358106138729496510498),(1693,139104395952301),(1697,1121528812594897041),(1698,9335137963375833579550),(1703,10604478497),(1706,139104597016669),(1714,59485386977857125768472547715988111394),(1716,136351656935452),(1720,34457706651298199509360650),(1722,113813010628679),(1724,1288047087694594065),(1726,136905372278929),(1729,1121530462466654360),(1730,138552290541681),(1731,65889777709046191922167814),(1737,15089711400461669777437),(1738,12765664863547799822362),(1739,1139531115671290037),(1740,136351656837136),(1746,1842040975191941154),(1747,1135033560404377661),(1748,127008023109647),(1749,12027736552154121953286),(1756,9297978718315480530976),(1761,132506654679185),(1762,8043600154838469697559),(1764,113260301500449),(1765,9298240005716868702286),(1768,136353267761230),(1769,1116991675178483767),(1770,1116992775227015336),(1774,1080962878159519856),(1775,927821796849270897),(1776,1040450275608043655),(1780,136905372786737),(1781,13208386729564038815799),(1783,1135044011470176487),(1784,10604445729),(1785,8855473096552094556231),(1786,1135020366264770638),(1787,1135024764043100249),(1789,199018785882147),(1796,1080981568514555993),(1798,129206508986507),(1810,166033839439910),(1814,126454441230369),(1815,711649014735487009),(1816,1585335794418778144),(1820,203417369329699),(1825,1135026966689980494),(1827,1080977170870697999),(1844,3948067150369521065998),(1849,414379548256632861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89400bc38106b5 0xf0c1ff8deb045a 0x44c16d8c711c4a 0x52c0528739127a) (w 0x7cc3bc8727127e 0xda41ad83fe80e3 0xe0411281c70a9a 0x8b43bc87271bd6)) (q (w 0x36c604812983e6 0x1dc5fd40db98e2 0x389408282390252 0x24fc4c5811305b6) (w 0x872082c1f30ef2 0x36c30a81051036 0x24fc15381f300e2 0x22b2038c7790e4e))) (q (q (w 0xb7c18182b5014a 0x205445482731316 0x1c6333874700e2 0xa2c16780b70ba9) (w 0x38944a780150cda 0x7cc6f5854d04e6 0x1fbc3f987f112ee 0x1c9c49f82a700e2)) (q (w 0x1ddc3aa865f0ef2 0xd345e482c280e3 0x1c9c5a18a6b04c2 0x8b205bc06f0ef2) (w 0x28f41ce83971aea 0x20fc0528841040a 0xc0c0378751016e 0x256441c898b0042)))) (q (q (q (w 0x1fec41b87e11076 0x346c4f3800700e2 0x25fa003c0010ef2 0x28643bc407183e6) (w 0x188c5a4860881b7 0xb743da41298876 0x5ec00380010252 0x8ac18183328377)) (q (w 0x1c411082ab050a 0x2eaa107c6670d86 0x26f210ec5c51a5e 0xaac1a6828b1342) (w 0x1f400082a71756 0x934136826f00ee 0x83c3bc87270ae2 0xa2c1dd42558376))) (q (q (w 0x30546088861110a 0xa9c1078255100a 0x20c3bb865f0002 0x15c40dd824d00ee) (w 0xb6c1858392841f 0x1c40e38d1d04ab 0xa043bc893f03e6 0x3cc04442578ae2)) (q (w 0xd345d583c48113 0x9b404489a10a6e 0x1dc107825704de 0x4153824d00fa) (w 0x1de439381f30ae2 0x83e0dd87770cbe 0x416e81290f41 0x83c23c820f000e))))) (q (q (q (q (w 0x8841358070841f 0x6ec10789cb1796 0x33ea107c0070a3a 0x1b5c36c82578d32) (w 0x132c1cb84ad0506 0xc2c4e1883307ae 0x1bc03e80770ea2 0x15c415383511a3a)) (q (w 0x1c2468d87e10ff6 0x21043bc893f11a2 0x190c1a2829284e3 0x524394803284f3) (w 0x20cc3e28279105e 0x1b6436b813f0096 0xf5441b87fb03ea 0x15c428681950166))) (q (q (w 0x1de449f88d10cc6 0x1d4412f821c827f 0x30441368695027e 0xa9c138826b182a) (w 0x1f843fd80070002 0x83c41b87790e4e 0x10344e18832827f 0xa9c146806f0ea2)) (q (w 0x20fc3f085710b66 0x409f8841194e 0x4fe1078837000e 0x1ef40378d150ea1) (w 0x88417d826b04ca 0x52c4e585a51796 0x83c3bc893f027e 0x4fe00380010a3a)))) (q (q (q (w 0x7d6162860f16b5 0x144411382390665 0x196c34b87330782 0x16cc044807d0caa) (w 0x1140e3861503e6 0x87616e877c841f 0x151c0968cbb0066 0x83c3f88deb045a)) (q (w 0x199c3618071129e 0x1ddc32f87790e4e 0x4fc16a81bb03e6 0x264c299412d800e) (w 0x1dc137826d1342 0xa9c044823b00fa 0x197c3bc87270b66 0x8ee13581f30eee))) (q (q (w 0x25dc137826d1ac9 0x1854096823b0fba 0x16cc00082a705aa 0x4fc3bc8727000e) (w 0x31fa096c1bb03e6 0x11e2107c1e5041e 0x253c107823b818a 0x1c9c33386c300e2)) (q (w 0x7cc3bb865f0ef2 0x17045ad420f8c56 0x83c11d826b058a 0x6ec0f9812d0c56) (w 0x4b609f80070002 0x89411180610db1 0x24fc06d82670a1a 0x6ee3bb87550ef2)))))) (q (q (q (q (q (w 0x20e43bc872702d9 0x67c13686d882db 0x1fec2d982a70c2a 0x93c65380bc833f) (w 0x184068819f107e 0x5b428681950376 0x234433182a71082 0x1ddc3aa8779127e)) (q (w 0x25643f088370ff6 0xe7411640bd9072 0xf641cb834d0afe 0x6ec037875107ae) (w 0x1de44f38d1b054e 0x20e44ac87e1106e 0x1b6400d853682db 0x65403080d10cb2))) (q (q (w 0x1c9c46886630a1a 0x6e3bb87550ef2 0x97c12e80a10a6d 0x5b41368c150036) (w 0x256441c80bd0c56 0x4b43fd88370fc2 0x1c09f87790e4e 0x1d42003c001054e)) (q (w 0xafa00dc06f1386 0xc5c1cb89c31a42 0x63c04187090b1a 0x253c468822100de) (w 0x117428e8e2d00e2 0x11e40948df0817b 0x400381ab017a 0x5541bb81a8817b)))) (q (q (q (w 0x20c14283170456 0x253c167822100de 0x3f471681f300e2 0x197c3bc872708ba) (w 0x244c3f340d18eee 0x253c27e822d00de 0x3443f787f103e6 0x1c0d580bd08ba)) (q (w 0xcc400340bd8002 0xc9411940bd817a 0x17dc1c2822b0582 0x2f40a580ad1586) (w 0x2b6003800103ca 0xee056803b000d 0xaec13b817718bd 0xec000814b0456))) (q (q (w 0x9cc064403b800e 0x6ac01d822100e2 0xee0038e2d015a 0x1a05ece2d000d) (w 0x2a4c3f340d18362 0x25dc3fc84fd147a 0x279c06480d10fe2 0x1bc22e80ad0ef2)) (q (w 0x6ac01d80bd129e 0x2f60038331000e 0x2f40a580a518bd 0x400380ad0076) (w 0xe62003c2d30003 0x5bc020403b92e2 0x2c43e88da710c2 0xcc62086f102ae))))) (q (q (q (q (w 0xf64447834d0076 0x1bc03987951386 0x16cc2b882a7000e 0x22bc40a851d137e) (w 0x409d84c910e2 0xb4c1d8817a800f 0x147419480071136 0x5d423340078002)) (q (w 0x1e7201dc34b132e 0x10603987850332 0x66460888090fb1 0xd344de81cb110a) (w 0x10462083d902ae 0xe1c4df803b0502 0x15c4126807700de 0x3cc07387790e4e))) (q (q (w 0xee153813b0d06 0x20140cc812910f1 0x132401d887b0f5a 0x3b41c38571049a) (w 0xee09d868301e6 0x72c0cc8a39112d 0xf5c1a68397137a 0xfa414089c307b2)) (q (w 0x15c4126806f070e 0x1de439388d10e12 0x21e2020c68301e6 0x20146618199018e) (w 0xec020887b0f5a 0x3f407680f30066 0x1c1268683070e 0x15c4000813b0992)))) (q (q (q (w 0x12b2003c51d0652 0x13c41cb87eb191a 0x1474000813b0b1a 0x9ac0378ade8077) (w 0xec11080710d42 0x52423c403b8fde 0xe5c1d787290066 0x26fc35082210b1a)) (q (w 0xec3f3851d0002 0x1c3f788d10e12 0x2f606f845a8083 0x3dc32d872311ad) (w 0x1fbc65d80bd0fba 0x5241d740c78fce 0x14744df829f0b1a 0x204063803308f2))) (q (q (w 0xec3f3804100f6 0x1c2438b87270cbe 0x23443bc87770dfa 0x1e00080070ff2) (w 0x270c1eb80271065 0x198c384819500de 0x210426488d1105e 0x409d80070fc2)) (q (w 0xb6c183818a800f 0x22a44c581a10496 0x1062b88815115e 0x26cc065834b08cd) (w 0x2064df84a30eae 0x2184185827304ad 0xa040898859127a 0x1de449f85710102))))))) (q (q (q (q (q (q (w 0x65434180f301ce 0x234433187670066 0x202a040c1f30276 0x32e13980c785b6) (w 0x391c40282d719ce 0x1dc02081f30102 0x1a0c1c3819501e6 0x409d851d0992)) (q (w 0x199c36188d10cc6 0x1060038779127e 0xb5c673827304a9 0x1fbc3fc87f303e6) (w 0x1b0c2b880410fba 0x1c3bc893f0cce 0x20cc0138aae8083 0x20ec01087510946))) (q (q (w 0x1043fd87e11082 0x147400388d10e12 0x272a003c0010276 0x202a013c51d053e) (w 0x10616d82d70596 0x20544548ce704e6 0x13c44cb81ce8103 0x14744df848b02c6)) (q (w 0x9cc16d800881a3 0x34449e885905ae 0x1b0c1c3808103e6 0x3cc3bc893f0cce) (w 0x1bc34180fd0066 0x9c4688663032a 0x26000813b000e 0x38946738239044d)))) (q (q (q (w 0x391c40288610d32 0x65403b8009198a 0x198c361893f01e6 0x234433387790d06) (w 0x409d84c9004e 0x3512004c0070ae2 0x1fcc194808185be 0x1de449f82d7006e)) (q (w 0x1fbc0f987dd0ae2 0x26003851d0012 0x3bc32c86bb05dd 0x344103803301ea) (w 0xd401f883f179a 0x1dc139898b055e 0x1d1c0ca832700de 0x1a0c1c3882f0cc6))) (q (q (w 0x147426488d10cce 0x1fec31585710276 0x20ec41b80d70fc2 0x240008007004e) (w 0x8b42a5835a800f 0x5c29940099bd6 0x1c9c40d8109137a 0x8b2013c1f30ef2)) (q (w 0x21cc4028deb002e 0x31041c583b6802f 0x35e426488710f2a 0xd609d88d10cc6) (w 0xcc01a80470371 0x4ec46886630ece 0x41201fc001000e 0xd401f802705ae))))) (q (q (q (q (w 0x6543b380770066 0x409d84c90d06 0xd600388d10cc6 0x2e543ee86f90151) (w 0x8b41c087770eaa 0x1de43938deb03e6 0xcc10e8478807f 0xfc03783d91976)) (q (w 0x151c3fc89770b66 0xd343bc87271bd6 0x1fbc0f987f1045a 0xe5c1e58394807f) (w 0x1fcc1398a3d129e 0x7cc116834d007e 0x1fbc3f889770ff2 0x1c3bc89e7006a))) (q (q (w 0x13340a987d0806b 0xe5c49086f1095a 0xf5c1ec88ff0716 0x4ec43887951882) (w 0x11e050822c807f 0x18ac06281f5048d 0x7cc00b40a183e6 0x260f98008802f)) (q (w 0x24062c2d7006d 0x5c05080270226 0x1bc03b803f03e6 0x35e426481950066) (w 0x199409d87670d06 0x23443848d1b120a 0x5ca004c7770e4a 0x1d5400a82df0422)))) (q (q (q (w 0x88c3bb87251bd6 0x560f982d7008e 0x99c13982df0151 0x346c33282d7002a) (w 0x1ddc3928deb0702 0x1fc44bb81f3045a 0x18ac00487ef0fba 0x260038001006a)) (q (w 0xb2415780b7085d 0x563bb87551316 0xecc6cb836302c9 0x23fc1ec83d70296) (w 0x5441d8b5b00d2 0x20e441b80d712b2 0x1aac03784c9105e 0x1a0c03088610eb6))) (q (q (w 0x4ec0ca87770eaa 0x1c68d89050002 0x18ac00487e10ff6 0x28f41308448802b) (w 0x1ddc392883b040a 0x20dc4ac889d0e6e 0x2f3c420806f1072 0x654417806f002a)) (q (w 0x25643f088370992 0x1ddc48287250012 0x4003813b1a36 0x2ddc020898a800f) (w 0x3cc019896710ea 0x1f403786830ece 0x199408989050106 0x32c4c540099a36)))))) (q (q (q (q (q (w 0xaa400acd1b0cca 0x1adc03e8089059e 0x5e68d86650226 0xf6c1d1834d094d) (w 0xb0c2bd83970772 0x2682013c89d0e6e 0x1954372802705ae 0x20c03e807700de)) (q (w 0x9e0f782610322 0x174c218837f0345 0x2e405d8b2108ae 0x34242ca8593004e) (w 0x234437e801704c2 0x64468d86650226 0xd64378892802f 0x5c49e8b3d0336))) (q (q (w 0x145c29489670066 0x1994089808300de 0x1c00481911a36 0x1cc40ea81d6802f) (w 0xc02f87c8807f 0x21ac058813d10da 0xc0c052803f10c2 0xb7c4c582db05ae)) (q (w 0x1d1c04188751ba2 0x199408989050cce 0xe0c8813b1a36 0x2244020c6d7007d) (w 0xb6c59e819b05ae 0x22c463882df1316 0x44c0048003002e 0x1f428b80070a52)))) (q (q (q (w 0x346c33286670e8e 0x19b460a82628007 0x342200bc2d705b6 0x347401980270486) (w 0x7b412f826113ae 0x199403e8861002e 0x9e0c885171a36 0x6f44eb81db112d)) (q (w 0xb7c4d88d99045e 0x4f40448d6903da 0x1cc09d80270286 0x145c1098d1b0d6e) (w 0x24143b38918804f 0x71469a40479a36 0x11c01381c70392 0x346c35b866500de))) (q (q (w 0xc10983c518e2 0x3052001c517000e 0x99c112865905ae 0x143407c80f304d2) (w 0xb2c68d8665035e 0x8445840278a1a 0x346c33281af004e 0x17e1658266804f)) (q (w 0x12c4d082a71ba5 0x170c2c7857b0afa 0x7b412d853d0aba 0x9bc136826b00ce) (w 0x9a416b866c80c3 0x84c02f826f00c2 0x227439b8517004e 0x65433280f901e6))))) (q (q (q (q (w 0x31c42868d1b120a 0xc01385170426 0x9e4988003800e 0x1fac030c2c708c9) (w 0x2cf40cd826700be 0x204c3f4847904e6 0x1c3f980270fce 0xc68d86650a2e)) (q (w 0x1a61098478804f 0x22600380030a2e 0x22461b4027804e 0x3dc00a40a18006) (w 0xd3422d80130596 0xb5c3f5840107b2 0x1fa423c8b3d0336 0x2243f980a11026))) (q (q (w 0x234437e802700de 0x145c00380030fba 0xa2460689d08007 0x12fa009c469069a) (w 0x20cc336824119b2 0x319c08682e7098a 0x4c01980fb07ba 0x143407380d70c56)) (q (w 0x346c1a8826f0ff6 0x52c3058d548027 0x16ac5e6810b18ce 0x34c6e185c30066) (w 0x4ec0598013105e 0x1e2413581951a32 0x1cdc33186eb0e2e 0x346c286824506a2)))) (q (q (q (w 0x84c41f889d11a2 0x1f8406b8517000e 0x4e00188390ff6 0x20ec00ac7fb0041) (w 0xc3f08013004f 0xfdc17887fc8027 0x20c40fd84c51206 0xf644a9834d18ce)) (q (w 0x145c109883f1a0e 0x1c443f08a2500de 0xcc46886fd0cce 0x1c009875101a6) (w 0x1362044c00301ae 0xfbc08680c11b26 0x18ac41f82eb18ce 0x2864c582af0ff6))) (q (q (w 0x20ec0508b3d00f1 0xcc33387110112 0x4c037875101a6 0x145c00180d70fc2) (w 0x19c0404003800e 0xdc1638d368027 0xb5c33287550472 0x262c3bb80db05b6)) (q (w 0x14a413982df1a36 0xc3ee85710c56 0x20600987f3000e 0xac2044c013186d) (w 0xb2c03040a99382 0x19944b380370fd2 0x1fac68d847905ae 0x20403780890152)))))))) (q (q (q (q (q (q (q (w 0x15c43ee80130fe6 0x3742009c0070006 0xd646e840618a02 0x169454880030026) (w 0x224a040c0070006 0xf741f0867706f6 0xcc13988bb0f72 0x3b407e805f035e)) (q (w 0x14346e8866501ce 0x20400980071a36 0x2de26880328113 0x22600983c50111) (w 0xdf46ee81690455 0x23ac5378467019a 0x9cc09d87b9091e 0x39c076805f032a))) (q (q (w 0x346c2868665120a 0x1c04080130006 0x20600980b70112 0x20c16e81590f59) (w 0x4c00380890102 0x2c846d58aac8103 0xfc36d8861080a 0x1bf433287470226)) (q (w 0x346c33382db05ae 0x22603e898b11a2 0x3f41e1852910dd 0x2a404488931036) (w 0xcc30d80b700de 0xc29486150eca 0x2041e18013000e 0x346c332805e8173)))) (q (q (q (w 0x36a449e82730a1a 0x4c0038003077a 0x2dc060c0b90102 0xb7c04440cb8026) (w 0x14a4065893d0113 0x2041e18013000e 0x32e06080330172 0xb7c44b829915b5)) (q (w 0x26c68d86830d96 0x30401980fd0196 0xc00980810172 0x2cbc41d4013800e) (w 0x1f840018751002a 0x1e200ac0070026 0x20ec010806f13d6 0x1f8406b801516b6))) (q (q (w 0x5600380130ff6 0x20bc3a88359004d 0x1e600980030fc2 0x4c3fd80210fc1) (w 0x131417186468103 0xcc3fd89530bc6 0x169404d88330173 0x15c429480811076)) (q (w 0x34c1e180150006 0x4c06b800700f2 0x234438b80a08103 0x20ec2d280b88137) (w 0x1bc05488330136 0xf0c06980330102 0x35c3f0801500f2 0x14a400185710026))))) (q (q (q (q (w 0xdec3dc4003800e 0x39c076805f04e6 0x4e68d850d0cca 0x1c7c60a85131729) (w 0x9cc44980158dae 0x44c02f819516a6 0x1994482875501f2 0x4c68d87770a1a)) (q (w 0x15c429484d10066 0x216c1398c088027 0x4c00340799ba2 0x2d8c2e840138006) (w 0x36c13382c70442 0x9cc4c5858f0c5a 0x1d5468d86650342 0x1fe43f980818eee))) (q (q (w 0xc29480130fba 0x37a402f4013800e 0x26e68d850d0cca 0x126133804904d1) (w 0x286073837b1361 0xa0416f8015112d 0x65402f81af0142 0x3e433186650eaa)) (q (w 0x14344688d1b0eee 0x26c05b85710a52 0x560098003000e 0x26e16e85b90f41) (w 0x11e400a80070026 0x2ec2e94013802a 0x75c01b8861058e 0x167416d82d70c5a)))) (q (q (q (w 0x240d0898b0cca 0x20142948e471a36 0xc2400340a18106 0x2d1c23681188153) (w 0x284054803301fa 0x4c001808310f6 0x4c1e280070ae2 0x30dc04d80068027)) (q (w 0x4e00984790026 0x221404dc2d71821 0x11a41a689d1073e 0x9cc45887b9091e) (w 0x3b407381af00be 0x198c13d80330dd6 0x346c332850d11a2 0x8443a40a18026))) (q (q (w 0x346c33281af0142 0x21ec6e581a08143 0x2840418e47100a 0x4c00180070a52) (w 0x19b4134407980f2 0x2a616b82cb0143 0x9bc07c80f3116a 0x346c332850d00be)) (q (w 0x2d745e0405f85be 0x2e644b88190736 0xf1428b821300bd 0x145c00380790426) (w 0x31740d0405f8026 0x1f7400385290fe6 0xc3fc801300f3 0x145c003806900be)))))) (q (q (q (q (q (w 0x122009c05f0026 0x143c1fb85d5059a 0x44c01988130e9a 0x3cc07e80f9032a) (w 0x198c332875501ce 0x234468d87770a1a 0x204c05b40498ae2 0x4a024c0490a2e)) (q (w 0x17e037800712ce 0xd4044c3c30111 0x44c4e1805f0066 0x346c00486650322) (w 0x12403783c30a52 0x130a01ac0070026 0xd2204cc0550132 0x341c449853b0802))) (q (q (w 0x64404487990132 0x145c40980090066 0x4c2948049006a 0x3e436b4035800e) (w 0x38e436e404983ae 0xdfc22780cf06ba 0x1d5408a838d1636 0x1fb2044c0330eee)) (q (w 0x22646c3864f0136 0x2c8422d8401101a 0x270c02f834d0066 0x11c37e81911756) (w 0x1c001801311a2 0x5403e807700de 0x17e070879c802b 0x1540368c9b0e89)))) (q (q (q (w 0x3f41e7811680db 0x27445a40998066 0x5c12f87ec8137 0x17c05886591146) (w 0x37ec04e8055093e 0x1cdc1eb83970136 0x346c44e80470cca 0x1cc03e807700de)) (q (w 0x204c01980fd0a1a 0x84c40980990a2e 0xf0c04440178a2e 0x1f403b803301fa) (w 0x84c294850d002e 0xcc07e8003006a 0x4c00a85171026 0x288c3f54015800e))) (q (q (w 0xdac069846d1492 0x14a44718080802f 0x1c00187f90fba 0x1fcc00983a7002a) (w 0xb1c0784035802a 0x339c183862d006e 0x346c33286cb0342 0x5c3f480350fd6)) (q (w 0x1f7400985290fe6 0x5400380030ff2 0xcf456540178ae2 0x84416c86870e66) (w 0x18c430e82af061e 0x136c4ab876309f6 0x80c3e087130e2a 0x269c3fb829308ea))))) (q (q (q (q (w 0x2e8418f8b9f0fd2 0x1f740098529074e 0x5400380030ff2 0xd600b85b30ae2) (w 0x4c003876508f1 0x8043fb4037802a 0x14a4646842d0bc6 0x1fe43ee80130786)) (q (w 0x5c2b880070006 0xd43f580370fd2 0x1fe403c8013802a 0x145c0348003002a) (w 0x4e00380150026 0x40a00ac0d7067d 0x20fc653895305ce 0x39c3b08015168e))) (q (q (w 0x14a4280866710b6 0x20bc42087fb01ae 0x16e441f40158b66 0x15c4074840d0f4e) (w 0x20cc41788410b66 0x1f9200ac027002a 0x43c00bc85b05ce 0x1c5c3f0883f0ff6)) (q (w 0x20bc28b821311a2 0x1d4400a80271082 0xc00987e1000e 0x1f8400d8020802b) (w 0x2bc254401b8ff6 0xe0c1f5864108de 0x20cc2658a490802 0x1c241e187e10036)))) (q (q (q (w 0x54069803311a2 0x4c42080d7000e 0x319a00dc5710006 0xfbc0af855111ce) (w 0x1c5c139898b1872 0x1644333874711a2 0x20ec3fd8529004f 0x210406b80d30066)) (q (w 0xc41d801b1072 0x6e0098007002a 0xa4c3e2830d0721 0x21041d3831f173e) (w 0x20fa01ac0d701a6 0xd4419842d168e 0x35c06980331082 0x254c10f8c66806b))) (q (q (w 0x1d84653883f0066 0xd419186670e22 0x54069801b0b66 0xc00980d71082) (w 0x13e2001c0070a52 0x2cc0a2865b08fa 0x262c3a3815e800f 0x52c05240138cce)) (q (w 0x1a440fb80a0802b 0x9a200dc26f1822 0x1f40cc4035844e 0x1b6434a8034806f) (w 0x6bc00c826d1822 0x1a6c0bc40358cca 0x166c31782971782 0xc2c4418c8b1856))))))) (q (q (q (q (q (q (w 0x262c13982af02be 0x1d1c68d86650c2a 0x8c400140478cce 0x1eca034c1b10007) (w 0x3c018407982b6 0xfe408582fd082a 0x353c34e8055034a 0x8c400040319be2)) (q (w 0x34016807e8103 0x8aa016c15b0006 0x14ec0a985170b0a 0x14c68383d11c5e) (w 0x8bc23289fb050a 0x37c46a7869d034a 0x11742008209069a 0x1a461b40538006))) (q (q (w 0x1fac328814c80ff 0x1174006813b02b6 0x145c59e80308113 0xb60018d4f005a) (w 0x35439f843b0261 0x383468383210dbe 0x1a740d2805301ce 0x1fac0018df11a9e)) (q (w 0x602018c069005a 0x1fe451883970a16 0x100446886fd0062 0x1174034802d0fd6) (w 0xe8425440318006 0x3fc283812b028e 0xd3422d883101ee 0x145c3f88d070a76)))) (q (q (q (w 0x1a743ee81ab0062 0x234438486fd0366 0x1a401687eb0802 0xb6118800308ba) (w 0xb4118806908f1 0x3dc579402d80fe 0x446ca80850a0e 0x56c19080450fd6)) (q (w 0x44a780710276 0x6dc6a787dd0356 0x234438486fd04e6 0x1fbc001845d0fe6) (w 0x1fc1e18069005a 0x8c437c40018462 0x46f885b90fee 0x202008c0690006))) (q (q (w 0x1a40088d4f0112 0x25141bb402d8006 0x2b401d81530fe2 0x353c11880630356) (w 0x1ddc39288d10e12 0xb403480110fde 0x6001869d0002 0x43fb802f08f1)) (q (w 0x1a40018011005a 0x136c18682908003 0x461a980bc8007 0x2016c3a706e9) (w 0x14644db4001852a 0xcdc08f402f8002 0x30a018c5191086 0x2ad40a78ac31a76))))) (q (q (q (q (w 0xc201dc00103f2 0x65c2b640318052 0x88411c82af0cc2 0x301463a867f038a) (w 0x40418b3119d6 0x271c5e382730a52 0x4018855507be 0x146430a812f1be2)) (q (w 0xc660180010062 0x14e0be81e310ed 0x18e000806107bd 0x1a63d082dd0fc1) (w 0x190a038c24d0f69 0x64c68d407f84d6 0x21620c82188103 0x1e9a038c2dd00e1))) (q (q (w 0x2146e2807101d2 0x42b8850101ce 0x271c2e480690106 0xc46f880011806) (w 0xb7400887b480e3 0x22639289490cbe 0x2243d38335106d 0x271c0348b310cfa)) (q (w 0x37c403880330aaa 0x8a018c2310062 0xcac325407190be 0x2262f285691b06) (w 0x26e2aa8501138d 0xd9457185d708c5 0x28619c85430216 0x216c332826f0151)))) (q (q (q (w 0x3b407c87b71a36 0x296041850101e6 0x1e9c01580e91065 0xc44e38001014a) (w 0x1a46f8809b1be2 0xc62018c2950462 0x1484476409b9116 0x29600084a1083a)) (q (w 0x294240834b19e9 0x8c460180010462 0xe3c48040a58062 0x2b60008437092e) (w 0x1204156815d1189 0x264417088ed015a 0x29401880010462 0x2c240fe853a814b))) (q (q (w 0x1c3c193810b06c2 0x4118851911b2 0x13941b7833a815b 0xc4c5cd832703a2) (w 0x2b60008519015a 0x29611880a51805 0x249c0b0800f0339 0x2b431f85a51416)) (q (w 0x1d941188c02815f 0x2b1c0e840b18062 0x15420c831102e2 0x2c428d83370546) (w 0x2c605280310002 0x2c400080150111 0x561188c03014a 0x54059c0010f25)))))) (q (q (q (q (q (w 0x46c14d8a94802b 0x20ca05bc0010216 0x300a05dc7a71306 0x22200ac231002a) (w 0x146c058800105e6 0x8c460180a5002a 0x2261a88d1a802b 0x128a052c7650061)) (q (w 0x1e8c00940b18a32 0x3824139846b1bee 0x27c019852905fe 0x405882310066) (w 0x2942aa80690c2a 0x2f601880150462 0x1edc3dc85910341 0x30616e87a30f7e))) (q (q (w 0x166c03e80770381 0x1434067838308de 0x1ee43d88a490342 0x2ec16e87a30f7e) (w 0x1554019852907be 0x8c400a80a5017a 0x11c42040bd8002 0x143406080771076)) (q (w 0x346c332811300d2 0x8c40528555017a 0x37ba023c529002a 0x5402380010f1e) (w 0x29620c8a16808f 0xe9c15b8c9b1365 0xc400a80550002 0xcdc1a58c68817b)))) (q (q (q (w 0x30e00082310832 0x30600080810181 0x1d742a5874101d5 0xc2c5348c3903ae) (w 0xba44c5874705ca 0x20e442085910cce 0x1fec3d3883b106e 0x30c2aa80690182)) (q (w 0x411880bd0a36 0x2f60238615002a 0x326c0ee81d90a55 0x1541d38a83056e) (w 0x405e81350002 0x2f602380150062 0x416e80810f69 0xc2c36c880a8183))) (q (q (w 0x199403e807705ca 0x1434174898b019e 0x20dc41988411a36 0x9cc06087fb0f4e) (w 0x103c67a805a8187 0x8c4037834b0492 0x10240ff405b8002 0x1e8c3df87b50197)) (q (w 0x30c03440cd81da 0x31a068c555178e 0x31e1578cd301e6 0x31c3d381271b71) (w 0x3714332807d0226 0x30c68d898b0112 0x8c03482730462 0x54000823101a2))))) (q (q (q (q (w 0x3712061c0bd008e 0x8c42b880c1019a 0x1e546a1889a818f 0x14340c981ad0762) (w 0x34668d89050002 0x1bc054c2db0151 0x3e406687b504a2 0x37140768cd301e6)) (q (w 0x1ddc332872501a2 0x146c179877f1a36 0x31e0008231018e 0xbcc3bf8d431799) (w 0x13c03f40cd8002 0x383400c87fd03a2 0x35f4066851b00b6 0x346c12287891882))) (q (q (w 0x411880c70ff6 0x8c46be80cc8033 0x2f400a8018809f 0x1a401880470186) (w 0x30464040158462 0x1f8200cc2310aaa 0x5401980190176 0x561188047017a)) (q (w 0x74429d870f09e5 0x139200cc0010462 0x1bb406c8139042e 0x64002836f0846) (w 0x660528868800b 0x37c411880151805 0x64c4384015852a 0xc60008d1b0a02)))) (q (q (q (w 0x26ca023c5d90c45 0x1541d3802d014a 0xadc036402d8002 0x20202dc001074e) (w 0x123c2e340698002 0x428c8133002a 0x1e3c058805280db 0x8c44c8813300da)) (q (w 0x742036c0010a32 0x106418880290602 0x1c3a03fc0010a32 0x18a040c6010536) (w 0x41ef80ad06e2 0xefa052c07f0066 0x21044a9883b04e6 0x2c403180fd0f8a))) (q (q (w 0xcc00083df014a 0xea4085407f80fe 0x2ee00085190102 0x2fd409b81bd1391) (w 0x2abc1d6810b1612 0x29403f80b10542 0x1b8c04080bb01ba 0x4118851900da)) (q (w 0x4476406d802a 0x377a03fc0150876 0x22c011802d0602 0x400a8a810832) (w 0x9ec46a89bc805b 0x1fcc7238df31152 0x29607e8c368103 0x29460d806d0061))))))))) (q (q (q (q (q (q (q (w 0x29603f802d0066 0x145411b82d716e9 0x9ec106891119d6 0x21d4464808101fa) (w 0x43f98e471036 0xb40198571014a 0xb6605806d00fe 0x15415b8a6303a5)) (q (w 0x1fc01684a3074e 0x4051402d8002 0x8c40168081802a 0x350c5af8bcc805b) (w 0x2c649f80c4814b 0x21205dc02d034d 0x21a445c81110912 0x420c80970602))) (q (q (w 0x3f40184085802a 0x2ec04280978066 0xb423c806d005a 0xd641298840817b) (w 0x254c417883706a6 0x21401980bd0fc2 0xb4036849f0002 0x15400c406d8176)) (q (w 0x6600083a7056e 0x6401980fd00b5 0xb405d806d08f2 0xb646d87888033) (w 0x15415b80191615 0x8c4000806d074e 0x16e14787668033 0x42a036c0971815)))) (q (q (q (w 0x17ec02980010f36 0x14e000851905f2 0x17ec0298b3d0215 0x14e000851905f2) (w 0x21c4018840906cd 0x409283e5100a 0x302c0008023002a 0x15c461b806d186e)) (q (w 0x172036c0530032 0x400a848f15ee 0xfc673406d80da 0x223c454807d0dae) (w 0x1d1c16d82d7102a 0x1a428686830d86 0x1854042c0fd0cce 0x7c467d40978066))) (q (q (w 0x1a6c534830b127e 0xfac0bc8d1d0ef2 0x210441b8a4904e6 0x25c3fd88331076) (w 0x2c204bc0330ae2 0x1fbc3f9877903e6 0x1b404b87dd0fc2 0x642b8805300fe)) (q (w 0x44c33c803e80a7 0xfac49f847308de 0x45c16d82d70e8e 0x14a44c586670ef2) (w 0x2bb4049406d81fa 0xb5c239846f10c2 0x45c28680cf05b6 0x24e26580fd0cce))))) (q (q (q (q (w 0x1a8c32f866300b5 0x16e07e80010d3e 0xa4334802f0215 0x18a017c0010a32) (w 0x2b400083df01fa 0x2b4605802f0066 0x1dbc038402f80a6 0x14c42f40638002)) (q (w 0x1c416f806c80e3 0x41ef80630066 0x244419407180a6 0xbc03180710123) (w 0x14c49e801900a6 0x336c6758878805f 0x172031c27305be 0x14dc1a68121007a))) (q (q (w 0x22b466d81930e56 0x143c16f8001002a 0x400a80630202 0x47416f88c6807b) (w 0x54000803d01ce 0x31201ec02f00a6 0x208c66d85db00b6 0xb7c07e8273115a)) (q (w 0xbc2b8803d0066 0x14441f403d80a6 0x15c401e87fb106e 0x11e43158053005e) (w 0x32c034403d80a6 0x22b441188971186 0xb7c042405185be 0x1b1a02dc0510066)))) (q (q (q (w 0x11ec4c583eb1b4a 0x210441f8a4908fe 0x11e402d87fb1066 0x14c017893d007a) (w 0xbe11880190ae2 0x4170809b1189 0x2b4071403d8b4a 0x336c1c440538002)) (q (w 0x143c000883f115a 0x16e029803d156a 0x2f0426484a50e51 0x20dc417875112a6) (w 0xcc02d82df1066 0xee01e80530076 0x3f44d482bd0bb5 0x16e2d2883f19b6))) (q (q (w 0xb9c6ea82350d79 0x131444586c905d6 0x1f14114822f0c8e 0xf42d2862b0002) (w 0x2e9c32340638ff6 0x133473983030f7a 0x14c2d2806302d6 0xf405789531066)) (q (w 0xcc02d82df1352 0x14c2d2803b015e 0x11e4017803d0032 0x5201dc02f007a) (w 0xf6000802f0146 0x274443d8e430c61 0x1acc35786e912ae 0x157453981ed059e)))))) (q (q (q (q (q (w 0x179c00582850b1e 0x941e6856d072e 0x11840c6831b1406 0x39c29d8869069a) (w 0xca44218029066e 0x21e2005c0010a32 0x1404436887b085a 0x64005803301fa)) (q (w 0x2e01e803b005e 0x21040c186191491 0x15c40058833107e 0xec01785b30032) (w 0x2e6c002400b807a 0x1464194800b1026 0x1601780190002 0x43a005c57100a1))) (q (q (w 0x210446880170e2e 0x5e3fd883f105e 0x5140a180370069 0x60c0ff8d1b0be2) (w 0x20cc41b883f1082 0x642b8800b0ff6 0x1401d802f0b66 0x10b4457400b807a)) (q (w 0x3f403488ad111e 0x2c0198091004b 0xf401d8019000a 0x16118803d08f2) (w 0x1fc23c800b8362 0xadc04681e88033 0x1a7400083a71386 0x207c6224029800a)))) (q (q (q (w 0x30dc12c8b5f005f 0x353c00a80290876 0x2c002869d0002 0xcbc0c586368053) (w 0x253c02282db05ae 0xd60f982731c4a 0x9646be843b005d 0x255c49f80350fe6)) (q (w 0xa4646889d0ef2 0x1a746a78571002a 0x1400c82750356 0x2c1ef87ef0fba) (w 0x8c400584790002 0x2e00081e6800b 0x56c00083050245 0xa603780aa8033))) (q (q (w 0x2934476849307e1 0xca017c001002a 0xd607380fd0a4e 0x29846fa829110f5) (w 0x23c01183e510e6 0xee03f80150002 0x3474586806d14c1 0x1b0c03e883d04be)) (q (w 0x14043338d1b0a1a 0x401d803301fa 0x27a01dc07f0c2a 0xcc01ec0fd0402) (w 0x22f2005c03b0016 0x1b6c68e8a69007e 0x20f41ae825f0dc2 0x24fc03e82090226))))) (q (q (q (q (w 0xb5c0218d710e8e 0x1434239846f05b6 0x1a0c33387791a36 0x1854000850114da) (w 0x56c0b58529093e 0x40ad803500fe 0xf400580190066 0x2e00580190066)) (q (w 0x540cd8493008d 0x44558a4d0002 0x13b40da40198a36 0x5454084190116) (w 0x339a01dc0010266 0x1a436188a91b4e 0xec01980fd0cce 0xee00580190a36))) (q (q (w 0x25b46e5877510f5 0x179c262839700ba 0x22fc09185fd069a 0x4cc00a848f0f5e) (w 0x22a201ec0010a36 0x205445388af004e 0xd401e803300d2 0x400c803b02b6)) (q (w 0xbc55440198016 0x146c0998019004f 0x2e00280010016 0x6600a80010051) (w 0xe5c17b873b152d 0x6403c8d0706a2 0xfcc605878900aa 0x21042c880030f8a)))) (q (q (q (w 0x20e441d807f04e6 0xc3452d40198002 0x9fc650402989b6 0x84c52081bd00d6) (w 0x540008559069e 0xa43e28447005f 0x64014c0b31082 0x124c43f40198ff6)) (q (w 0x66c00782f70077 0xf9405f882f00aa 0xc42088ab149a 0x4cc41c80150f8a) (w 0x20ec00080050a36 0x8bc27189628007 0x5fc2a688e6807b 0x199c3a383ef1872))) (q (q (w 0xf442085910566 0x1fec30a883b0006 0x441b80051072 0x6428d8133004e) (w 0xe00280010016 0x57a005c1590029 0x262c3a38873100a 0x3614139866707ca)) (q (w 0x185400a808f0046 0x21ea00cc5290002 0x3f428088bd00da 0x224c03a8a3c804f) (w 0x1b9c43581eb1122 0xc2c53481d70e42 0x20f412f8d1d004e 0x198c03e80770226))))))) (q (q (q (q (q (q (w 0xb6c16b8737127e 0x234468d85010a1a 0xcc07e889d0ef2 0x14a430a80010032) (w 0x6600180050016 0x1eac0338bdd0bdd 0x42ac834f0bca 0x1400c85591336)) (q (w 0x230405340198006 0x5400088ab053a 0x7cc0c48068804f 0x24fc03e8113056a) (w 0x22416d82d70e8e 0x9cc4c586670ef2 0x9c0008023007f 0x22a2021c6150a36))) (q (q (w 0xcc07e803f00d2 0x146c30a80270086 0xfe00280030032 0x224443680830151) (w 0x119c1fb87db148a 0xc407380f301f2 0x1dfc02e8779127e 0x146c0138015091e)) (q (w 0x146c01387cd0002 0x21ec15c89d08087 0x361c02686a0808b 0x20c26489d1111e) (w 0x2212023ce430996 0x27440d78c110096 0x24fc04184c910b6 0x9a2025c7790dd2)))) (q (q (q (w 0x14dc51881910aee 0x21b44398367198a 0x11c607804b10e2 0x119c1a683f7008a) (w 0x39c07980f908d2 0x123c00081250062 0x24fc3bb8725002a 0x9c02e87790dd2)) (q (w 0x146c000877f002a 0x25944ab804302d6 0xc00c8005113a 0x3f41d280d08087) (w 0xbcc01f80430066 0x1400a80190a36 0x4c42040198002 0x185441d82730016))) (q (q (w 0x14a400288390ff6 0x5fa005c7fb0052 0x164410a854b0cce 0x9c13988410996) (w 0x20cc30a80011076 0x59c4174013906e 0xd1455240298ea2 0x13c0198029014a)) (q (w 0x914524878908da 0xbcc41b88330ff6 0x20e428d80130002 0x2c28d80271082) (w 0xe00280030032 0x5461b808f0929 0x2e00187f30002 0x2c009c1cd0ff1))))) (q (q (q (q (w 0x1f8400087dd0fe6 0x20400280030fe2 0x39401d819a8017 0xf414e800f0dbe) (w 0x22ac526805500ae 0xbcc00a8c37004e 0x4c00080050a36 0x1fc400087dd0fe6)) (q (w 0x1f8400580a3000a 0xe00a80010006 0x4011823f10bd 0x24f40368dd08017) (w 0xcc07e809d0a02 0x104004400b8016 0xb6c44b82d700fa 0x216429482df0042))) (q (q (w 0x24fc08986670e8e 0xc005893d0ef2 0x341c18a87fc8013 0x9145e08d99098a) (w 0xac4a98c0b00aa 0x2400187fb0002 0x41c20e874c8017 0x23e44b380591852)) (q (w 0x1a92007c0150002 0x1bc03e80771226 0x254c3bb80211292 0xfac3c4800f0066) (w 0x20cc60583f307de 0x243fd883b0016 0xbd40df40098006 0x106414d82ad129a)))) (q (q (q (w 0x150c2e3400b8002 0x2c54a85dd063a 0x2da005c0010832 0x14340378dd113d6) (w 0x2c01980fd0a02 0x1c1a005c0090006 0x20c1cd888d0a0a 0x225c0a088790a86)) (q (w 0x2bfc16f8823116a 0x184000801501ce 0x2400580050006 0x661a380148027) (w 0x7c11e40138026 0x198c16f8d99112e 0x1cc033800111a2 0xcc07e850d00c2))) (q (q (w 0x24001800b0026 0x2f340a580948017 0x13146cc8d3b1b86 0x4015832d048a) (w 0x2c00187fb0012 0x8bc37b80a08027 0x1d44417870b0f8a 0x400a86810032)) (q (w 0x6641980051072 0xb8c6cc8dc30129 0x641968245098a 0x2c3fd80131066) (w 0x2e00480030002 0x56c23684c90039 0x39c01a8a1d0276 0x2c001800100c2)))))) (q (q (q (q (q (w 0xc52009c015068e 0x185c14e841f06be 0xb7c02a800100be 0x1434037807300c2) (w 0xc009803301fa 0xdc00d83508027 0x24fc07d80f505ce 0xcc3bc8d1b013a)) (q (w 0x20e441f88410056 0x1400080130ff6 0x4e00585290006 0x22d443c80830171) (w 0xc03080e705be 0x66002800b0026 0x11b45e082df1031 0x4c001801901a6))) (q (q (w 0x71404940198016 0x346c08b883d1636 0x143403e80fd0002 0x3f4030809901fa) (w 0x4c00180190066 0x4846f040198016 0x61403280d50ffa 0x1e2409d81bd030e)) (q (w 0x1d4441783e70e0a 0x1c6a00dc4cb002a 0x11b4718800f005a 0x4340801b01a6) (w 0x1f1419688330ff6 0x132c5928303061a 0x20e441f88411066 0x2400580130032)))) (q (q (q (w 0x2600180050002 0x862005c6b51661 0xe4005400f81ce 0x418882851ba2) (w 0x106400780050a36 0x1428d80010cd2 0x742005c0090006 0xc440058055010e)) (q (w 0x146c00a80010832 0x22b2005c0050012 0xcc07e809d00d2 0x2e00180090016) (w 0x2f043948a110991 0x2441b8751105e 0x401589530066 0x1ff2007c0030016))) (q (q (w 0xc54168810b196a 0x9145e08789098a 0xac4a9800f00aa 0x146c000800b0ff6) (w 0x2e0018009000a 0x3e07e806902f5 0xb9c01b82ed05f9 0x1bf407a84c50f8a)) (q (w 0x27468d8bc114aa 0x210441b895311a2 0xcc00787fb107e 0x146c000800b016a) (w 0x2e0018009000a 0xe6c446850516b9 0x22d444b88790106 0xc416f80e71046))))) (q (q (q (q (w 0x5ea007c0010546 0x3c01980fd0326 0x2400280011a36 0x1a007c00b0006) (w 0x654286839b06ae 0x1ba43fd8751105e 0x1134334805d0ef2 0x20e428d80150002)) (q (w 0x2f32003c8371066 0x2ac456b810b1a4a 0x8bc41d84c51a76 0xcc105821b18ce) (w 0x1e243888663000e 0x20dc122866711a2 0x18ac00787fb107e 0xc00480050002))) (q (q (w 0xb6c02440078016 0x1a40f081ff181e 0x22d446188971032 0x1de449f88ad1046) (w 0x255c16f80250066 0x140058007113a 0x472004c0030012 0x50c01b850d01ce)) (q (w 0x5c524895303fe 0x1fec41f88411066 0x400580070012 0xc23c8003002a) (w 0x146c40140038462 0xf41178ad703be 0x260d88002800f 0x46a7800d000d)))) (q (q (q (w 0x1772003c0050006 0x1b7c0e885e7083e 0x142402a8d0713ee 0x353c01780c9186e) (w 0x1c13a80010d3a 0xc0028bbf0012 0x54455487f28017 0x4005851b0266)) (q (w 0x240038275177e 0x322005c0050006 0x1a746a7802f02a2 0x1c0028bbf04ea) (w 0x5445df400d8006 0x51a007c0050006 0x100c228835500f6 0x70c1cd80111cd2))) (q (q (w 0x5ac5df8dc916da 0x22744b287dd1a9e 0x1ddc39289490cbe 0x1422e87790dd2) (w 0x1c6468003176e 0x441e38a1e8023 0x7cc00787f318e6 0x3428d8e2d05e6)) (w 0x9d43bb87250016 0x1a740008009000e 0x600181ab000a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16711598238),(4,1294367),(280,183),(330,159),(572,136351656951838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (w 0x8c4000800908f1 0x52a 0x0 0x0)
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h23 h28 h29 h32 h40 h48 h50 h55 h59 h61 h95 h97 h102 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3986 u29 29),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z964 u87 87),Z2076,Z2998⟩,⟨⟨(R u23 Z319 23),Z4118,(R u23 Z319 23),(R u23 Z319 23)⟩,(R (R Z1229 u87 87) u96 96),(R u48 Z2241 48),Z3465⟩,⟨Z536,(R Z1498 u125 125),(R u63 Z2402 63),Z3726⟩,⟨Z718,(R u34 Z1802 34),Z2732,Z3896⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4012,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1023,(R Z2111 u97 97),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨Z384,Z4148,Z384,Z384⟩,Z1283,Z2281,Z3540⟩,⟨Z560,(R Z1547 u96 96),(R u98 (R u82 Z2577 82) 98),Z3774⟩,⟨(R u95 Z767 95),Z1872,(R Z2778 u50 50),Z3919⟩⟩,⟨⟨⟨Z194,Z4049,Z194,Z194⟩,(R u18 Z1089 18),(R u98 Z2157 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4166,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1334 82),(R Z2327 u125 125),Z3613⟩,⟨Z622,(R u34 Z1723 34),(R Z2644 u123 123),Z3816⟩,⟨(R (R Z827 u96 96) u112 112),(R u34 Z1922 34),(R (R Z2907 u119 119) u128 128),Z3940⟩⟩,⟨⟨⟨Z244,Z4091,Z244,Z244⟩,(R u23 Z1141 23),Z2211,Z3335⟩,⟨Z498,(R u28 Z1403 28),Z2362,Z3651⟩,⟨Z660,Z1778,Z2682,Z3858⟩,⟨(R u82 Z907 82),(R u48 (R u40 Z2016 40) 48),(R (R Z2961 u123 123) u125 125),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3995,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u28 (R u18 Z972 18) 28),Z2088,Z3007⟩,⟨⟨Z330,Z4122,Z330,Z330⟩,Z1245,Z2253,Z3491⟩,⟨Z543,(R u32 Z1514 32),(R u48 (R u40 Z2450 40) 48),Z3739⟩,⟨Z722,(R u98 Z1827 98),(R (R Z2748 u119 119) u125 125),Z3901⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4016,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1057,Z2117,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R Z402 u104 104),Z4154,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u28 (R u18 Z1290 18) 28),(R Z2297 u61 61),Z3559⟩,⟨Z593,(R u127 (R u95 Z1598 95) 127),Z2594,Z3791⟩,⟨(R u48 Z781 48),Z1893,Z2788,(R Z3924 u29 29)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4055 u29 29),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1107 82),(R u98 Z2163 98),(R Z3228 u125 125)⟩,⟨(R u65 Z449 65),(R u28 Z1344 28),(R u48 Z2331 48),Z3618⟩,⟨(R Z643 u29 29),(R u98 Z1742 98),Z2652,Z3827⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 Z1965 40),Z2912,Z3949⟩⟩,⟨⟨⟨Z281,Z4101,Z281,Z281⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3372⟩,⟨Z513,(R u32 (R u28 Z1411 28) 32),(R (R Z2377 u102 102) u112 112),Z3684⟩,⟨Z669,Z1782,Z2693,Z3868⟩,⟨(R u82 Z914 82),(R u40 Z2021 40),Z2966,Z3970⟩⟩⟩,⟨⟨⟨⟨Z88,Z4002,Z88,Z88⟩,(R u28 (R u18 Z985 18) 28),Z2094,Z3016⟩,⟨⟨Z341,Z4128,Z341,Z341⟩,Z1265,Z2265,Z3498⟩,⟨Z547,(R Z1525 u29 29),Z2499,Z3758⟩,⟨Z735,(R u98 Z1840 98),Z2755,Z3908⟩⟩,⟨⟨⟨Z172,Z4039,Z172,Z172⟩,(R Z1070 u87 87),(R u34 Z2131 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z406,Z4158,Z406,Z406⟩,(R u28 (R u18 Z1302 18) 28),Z2307,Z3575⟩,⟨Z613,(R u32 (R u28 Z1623 28) 32),(R (R Z2615 u55 55) u59 59),Z3799⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R Z1901 u97 97) u102 102),(R Z2805 u102 102),Z3930⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4061 u29 29),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1115 82),Z2174,Z3318⟩,⟨Z478,(R u95 Z1379 95),Z2339,Z3633⟩,⟨Z648,Z1754,Z2665,Z3832⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z2934 u59 59) u61 61),Z3955⟩⟩,⟨⟨⟨(R u23 Z306 23),Z4108,(R u23 Z306 23),(R u23 Z306 23)⟩,(R u32 (R u23 Z1190 23) 32),Z2226,Z3445⟩,⟨Z522,(R u95 Z1474 95),(R u63 (R u48 Z2388 48) 63),Z3692⟩,⟨Z697,Z1792,Z2700,Z3880⟩,⟨(R u23 Z924 23),(R u48 (R u40 Z2029 40) 48),Z2978,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4008,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1008 82),Z2102,(R u28 Z3087 28)⟩,⟨⟨(R Z352 u87 87),Z4132,(R Z352 u87 87),(R Z352 u87 87)⟩,Z1274,(R Z2272 u112 112),Z3524⟩,⟨Z556,Z1535,Z2525,Z3763⟩,⟨(R Z750 u31 31),Z1854,Z2762,Z3914⟩⟩,⟨⟨⟨Z185,Z4045,Z185,Z185⟩,(R u18 Z1081 18),(R u98 Z2148 98),Z3220⟩,⟨⟨(R u1 Z423 1),Z4162,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1322 82),(R (R Z2323 u111 111) u125 125),Z3582⟩,⟨(R Z617 u92 92),(R u34 (R u1 Z1668 1) 34),Z2623,Z3806⟩,⟨Z805,(R u34 Z1911 34),(R u40 Z2875 40),Z3936⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4079,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1126,(R Z2195 u59 59),Z3325⟩,⟨Z489,(R u28 Z1398 28),(R u48 Z2344 48),Z3641⟩,⟨Z653,Z1766,Z2678,Z3847⟩,⟨(R u82 Z901 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z2948,Z3959⟩⟩,⟨⟨⟨Z315,Z4112,Z315,Z315⟩,(R u32 Z1197 32),Z2233,Z3460⟩,⟨Z529,(R u95 Z1484 95),(R u63 Z2396 63),Z3716⟩,⟨Z706,(R Z1796 u97 97),(R (R Z2721 u55 55) u61 61),Z3884⟩,⟨Z951,Z2065,Z2992,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3991,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z965 u87 87),Z2077,Z3001⟩,⟨⟨(R u23 Z320 23),Z4119,(R u23 Z320 23),(R u23 Z320 23)⟩,(R (R Z1230 u87 87) u96 96),(R u48 Z2242 48),Z3467⟩,⟨Z539,Z1500,(R u48 (R u40 Z2440 40) 48),Z3733⟩,⟨Z719,(R u40 (R u34 Z1810 34) 40),Z2736,Z3897⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4013,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u23 Z1027 23),(R Z2112 u97 97),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨Z385,Z4150,Z385,Z385⟩,Z1285,Z2283,Z3542⟩,⟨Z564,(R Z1548 u96 96),(R u98 (R u82 Z2583 82) 98),Z3784⟩,⟨(R Z772 u111 111),Z1874,(R Z2779 u50 50),Z3920⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4051 u29 29),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1094 18),(R u98 Z2158 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4167,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1337 u92 92),(R (R Z2328 u111 111) u125 125),Z3614⟩,⟨Z631,(R (R u34 (R Z1729 u2 2) 34) u50 50),(R (R Z2645 u119 119) u123 123),Z3817⟩,⟨Z830,Z1958,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3942⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4093,(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R Z2217 u111 111) u123 123),Z3337⟩,⟨(R Z509 u66 66),(R u28 Z1404 28),Z2365,Z3661⟩,⟨Z663,Z1779,Z2690,Z3860⟩,⟨(R u82 Z909 82),(R u40 Z2017 40),(R Z2963 u125 125),(R Z3965 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3996,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z974 18),Z2089,Z3010⟩,⟨⟨Z331,Z4123,Z331,Z331⟩,Z1251,Z2257,Z3493⟩,⟨Z544,(R u32 Z1515 32),(R u48 (R u40 Z2453 40) 48),Z3741⟩,⟨Z723,(R u98 Z1828 98),(R (R Z2750 u119 119) u125 125),(R Z3902 u29 29)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4034 u29 29),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1058,(R u34 Z2119 34),Z3177⟩,⟨⟨(R Z403 u104 104),Z4155,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u18 Z1293 18),(R Z2299 u61 61),Z3560⟩,⟨Z606,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2598,Z3792⟩,⟨(R u48 Z784 48),Z1894,Z2794,Z3926⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4058 u29 29),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1108 82),Z2166,(R Z3229 u128 128)⟩,⟨(R u65 Z450 65),(R u28 Z1349 28),(R u48 Z2332 48),Z3619⟩,⟨Z645,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102),Z2653,Z3829⟩,⟨(R u18 (R u1 Z840 1) 18),Z1971,Z2920,Z3950⟩⟩,⟨⟨⟨Z287,Z4103,Z287,Z287⟩,Z1182,(R (R Z2222 u111 111) u123 123),Z3384⟩,⟨Z517,(R u32 (R u28 Z1412 28) 32),(R (R Z2379 u102 102) u112 112),Z3686⟩,⟨Z671,Z1789,Z2696,Z3873⟩,⟨(R u82 (R Z916 u66 66) 82),(R u48 (R u40 Z2025 40) 48),Z2971,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4004,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z997 82),Z2096,Z3017⟩,⟨⟨Z344,Z4129,Z344,Z344⟩,Z1267,Z2269,Z3505⟩,⟨Z548,Z1532,(R Z2511 u50 50),Z3759⟩,⟨(R Z747 u31 31),(R u98 Z1841 98),Z2756,Z3911⟩⟩,⟨⟨⟨Z175,Z4040,Z175,Z175⟩,(R Z1072 u87 87),(R u34 Z2132 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4159,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u28 (R u18 Z1303 18) 28),Z2309,Z3577⟩,⟨(R Z614 u92 92),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3800⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R Z1903 u97 97) u102 102),Z2859,Z3933⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4062 u29 29),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1119 82),Z2185,Z3319⟩,⟨(R Z483 u2 2),(R u95 Z1384 95),(R u48 Z2341 48),Z3635⟩,⟨Z650,Z1763,(R Z2670 u50 50),Z3835⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2006 u104 104) u111 111),(R (R Z2935 u59 59) u61 61),Z3956⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4109,(R u23 Z308 23),(R u23 Z308 23)⟩,(R u32 (R u23 Z1191 23) 32),(R u48 Z2228 48),Z3449⟩,⟨Z524,(R u95 Z1475 95),(R u63 (R u48 Z2390 48) 63),Z3697⟩,⟨Z701,(R Z1793 u97 97),Z2706,Z3881⟩,⟨(R u23 Z935 23),(R u48 (R u40 Z2031 40) 48),(R Z2989 u50 50),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4009,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1009 82),Z2103,(R u28 Z3091 28)⟩,⟨⟨Z353,Z4142,Z353,Z353⟩,Z1277,(R Z2274 u112 112),Z3525⟩,⟨Z557,Z1536,(R Z2537 u97 97),Z3764⟩,⟨(R u95 Z753 95),Z1866,Z2767,Z3915⟩⟩,⟨⟨⟨Z186,Z4046,Z186,Z186⟩,(R u18 Z1083 18),(R u98 Z2151 98),Z3221⟩,⟨⟨(R u1 Z424 1),Z4163,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1323 82),(R Z2324 u111 111),Z3586⟩,⟨Z618,(R u34 (R u1 Z1669 1) 34),(R (R Z2641 u119 119) u123 123),Z3809⟩,⟨Z808,(R u40 (R u34 Z1916 34) 40),(R (R Z2881 u55 55) u64 64),Z3937⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4081,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u23 Z1130 23),(R Z2196 u59 59),Z3327⟩,⟨Z491,(R u32 (R u28 Z1399 28) 32),(R u48 Z2345 48),Z3642⟩,⟨Z654,Z1768,Z2679,Z3848⟩,⟨(R u82 Z902 82),(R (R Z2010 u111 111) u119 119),Z2958,Z3960⟩⟩,⟨⟨⟨(R u23 Z316 23),Z4113,(R u23 Z316 23),(R u23 Z316 23)⟩,(R u32 Z1200 32),(R u48 Z2235 48),Z3462⟩,⟨Z530,(R u95 Z1485 95),(R u63 Z2398 63),Z3719⟩,⟨Z711,Z1799,(R (R Z2722 u55 55) u61 61),Z3885⟩,⟨Z952,Z2067,Z2994,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3993,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z966 u87 87),Z2080,Z3003⟩,⟨⟨Z322,Z4120,Z322,Z322⟩,Z1235,Z2247,Z3488⟩,⟨Z541,(R u32 Z1512 32),(R u48 (R u40 Z2446 40) 48),Z3735⟩,⟨Z720,(R u40 (R u34 Z1811 34) 40),Z2745,Z3898⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4014,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u23 Z1039 23),(R Z2114 u97 97),(R (R Z3121 u92 92) u123 123)⟩,⟨⟨Z400,Z4152,Z400,Z400⟩,Z1286,Z2285,Z3543⟩,⟨Z565,(R u127 (R u95 Z1592 95) 127),(R u98 (R u82 Z2586 82) 98),Z3787⟩,⟨Z777,Z1875,Z2781,Z3921⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4053 u29 29),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1095 18),(R u98 Z2160 98),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z446 65),Z1341,Z2329,Z3615⟩,⟨Z633,(R u98 Z1736 98),(R (R Z2646 u119 119) u123 123),Z3823⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 Z1959 40),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3944⟩⟩,⟨⟨⟨Z275,Z4097,Z275,Z275⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),(R Z2218 u111 111),Z3339⟩,⟨(R Z510 u66 66),(R u32 (R u28 Z1406 28) 32),Z2374,Z3665⟩,⟨Z664,Z1780,Z2691,Z3861⟩,⟨(R u82 Z910 82),(R u48 (R u40 Z2019 40) 48),(R (R Z2964 u123 123) u125 125),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3997,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u28 (R u18 Z981 18) 28),Z2091,Z3013⟩,⟨⟨Z333,Z4126,Z333,Z333⟩,(R Z1256 u29 29),Z2258,Z3495⟩,⟨Z545,(R u32 Z1516 32),(R (R u48 Z2458 48) u64 64),Z3745⟩,⟨Z724,(R u98 Z1829 98),(R (R Z2752 u119 119) u125 125),Z3906⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4036,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1059,(R u34 Z2122 34),Z3195⟩,⟨⟨(R Z404 u104 104),Z4156,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u18 Z1297 18),(R Z2300 u61 61),Z3561⟩,⟨Z609,(R u32 (R u28 Z1617 28) 32),Z2604,Z3793⟩,⟨(R u32 Z785 32),Z1898,(R Z2802 u102 102),Z3928⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4059 u29 29),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1109 82),Z2170,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u65 Z452 65),Z1355,(R u48 Z2333 48),Z3620⟩,⟨Z646,Z1746,Z2654,Z3830⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1984 u55 55),Z2932,Z3951⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z4104,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,(R u32 (R u23 Z1184 23) 32),Z2223,Z3417⟩,⟨Z518,(R u32 (R u28 Z1413 28) 32),(R (R Z2381 u102 102) u112 112),Z3689⟩,⟨Z694,Z1790,Z2697,Z3874⟩,⟨Z917,(R u48 (R u40 Z2026 40) 48),Z2972,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4005,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z999 82),Z2097,Z3071⟩,⟨⟨(R Z347 u87 87),Z4130,(R Z347 u87 87),(R Z347 u87 87)⟩,Z1268,(R Z2270 u112 112),Z3517⟩,⟨Z551,Z1533,(R Z2512 u50 50),Z3760⟩,⟨(R Z748 u31 31),(R Z1850 u104 104),Z2757,Z3912⟩⟩,⟨⟨⟨Z176,Z4043,Z176,Z176⟩,Z1076,(R u34 Z2134 34),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4160,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1306 18),Z2311,Z3578⟩,⟨(R Z615 u92 92),(R u34 (R u1 Z1663 1) 34),(R (R Z2619 u55 55) u59 59),Z3801⟩,⟨(R u48 (R u32 Z796 32) 48),(R u40 (R u34 Z1906 34) 40),(R u40 Z2871 40),Z3934⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4063 u29 29),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1120 82),(R Z2191 u59 59),Z3321⟩,⟨Z486,(R (R Z1391 u92 92) u123 123),(R u48 Z2342 48),Z3637⟩,⟨Z651,Z1764,(R Z2671 u50 50),Z3837⟩,⟨(R u18 Z890 18),(R (R Z2007 u104 104) u119 119),(R (R Z2938 u59 59) u61 61),Z3957⟩⟩,⟨⟨⟨(R u23 Z310 23),Z4110,(R u23 Z310 23),(R u23 Z310 23)⟩,(R u23 Z1192 23),(R u48 Z2229 48),Z3452⟩,⟨Z525,(R u95 Z1476 95),(R u63 (R u48 Z2392 48) 63),Z3703⟩,⟨Z702,(R Z1794 u97 97),Z2710,Z3882⟩,⟨(R u23 Z936 23),(R u40 Z2034 40),(R Z2990 u50 50),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4010,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1012 82),Z2106,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z380,Z4144,Z380,Z380⟩,Z1280,(R Z2275 u112 112),Z3536⟩,⟨Z558,Z1545,(R Z2538 u97 97),Z3765⟩,⟨(R u95 Z756 95),Z1867,Z2768,Z3916⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4047,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1087 18),(R u98 Z2152 98),Z3222⟩,⟨⟨(R u1 Z426 1),Z4164,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1331 82),(R (R Z2325 u111 111) u125 125),Z3602⟩,⟨Z619,(R u34 Z1719 34),(R (R Z2642 u119 119) u123 123),Z3810⟩,⟨Z814,(R u40 (R u34 Z1917 34) 40),Z2898,Z3938⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4083,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u23 Z1132 23),Z2198,Z3328⟩,⟨Z492,(R u32 (R u28 Z1400 28) 32),Z2354,Z3644⟩,⟨Z657,Z1769,Z2680,Z3849⟩,⟨(R u82 Z903 82),(R u48 (R u40 Z2013 40) 48),(R (R Z2959 u123 123) u125 125),Z3961⟩⟩,⟨⟨⟨(R u23 Z317 23),Z4114,(R u23 Z317 23),(R u23 Z317 23)⟩,Z1224,(R u48 Z2236 48),Z3463⟩,⟨Z531,(R u95 Z1487 95),(R u63 Z2399 63),Z3722⟩,⟨Z715,(R u40 (R u34 Z1800 34) 40),(R (R Z2724 u55 55) u61 61),Z3886⟩,⟨Z953,Z2070,Z2995,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3994,(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,Z2083,Z3004⟩,⟨⟨Z328,Z4121,Z328,Z328⟩,Z1239,Z2252,Z3489⟩,⟨Z542,(R u32 Z1513 32),(R u48 Z2448 48),Z3738⟩,⟨Z721,(R u34 Z1813 34),(R (R Z2747 u119 119) u125 125),Z3899⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4015,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1048 u29 29),(R Z2115 u97 97),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z401 u104 104),Z4153,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1288,Z2294,Z3553⟩,⟨(R u28 Z575 28),(R u127 (R u95 Z1595 95) 127),(R u98 (R u82 Z2587 82) 98),Z3789⟩,⟨(R u32 Z780 32),Z1892,Z2783,Z3923⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4054 u29 29),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1103 82),(R u98 Z2161 98),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z447 65),(R u28 Z1343 28),(R u48 Z2330 48),Z3617⟩,⟨(R Z639 u29 29),(R u98 Z1737 98),Z2647,Z3826⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 Z1962 40),(R (R Z2911 u104 104) u128 128),(R Z3945 u29 29)⟩⟩,⟨⟨⟨Z276,Z4099,Z276,Z276⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),(R (R Z2219 u111 111) u123 123),Z3341⟩,⟨Z512,(R u32 (R u28 Z1407 28) 32),(R (R Z2376 u102 102) u112 112),Z3670⟩,⟨Z665,Z1781,Z2692,Z3866⟩,⟨(R u82 Z912 82),(R u48 (R u40 Z2020 40) 48),Z2965,Z3969⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3998,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z983 18),Z2093,Z3015⟩,⟨⟨Z335,Z4127,Z335,Z335⟩,(R Z1260 u29 29),Z2259,Z3496⟩,⟨Z546,Z1520,Z2488,Z3756⟩,⟨Z726,(R u98 Z1839 98),Z2753,Z3907⟩⟩,⟨⟨⟨Z139,Z4038,Z139,Z139⟩,Z1069,(R u34 Z2125 34),Z3197⟩,⟨⟨(R Z405 u104 104),Z4157,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u28 (R u18 Z1299 18) 28),(R Z2302 u61 61),Z3574⟩,⟨(R Z612 u92 92),(R u32 (R u28 Z1618 28) 32),Z2610,Z3794⟩,⟨(R u48 Z786 48),(R (R Z1900 u97 97) u102 102),(R Z2804 u102 102),Z3929⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4060 u29 29),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1113 82),Z2172,Z3317⟩,⟨Z455,(R (R Z1367 u31 31) u59 59),Z2337,Z3632⟩,⟨Z647,Z1752,Z2655,Z3831⟩,⟨(R u82 (R u65 Z862 65) 82),Z1997,(R (R Z2933 u59 59) u61 61),Z3954⟩⟩,⟨⟨⟨Z300,Z4107,Z300,Z300⟩,(R u32 (R u23 Z1187 23) 32),(R u48 Z2224 48),Z3424⟩,⟨Z519,(R u28 Z1418 28),(R u63 (R u48 Z2385 48) 63),Z3691⟩,⟨Z695,Z1791,Z2699,Z3875⟩,⟨(R u23 Z922 23),(R u48 (R u40 Z2028 40) 48),Z2977,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4006,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1000 82),Z2100,(R u28 Z3086 28)⟩,⟨⟨(R Z349 u87 87),Z4131,(R Z349 u87 87),(R Z349 u87 87)⟩,Z1271,(R Z2271 u112 112),Z3521⟩,⟨Z554,Z1534,(R Z2513 u50 50),Z3762⟩,⟨(R Z749 u31 31),Z1852,Z2761,Z3913⟩⟩,⟨⟨⟨Z184,Z4044,Z184,Z184⟩,(R u18 Z1077 18),(R u98 Z2145 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4161,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1319 82),Z2320,Z3579⟩,⟨(R Z616 u92 92),(R u34 (R u1 Z1666 1) 34),(R (R Z2620 u55 55) u59 59),Z3803⟩,⟨(R u48 (R u32 Z797 32) 48),(R u34 Z1910 34),Z2872,Z3935⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4064 u29 29),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1121 82),(R Z2193 u59 59),Z3323⟩,⟨Z488,(R u32 (R u28 Z1395 28) 32),(R u48 Z2343 48),Z3639⟩,⟨Z652,Z1765,(R Z2673 u50 50),Z3842⟩,⟨(R (R u18 (R Z900 u2 2) 18) u50 50),(R (R (R Z2008 u104 104) u111 111) u119 119),Z2946,Z3958⟩⟩,⟨⟨⟨(R u23 Z314 23),Z4111,(R u23 Z314 23),(R u23 Z314 23)⟩,(R u32 Z1196 32),(R u48 Z2230 48),Z3456⟩,⟨Z528,Z1479,(R u63 Z2394 63),Z3706⟩,⟨Z704,(R Z1795 u97 97),Z2719,Z3883⟩,⟨Z941,Z2064,(R Z2991 u50 50),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4011,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1021 u92 92),Z2109,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z382,Z4146,Z382,Z382⟩,Z1282,Z2276,Z3539⟩,⟨Z559,Z1546,(R Z2539 u97 97),Z3773⟩,⟨(R u95 Z758 95),Z1868,(R Z2776 u50 50),Z3917⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4048,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1088 18),(R u98 Z2154 98),Z3223⟩,⟨⟨(R u65 Z440 65),Z4165,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1332 82),(R (R Z2326 u111 111) u125 125),Z3603⟩,⟨Z620,(R u34 Z1720 34),(R Z2643 u119 119),Z3813⟩,⟨(R (R Z826 u96 96) u112 112),(R u40 (R u34 Z1918 34) 40),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3939⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4088,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u23 Z1135 23),Z2200,Z3333⟩,⟨Z497,(R u32 (R u28 Z1401 28) 32),Z2361,Z3649⟩,⟨Z659,Z1777,Z2681,Z3854⟩,⟨(R u82 Z906 82),(R u40 Z2014 40),(R (R Z2960 u123 123) u125 125),Z3962⟩⟩,⟨⟨⟨Z318,Z4117,Z318,Z318⟩,Z1227,(R u48 Z2240 48),Z3464⟩,⟨Z532,Z1490,(R u63 Z2401 63),Z3725⟩,⟨Z716,(R u34 Z1801 34),(R (R Z2726 u55 55) u61 61),Z3895⟩,⟨Z963,Z2074,Z2997,(R Z3985 u29 29)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
