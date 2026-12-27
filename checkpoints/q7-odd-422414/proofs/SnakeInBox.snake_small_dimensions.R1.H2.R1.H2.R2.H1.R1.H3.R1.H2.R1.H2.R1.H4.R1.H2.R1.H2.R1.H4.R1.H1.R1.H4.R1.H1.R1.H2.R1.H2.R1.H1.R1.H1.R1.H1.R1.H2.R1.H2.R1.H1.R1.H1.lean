import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2568399 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 133053792796736) (lf 141838208024582) (lf 141838208024582)) (lf 106113677893785) (lf 15638077641) (lf 132506990739664)) (node (lf 43432789794827) (lf 1053944579064430763) (lf 132505178595529) (lf 3490079)) (node (lf 17044108140563) (lf 8855234388183685070992) (lf 119311374647448) (lf 3539287)) (node (lf 120407194820755) (lf 12550815898) (lf 16242229475) (lf 102264245534736))) (node (node (node (lf 11208302727) (lf 131956025983066) (lf 11208302727) (lf 11208302727)) (lf 3154436103) (lf 129207314800843) (lf 16309313715)) (node (lf 113811198713999) (lf 1062946280693907596) (lf 120410953392339) (lf 3522863)) (node (lf 118207768879239) (lf 133052988022930) (lf 120410684874907) (lf 3359079)) (node (lf 121506572230797) (lf 35738221944865) (lf 127008828350631) (lf 117657945423896))) (node (node (lf 900812294652559497) (lf 3288670217) (lf 15906480331) (lf 1999084)) (node (lf 97316511015053) (lf 96768768655502) (lf 16443416787) (lf 3178813)) (node (lf 119307280507029) (lf 1098979476296319124) (lf 14832853197) (lf 3342701)) (node (lf 88521357615247) (lf 1745101) (lf 1630362445917274154) (lf 1277980))) (node (node (lf 13624500363) (lf 32438747488267) (lf 114363102478534) (lf 3350935)) (node (lf 5570453523) (lf 97318524526737) (lf 119311441649815) (lf 3293511)) (node (lf 50029859659795) (lf 11511056563710483300376) (lf 6241853521) (lf 3252619)) (node (lf 2214846481) (lf 127007486173319) (lf 15906726093) (lf 131953073193006)))) (node (node (node (node (lf 9799024774) (lf 126457662455886) (lf 9799024774) (lf 9799024774)) (lf 864779649745649816) (lf 15638012041) (lf 1085497268139327664)) (node (lf 43433863536647) (lf 1417261) (lf 132505178546321) (lf 3260709)) (node (lf 5838675991) (lf 7717953587) (lf 51133398278219) (lf 3490139)) (node (lf 120409073868947) (lf 35738222026805) (lf 57731273252903) (lf 119856431841296))) (node (node (node (lf 13355835527) (lf 131956831289446) (lf 13355835527) (lf 13355835527)) (lf 10847144907794660253702) (lf 1053962173398221003) (lf 204517015191604)) (node (lf 96217938911367) (lf 26941189316623) (lf 120410953375891) (lf 3408183)) (node (lf 963857191877664914) (lf 4094074931) (lf 120960977551514) (lf 3506535)) (node (lf 990879889489084564) (lf 11806492703664302850080) (lf 62129454243913) (lf 131951596797976))) (node (node (lf 5033287691) (lf 12416524455) (lf 15906611405) (lf 1056863)) (node (lf 6493974569610265067656) (lf 62125695688749) (lf 14564368533) (lf 3375425)) (node (lf 7969822190145161576596) (lf 3422871575) (lf 14832738461) (lf 3482023)) (node (lf 87971601793174) (lf 56630687948871) (lf 130307900137643) (lf 113260301500446))) (node (node (lf 112710479093899) (lf 10994520702001000833034) (lf 113813011087502) (lf 3514795)) (node (lf 10403111059) (lf 132503030849705) (lf 14430036119) (lf 3359055)) (node (lf 50031738707987) (lf 101716906541208) (lf 12986931216839938277408) (lf 3416479)) (node (lf 2214830097) (lf 1646665) (lf 1080994218401956012) (lf 117660227125306)))) (node (node (node (node (lf 2617368583) (lf 1687630) (lf 2617368583) (lf 2617368583)) (lf 160532187676712) (lf 58829979623499) (lf 1666395641519685682)) (node (lf 87420906365067) (lf 4094042157) (lf 1080978823225868432) (lf 3162411)) (node (lf 2080563207) (lf 7718002739) (lf 12765570287955625001034) (lf 3375457)) (node (lf 8043618172539944263826) (lf 33539064438813) (lf 1612345848116068390) (lf 133050571571216))) (node (node (node (lf 7305658333200028598407) (lf 133057014022256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005338427527) (lf 5436448843) (lf 16443416757)) (node (lf 6420178585566483398790) (lf 1360113478899384334) (lf 1089990970819895442) (lf 3522871)) (node (lf 1253401) (lf 4094074901) (lf 6241869909) (lf 3342697)) (node (lf 18144022454287) (lf 12953518240) (lf 132506789404873) (lf 102265050841116))) (node (node (lf 10403029131) (lf 15637815465) (lf 12322848423588720623686) (lf 1056833)) (node (lf 7674638256168252850312) (lf 62126769446959) (lf 48934106587159) (lf 3178821)) (node (lf 1269787) (lf 170427658059798) (lf 778319) (lf 3391859)) (node (lf 1318945) (lf 12027736546106405347334) (lf 129758144315562) (lf 128653464518686))) (node (node (lf 918820095555379338) (lf 96218878664843) (lf 7583965263) (lf 3162383)) (node (lf 14161240211) (lf 106114751766673) (lf 5973401673) (lf 3539279)) (node (lf 102815008792731) (lf 32439015923739) (lf 12987084339227268874272) (lf 3441023)) (node (lf 4362346513) (lf 5973352521) (lf 62129722499121) (lf 131953878499386)))) (node (node (node (node (lf 4765048839) (lf 131955757547606) (lf 4765048839) (lf 4765048839)) (lf 12081004712) (lf 12175328519691929477130) (lf 16443662515)) (node (lf 96216999387271) (lf 15906218155) (lf 63227757748243) (lf 3408175)) (node (lf 87421443301523) (lf 133603213615283) (lf 12765570287405265141786) (lf 3539297)) (node (lf 1286173) (lf 11658630518499183001628) (lf 15638257831) (lf 95667712540696))) (node (node (lf 110511187370119) (lf 3288670247) (lf 7315529805) (lf 1892567)) (node (lf 7600842271574514024582) (lf 97318524477583) (lf 7852433491) (lf 3391803)) (node (lf 84628054252200188107210772) (lf 16443154611) (lf 6241755165) (lf 3506539)) (node (lf 10551960966121102983182) (lf 630857) (lf 1925227) (lf 119857237147676))) (node (node (lf 11476787339) (lf 1400875) (lf 114912858300615) (lf 3227907)) (node (lf 3422740499) (lf 62126769446953) (lf 12617996333166656897046) (lf 3293509)) (node (lf 32437539397651) (lf 4362543145) (lf 6376087583) (lf 3539315)) (node (lf 2214846493) (lf 118210990497927) (lf 62129722712109) (lf 105564793733166))) (node (node (lf 25840603766799) (lf 129205167055019) (lf 7583965257) (lf 3359007)) (node (lf 117108525703317) (lf 132504104607913) (lf 12691760790363645214744) (lf 3359063)) (node (lf 102814874558603) (lf 1414163272302936090) (lf 194621209362531) (lf 83572547584016)) (node (lf 88521357598865) (lf 14564270279) (lf 13577380161131920359472) (lf 119859653066816))))) (node (node (node (node (node (lf 1138823) (lf 1572928) (lf 1138823) (lf 1138823)) (lf 106113677893777) (lf 14027399305) (lf 132506990739632)) (node (lf 43433863536651) (lf 1053937981860438154) (lf 114912858284177) (lf 3522847)) (node (lf 2080579607) (lf 8855301943827363070096) (lf 119311374549144) (lf 3211609)) (node (lf 102815008776331) (lf 12550750362) (lf 16242262243) (lf 105562780467216))) (node (node (node (lf 13355786375) (lf 133055537627226) (lf 13355786375) (lf 13355786375)) (lf 6912598055) (lf 120410416439435) (lf 16309182643)) (node (lf 96217938911371) (lf 1433647) (lf 133605361361107) (lf 3309873)) (node (lf 118208171532435) (lf 133053390676114) (lf 120960977617098) (lf 3408231)) (node (lf 121506572181645) (lf 11806492703664571351088) (lf 15503777959) (lf 119856968712216))) (node (node (lf 1138699) (lf 7046832169) (lf 14832771277) (lf 1999068)) (node (lf 97317584773263) (lf 96218677297294) (lf 14295916693) (lf 3277117)) (node (lf 101715094462601) (lf 3825623079) (lf 121510733389981) (lf 3285391)) (node (lf 87421577519247) (lf 14228750536) (lf 1630361895557480490) (lf 95668115193886))) (node (node (lf 7453250302387237781643) (lf 58827831894059) (lf 936862535504150670) (lf 3416479)) (node (lf 10403094675) (lf 132503030849709) (lf 14430134471) (lf 3342663)) (node (lf 32437673615371) (lf 106115288703129) (lf 6241853473) (lf 3449251)) (node (lf 4362346527) (lf 963883583378350214) (lf 15906726061) (lf 1425454)))) (node (node (node (node (lf 1105927) (lf 128656685744206) (lf 1105927) (lf 1105927)) (lf 864779649745649808) (lf 8560262142083443769480) (lf 1990771)) (node (lf 43433863667727) (lf 3288703019) (lf 941365585509941392) (lf 3309861)) (node (lf 2080563219) (lf 63225878454323) (lf 51133398278171) (lf 3244381)) (node (lf 120409073868939) (lf 35738222026797) (lf 56631493189671) (lf 126453501706256))) (node (node (node (lf 11208417415) (lf 1884262) (lf 11208417415) (lf 11208417415)) (lf 96218610196615) (lf 981897982156300426) (lf 16443662549)) (node (lf 113810124955783) (lf 25841409253391) (lf 133605361344659) (lf 3424567)) (node (lf 963853893275631750) (lf 7852171315) (lf 990912328639266970) (lf 3539303)) (node (lf 990879889489084556) (lf 106115288670369) (lf 62129454243881) (lf 1245208))) (node (node (lf 2885902347) (lf 15637749927) (lf 15906480269) (lf 25636634718)) (node (lf 7674566190327676371080) (lf 35737416622121) (lf 16443482325) (lf 3506497)) (node (lf 7969822186296669536392) (lf 170428060811302) (lf 995415378645057692) (lf 3506545)) (node (lf 87971601793166) (lf 56630151012359) (lf 129207851638955) (lf 117658348077086))) (node (node (lf 95118293082253) (lf 10994736874783114616842) (lf 1712209) (lf 3547567)) (node (lf 12013723795) (lf 106114751783057) (lf 972895731106496662) (lf 3440975)) (node (lf 50031738707979) (lf 1531963) (lf 12987084340327049003040) (lf 3359103)) (node (lf 4362346525) (lf 5436416071) (lf 1974385) (lf 119859250413626)))) (node (node (node (node (lf 4764852231) (lf 119861129461846) (lf 4764852231) (lf 4764852231)) (lf 1417385) (lf 58829979639883) (lf 1666395090623021106)) (node (lf 96216999387275) (lf 7315267629) (lf 1728595) (lf 3244331)) (node (lf 47830836371463) (lf 7717937171) (lf 104575551798932480008470554) (lf 3440993)) (node (lf 8043618172539944263818) (lf 35738221977629) (lf 1612345298024710182) (lf 1179664))) (node (node (node (lf 84122371432583) (lf 1966192) (lf 84122371432583) (lf 84122371432583)) (lf 95668787273862) (lf 6241755211) (lf 134706416484532)) (node (lf 7600842263877932630150) (lf 1360112928808026126) (lf 1089990970954113170) (lf 3178809)) (node (lf 48930482233367) (lf 7852236853) (lf 6241869901) (lf 3391851)) (node (lf 18144022421519) (lf 12953452704) (lf 132506789404841) (lf 105563585773596))) (node (node (lf 11476770955) (lf 12416524425) (lf 12322848423588720623630) (lf 3162371)) (node (lf 1204243) (lf 62125695688721) (lf 48934106488855) (lf 3195205)) (node (lf 17044376608787) (lf 1515577) (lf 778271) (lf 3424627)) (node (lf 18144022470681) (lf 118211393167559) (lf 129207784521898) (lf 131951999451166))) (node (node (lf 918828891648401546) (lf 129204361732267) (lf 5436465169) (lf 3211535)) (node (lf 14161436819) (lf 132504104607917) (lf 5973401625) (lf 3162451)) (node (lf 120407194837147) (lf 11584825526706189451290) (lf 1859683) (lf 3473791)) (node (lf 88521357631641) (lf 7047094345) (lf 13577380161132188991568) (lf 1523770)))) (node (node (node (node (lf 79187223900077411688054791) (lf 133055269191766) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1368103) (lf 120410416455883) (lf 134706483716275)) (node (lf 113809185431687) (lf 11879686285) (lf 63228026183699) (lf 3440943)) (node (lf 118207768879251) (lf 133603213598867) (lf 121510733439179) (lf 3162467)) (node (lf 51131384569883) (lf 1581121) (lf 128108608413863) (lf 102264782405656))) (node (node (lf 110511187435657) (lf 3825541159) (lf 7315628109) (lf 16242229462)) (node (lf 1187857) (lf 96218744414351) (lf 6241853525) (lf 3473723)) (node (lf 84628054252200188107210760) (lf 12416622741) (lf 12839352759550854397980) (lf 3539307)) (node (lf 10551960966121102950414) (lf 178126521466952) (lf 59930565173323) (lf 126454307012636))) (node (node (lf 13624270987) (lf 32438747504683) (lf 114912858300559) (lf 3260675)) (node (lf 5570224147) (lf 62126769446929) (lf 12617996333166656798742) (lf 3342661)) (node (lf 32437539397643) (lf 4362543129) (lf 6376054863) (lf 3178869)) (node (lf 18144022437905) (lf 127007083520135) (lf 1639370194860736556) (lf 113261375242286))) (node (node (lf 43432789811215) (lf 129204361715851) (lf 7583965201) (lf 3408159)) (node (lf 954862087250813074) (lf 132503030800529) (lf 119311441764505) (lf 3408215)) (node (lf 120407060603019) (lf 1414162721943142426) (lf 194621209395299) (lf 85771570872336)) (node (lf 106113677910169) (lf 15638012103) (lf 132507057856689) (lf 126456722931776))))) (node (node (node (node (node (lf 1204359) (lf 117661569302606) (lf 1204359) (lf 1204359)) (lf 106113677861009) (lf 15638143177) (lf 132506990543024)) (node (lf 25840603750407) (lf 1053944578930204810) (lf 132505178595473) (lf 3178789)) (node (lf 47830836387863) (lf 1466419) (lf 119311240331416) (lf 3359067)) (node (lf 120407194820747) (lf 102816283967642) (lf 1892455) (lf 113259361976336))) (node (node (node (lf 10134610055) (lf 1785946) (lf 10134610055) (lf 10134610055)) (lf 56628003266567) (lf 129206509461643) (lf 1099011914909499570)) (node (lf 113810124955787) (lf 26941189349415) (lf 120410819158163) (lf 3309875)) (node (lf 118208171532423) (lf 1482805) (lf 990912328639266970) (lf 3424615)) (node (lf 720662262378037388) (lf 11806492703664571351072) (lf 1044962122311188646) (lf 126454038577176))) (node (node (lf 1812062219) (lf 7046897705) (lf 15906513101) (lf 1933532)) (node (lf 114909770817679) (lf 1450033) (lf 14832836821) (lf 3309885)) (node (lf 6789122479188201341064) (lf 3825623063) (lf 14832853149) (lf 3375473)) (node (lf 720663361889681550) (lf 1630279) (lf 130307900334283) (lf 102265185058846))) (node (node (lf 86321394720907) (lf 58827026554891) (lf 114363102478478) (lf 3449251)) (node (lf 12013707411) (lf 106114751783081) (lf 118211661586583) (lf 3162443)) (node (lf 50029859659787) (lf 106115288604825) (lf 8657805393) (lf 3187075)) (node (lf 18143888220177) (lf 1035941177416278150) (lf 16175177933) (lf 105565599039546)))) (node (node (node (node (lf 1006706695) (lf 131955220676686) (lf 1006706695) (lf 1006706695)) (lf 864779649611399312) (lf 1663051) (lf 1666395641519816786)) (node (lf 81605370651179753903570950) (lf 4094009387) (lf 1080978823360118928) (lf 3326245)) (node (lf 47830836371475) (lf 63225475784723) (lf 51133398212635) (lf 3342685)) (node (lf 6862900449933387776138) (lf 35738222026781) (lf 1612345848116297798) (lf 128652524994576))) (node (node (node (lf 13355901063) (lf 131957099724906) (lf 13355901063) (lf 13355901063)) (lf 127005338443943) (lf 1053955576194228362) (lf 16443662517)) (node (lf 113811198697607) (lf 1360113478899417126) (lf 981902380739747986) (lf 3473719)) (node (lf 963857191877664902) (lf 4094107701) (lf 120410617757850) (lf 3178857)) (node (lf 990879889489035404) (lf 106115221553312) (lf 1621353597059530792) (lf 86871887822876))) (node (node (lf 5033385995) (lf 12416589993) (lf 1695823) (lf 1056881)) (node (lf 7674638247921714299016) (lf 62125695688745) (lf 14832803989) (lf 3522881)) (node (lf 7969822190145161576584) (lf 170428060811286) (lf 778331) (lf 3539313)) (node (lf 87971601760398) (lf 56630687883271) (lf 129758144512202) (lf 119857371365406))) (node (node (lf 112711552966797) (lf 10994736881380184383498) (lf 5436465229) (lf 3383707)) (node (lf 14161207443) (lf 132504104607919) (lf 1777753) (lf 3457359)) (node (lf 87421711769747) (lf 33539064487979) (lf 12987084340327048937504) (lf 3383707)) (node (lf 2214797329) (lf 5973286983) (lf 62129722695761) (lf 126456320278586)))) (node (node (node (node (lf 2617434119) (lf 126458199326806) (lf 2617434119) (lf 2617434119)) (lf 1482921) (lf 58829979607051) (lf 16443662563)) (node (lf 113809185431691) (lf 7315365933) (lf 63227623530515) (lf 3309867)) (node (lf 5838725143) (lf 11289920815357093109778) (lf 12765570287955625000986) (lf 3490145)) (node (lf 8043618171440365453450) (lf 35738221912093) (lf 15638257891) (lf 85772107743256))) (node (node (node (lf 92918464454791) (lf 1982578) (lf 92918464454791) (lf 92918464454791)) (lf 126455515512999) (lf 7315497035) (lf 1990887)) (node (lf 7600842271574581174410) (lf 97318524510375) (lf 1744981) (lf 3309881)) (node (lf 48932092846103) (lf 12416622771) (lf 6241869853) (lf 3441003)) (node (lf 17044242358287) (lf 106115221553312) (lf 128108541313192) (lf 113260167282716))) (node (node (lf 13624254603) (lf 15637881001) (lf 12322848423588720590862) (lf 3187075)) (node (lf 1812111379) (lf 62126769446957) (lf 47834326425623) (lf 3227973)) (node (lf 32437673631771) (lf 4362543157) (lf 6376087639) (lf 3473779)) (node (lf 18144022470673) (lf 127007486189767) (lf 1941613) (lf 133051511095326))) (node (node (lf 918828892453707914) (lf 129205167038635) (lf 62127843434513) (lf 3244303)) (node (lf 86321931657363) (lf 132503030833297) (lf 5973385241) (lf 3277139)) (node (lf 102814874558611) (lf 1414163272303001642) (lf 63229100089443) (lf 3506559)) (node (lf 88521357631633) (lf 7047159881) (lf 13577380161132188991536) (lf 113262583201856)))) (node (node (node (node (lf 9597689991) (lf 1753174) (lf 9597689991) (lf 9597689991)) (lf 3154452519) (lf 129207314784459) (lf 134706483585203)) (node (lf 96217938927759) (lf 15906250925) (lf 12470404365078758055954) (lf 3457327)) (node (lf 87421443301511) (lf 102266662445202) (lf 121510733439131) (lf 3309923)) (node (lf 121506840682651) (lf 35738222010417) (lf 15504007367) (lf 105563317338136))) (node (node (lf 756688309946753158) (lf 7046766631) (lf 14027432139) (lf 16443613405)) (node (lf 44533509398543) (lf 96768768688294) (lf 7852466261) (lf 3506491)) (node (lf 84122774184073) (lf 16443187381) (lf 14832853205) (lf 3178861)) (node (lf 10551960965571011592206) (lf 1679561) (lf 1630362445917470794) (lf 128653330300956))) (node (node (lf 11476885643) (lf 58827026571307) (lf 114912858267791) (lf 3293443)) (node (lf 3422773267) (lf 91882494649641645356941328) (lf 12617996332616565440534) (lf 3162439)) (node (lf 50031738724379) (lf 3825541145) (lf 6376054815) (lf 3277173)) (node (lf 2214846489) (lf 127008023109831) (lf 1639371844329504812) (lf 117659421818926))) (node (node (lf 43433863553039) (lf 129205167022219) (lf 132505178595533) (lf 3440927)) (node (lf 954862087519248530) (lf 132504104607889) (lf 119311441666201) (lf 3424599)) (node (lf 120409073885339) (lf 102816351084699) (lf 133606435250403) (lf 86871082516496)) (node (lf 106113677910161) (lf 13490512009) (lf 132507057660081) (lf 128655746220096))))) (node (node (node (node (node (lf 1204363) (lf 119860592590926) (lf 1204363) (lf 1204363)) (lf 725166411895472272) (lf 14564270217) (lf 132506722107568)) (node (lf 43432789794823) (lf 1053944579064422538) (lf 132505178579089) (lf 3227941)) (node (lf 1677910023) (lf 3959857203) (lf 1794139) (lf 3391835)) (node (lf 120409073901723) (lf 102816283967642) (lf 57731273482311) (lf 117657408552976))) (node (node (node (lf 11208351879) (lf 128658296356966) (lf 11208351879) (lf 11208351879)) (lf 6912532487) (lf 129207314768011) (lf 2007157)) (node (lf 113811198697611) (lf 26941189349391) (lf 133605361377491) (lf 3359031)) (node (lf 711652314142883974) (lf 3825639475) (lf 120960977617050) (lf 3457383)) (node (lf 8117288054694580748428) (lf 11806492703664571285536) (lf 1908841) (lf 128653061865496))) (node (node (lf 2885804043) (lf 11879653543) (lf 14027432077) (lf 16376496348)) (node (lf 114910844690577) (lf 35737416622125) (lf 16443449557) (lf 3350935)) (node (lf 7969714099905612644488) (lf 3825524759) (lf 14832803997) (lf 3457393)) (node (lf 720663361889681550) (lf 47834058006599) (lf 130307900334251) (lf 105563719991326))) (node (node (lf 95118293049483) (lf 58827831861259) (lf 114363102445710) (lf 3482023)) (node (lf 14161191059) (lf 97318524493969) (lf 14430134423) (lf 3244363)) (node (lf 50031738740763) (lf 105565532881048) (lf 12987084340327049003088) (lf 3219847)) (node (lf 2214830105) (lf 1035945575462789254) (lf 16175177901) (lf 113262180548666)))) (node (node (node (node (lf 1543626759) (lf 133054732320846) (lf 1543626759) (lf 1543626759)) (lf 368681) (lf 50033081294923) (lf 1666395641519816754)) (node (lf 81605370723237347941498886) (lf 7315234859) (lf 1080978823360086160) (lf 3162407)) (node (lf 5838659603) (lf 3959840787) (lf 50033349713947) (lf 3318163)) (node (lf 8043492070650799079562) (lf 33539064504349) (lf 1612345848116297766) (lf 131951059927056))) (node (node (node (lf 13356032135) (lf 1917034) (lf 13356032135) (lf 13356032135)) (lf 127004935774343) (lf 1053962173263995018) (lf 134706483601589)) (node (lf 113811198828687) (lf 1360113478899417102) (lf 1089988771796639890) (lf 3506487)) (node (lf 963857191810515078) (lf 7852204085) (lf 1810525) (lf 3309929)) (node (lf 1302559) (lf 12953518256) (lf 1621357445551554600) (lf 95667980976156))) (node (node (lf 9597722763) (lf 11879653513) (lf 44535523139599) (lf 8657969217)) (node (lf 7674638256168252850316) (lf 35737416622097) (lf 1761367) (lf 3547567)) (node (lf 7969822190145161560200) (lf 170428060712982) (lf 778327) (lf 3359091)) (node (lf 87421510402190) (lf 12027664488512367419398) (lf 129758144512170) (lf 126454441230366))) (node (node (lf 774704907479523466) (lf 102816082665643) (lf 5436465225) (lf 3522823)) (node (lf 12013756563) (lf 132503030849681) (lf 5973401685) (lf 3490127)) (node (lf 87421711769739) (lf 33539064422427) (lf 12987084340326780502048) (lf 3408255)) (node (lf 4362346521) (lf 7047028807) (lf 62129722695729) (lf 128655343566906)))) (node (node (node (node (lf 4764917767) (lf 128657222615126) (lf 4764917767) (lf 4764917767)) (lf 1482925) (lf 12175256455500821782538) (lf 16443662547)) (node (lf 87420906365063) (lf 11879686315) (lf 63228026216531) (lf 3359023)) (node (lf 5838659591) (lf 102816485367955) (lf 12765570287955624935450) (lf 3514795)) (node (lf 8043618172539877081226) (lf 11658617006051033448476) (lf 15638257863) (lf 86871619387416))) (node (node (lf 92919001325703) (lf 126455112851590) (lf 6241787981) (lf 1990871)) (node (lf 7600842271574581174406) (lf 97318524510351) (lf 5973385299) (lf 3359035)) (node (lf 48932092911641) (lf 12148170901) (lf 6241820701) (lf 3457387)) (node (lf 10551960966121102983190) (lf 106115221553312) (lf 131957033337000) (lf 117658213859356))) (node (node (lf 10403045515) (lf 15637749897) (lf 12322848423038629232654) (lf 3195139)) (node (lf 1812127763) (lf 35737416572945) (lf 12617996333166656897094) (lf 3260741)) (node (lf 50029859676187) (lf 3825639449) (lf 6376087631) (lf 3506547)) (node (lf 35736342749213) (lf 113812943986823) (lf 62129722712141) (lf 1294366))) (node (node (lf 1171471) (lf 102816082649227) (lf 7583965261) (lf 3490073)) (node (lf 99516339658901) (lf 106114751733905) (lf 5973286937) (lf 3342675)) (node (lf 120407060603027) (lf 1414163272303001626) (lf 194620672491619) (lf 3539327)) (node (lf 106113677910173) (lf 14027399367) (lf 13577380161132188794928) (lf 117660629778496)))) (node (node (node (node (lf 10134560903) (lf 126458467762266) (lf 10134560903) (lf 10134560903)) (lf 56628003282983) (lf 120410282221707) (lf 16309313747)) (node (lf 113810124972175) (lf 15906218125) (lf 12470512453668838203410) (lf 3506479)) (node (lf 118208171548823) (lf 133053390684339) (lf 121510733373595) (lf 3342691)) (node (lf 121506572230805) (lf 35738222010401) (lf 15504007335) (lf 113259898847256))) (node (node (lf 900812294115631238) (lf 3825606697) (lf 14832738507) (lf 16376496348)) (node (lf 44533509398537) (lf 96768768688270) (lf 14832804051) (lf 3522875)) (node (lf 101715094462613) (lf 16443154581) (lf 121510733455517) (lf 3244397)) (node (lf 88521357615255) (lf 1745097) (lf 1630362445917470762) (lf 131951865233436))) (node (node (lf 13624369291) (lf 58827831877675) (lf 113813078204559) (lf 3326211)) (node (lf 5570256915) (lf 106114751783085) (lf 14564384979) (lf 3211591)) (node (lf 32437673615379) (lf 35737953443865) (lf 6375989279) (lf 3342709)) (node (lf 35736342749201) (lf 118211393151111) (lf 16175177963) (lf 119858445107246))) (node (node (lf 25840603750411) (lf 837765199746654346) (lf 114912858316945) (lf 3473695)) (node (lf 1237015) (lf 7084346957107568115856) (lf 119311374647496) (lf 3490135)) (node (lf 102815008776339) (lf 12550815914) (lf 15705358563) (lf 95667175669776)) (node (lf 88521223381137) (lf 14564335817) (lf 132506789224625) (lf 131954281152576))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f6616982db0fb1 0x1f643bf82d10f05 0x1f662a884508eff 0xffc1e1483788e2) (w 0x20ee23584649073 0x20f623483f708c9 0x1c8241fc079055d 0x1db433c47218eda)) (q (w 0x21063b1869a8cf3 0x6da421c76d0d91 0x15340f1884582ce 0x211e41287d70fe6) (w 0xe02424c0590161 0x19ac366484b81d2 0x21360a883808d9b 0x1a5a427c4fd0785))) (q (q (w 0x59c3f648518eda 0x1dac3254853903e 0x1db438848558cda 0x1c443b6876a90af) (w 0x216e2b788598c96 0x1c4435bc76d0d6d 0x20a423d878a90bb 0x1f4c23d877c90bf)) (q (w 0x1c9e333872690c3 0x108429148638b26 0x219e253852290cb 0x119c434c43d1071) (w 0x11fc24183c290d7 0x21be335868290db 0x176c36a87610e7d 0x9e416148718776)))) (q (q (q (w 0x21d611182ac90e7 0xea243bc8510e89 0x14d43df487985a2 0x1dd4325487b9042) (w 0x192c335877690fb 0x19fa341c68310ff 0x732440c69d0e92 0x153c4094883823a)) (q (w 0x59c0dc48858a9a 0x21ae4358468910f 0x1f14444c263055d 0xc6c00447c38f86) (w 0x204c1ee881e9117 0xfec2cd85b4911b 0xf9423e83c28b37 0x22040dc43e587ee))) (q (q (w 0xc7619a831c911f 0x1802448c2990c81 0x10843de48938bbe 0x173244ac7b90f6a) (w 0xd8c10c48978bbe 0x226e08f81cc9133 0x1c5244ec0af0395 0x1b2e365889f8e2e)) (q (w 0x1d2437648a18ada 0x1bbe38b86ee9147 0x199435548a58d3e 0x5dc0bd8008914f) (w 0x1c443b687049153 0x22ae33486bc8e0b 0x19ec456c7690d71 0x22ae4558708915f))))) (q (q (q (q (w 0x22c60ba81790011 0x22450c8a1074d 0x22459c16d02de 0x1dc432548b58952) (w 0x21fe43f86b08ee3 0x22de322829d0765 0x14a245cc3651131 0x213a45dc5410836)) (q (w 0x1b2c1d3484f89f6 0x1f7c05788068d97 0x2405288068fbf 0x22fe333869c917b) (w 0x153c40280a50011 0x72408c811f0aa2 0x14b2460c1fb0396 0x1c0c848b5916a))) (q (q (w 0x157440241918326 0x156c3e541938f92 0x220c9c1930abe 0x23160c088c3830a) (w 0x1b24353c76d0d4d 0x19a435748c7869e 0x232e3b186fc9193 0x1db437c48cd8cfa)) (q (w 0x233e453867c8df3 0x1dca468c0e9025d 0x1a76325869d0e92 0x19ac35048d38562) (w 0x136c46586ea8d43 0xb7c1d946eb88aa 0x235e2a083c291ab 0x1a0246cc6f90e21)))) (q (q (q (w 0x2940e546698cd2 0xafa46dc1830d03 0x1b441dd48dd815e 0x844330868c91bf) (w 0x1a3607685268cc3 0x722470c0a30395 0x23960bf88e38232 0x239e1c0805d06fd)) (q (w 0x23a615888510e21 0x1fa2475c187039d 0x28c3ed48ed8a9e 0x5fc00448ef814a) (w 0x28c0e748f18306 0x174247ac18311e7 0x2bc0e748f784f2 0x23ee17683ae91f3))) (q (q (w 0x72247ec57d0b9d 0x1db437448ff8302 0x1c1a480c7110dd3 0x241637d89038ed2) (w 0x1aaa483c6511005 0xbcc1d946ab9082 0x118402d80b09083 0x1bac3e4490988ce)) (q (w 0x108c29146eb8f96 0xe9c421876a9217 0xe343dd48438c96 0x125c400490d8fda) (w 0x1154402490f8ff2 0x199c37e86ed09b6 0x6ec33e867f0cca 0x67c07e46658dd6)))))) (q (q (q (q (q (w 0x1f420cfc0e3099a 0xf94303467f8aea 0x180c20085b487cb 0x5543dd46eb8c0a) (w 0x1dd2376c7ed0f9e 0x1a0c0dd46fd8e2e 0x244632688328eeb 0x244e1ff84050c0d)) (q (w 0x11a41ff843d0921 0x199c3a343ff88ce 0x12042d8840a8e8f 0xefc1e08490922b) (w 0xda412683b2922f 0x230a1b3c33d06ce 0x119a48cc11d0232 0x85c1b4491b87c2))) (q (q (w 0xb3c1d4491d8426 0xe0c0778320923f 0x1d8c3a9492186fe 0x14c02c80c89247) (w 0x1db63b6874e924b 0x722493c5d50c05 0x24ae08f892983e6 0x149c296843f0859)) (q (w 0x1f7c497c0af125b 0xf7c01849318546 0x24d6111881e9267 0x106c22f884f09d5) (w 0x24de254811b0a5a 0x11a249cc1f10ef9 0x24f6004893b87be 0x24fe09281230011)))) (q (q (q (w 0x250629681cf0846 0x1e1a4a1c46b08cd 0x230a3c8c7910c6e 0x7340e580e9024a) (w 0x251e19a8380928b 0x25024a4c1fb1135 0x8624a0c1cf09ce 0x1aac1a5494b849a)) (q (w 0x1aac159494d8566 0x25463b28652929f 0x254e10880010d0a 0x1e02132c25d04ca) (w 0x25563f387c5013e 0x24c24abc7690ea1 0x2a400481810952 0x1f6e47787df0fb6))) (q (q (w 0x1d3e336874f0c1d 0x1f223efc2630565 0x132407e47db8fb6 0x23be203803e8993) (w 0x20ac498c6391039 0x256e31b881c92b3 0x194c000495d906a 0xfdc1f346538caa)) (q (w 0xc003812a8cab 0xd44188895c92bf 0x258e4af81ce92c3 0x73a4b2c02d08cd) (w 0x258a346c1810d1a 0x19542324963830a 0xa5c142465588d2 0x25a63b4869892cf))))) (q (q (q (q (w 0x259e16189670581 0x1024b5c35b0f55 0x8d611a89330806 0x24ce3f982630fc5) (w 0x201a4b6c5511021 0xf0a4b7c54d0aa2 0xc441bd49718902 0x25d611182b292e7)) (q (w 0x22d2335c66b0d7d 0x208a35fc4210156 0x164a411c8850c6e 0x2ac0e648b58446) (w 0x17402f85d292ef 0x25ee210846892f3 0x180c30284010915 0x16402d85d292fb))) (q (q (w 0x26062a7880492ff 0x173a4c1c42112d9 0x153441249858bbe 0x18fa4c1c983130f) (w 0x9e415f49898c4e 0x263631386429317 0x1afa4c7c5df0c7d 0x24f235fc941014a)) (q (w 0x1afc4bc81810382 0x18dc2a888110b02 0x207235fc9830c72 0x1f5a35fc6bf0a9e) (w 0x1afe35f893d8aa6 0x224c8c3df0011 0x60413f89938152 0x16449f81c9030e)))) (q (q (q (w 0x174c2e685e3128a 0x207431b86390b02 0x72a35fc9830d7e 0x24f24a2c05d00b2) (w 0x1afe4c3854f0d7e 0x11a423283d30921 0x235e29e88d69307 0x231429649958a46)) (q (w 0x26024cbc4e307b2 0x12a429649818aa2 0x266e01680089333 0x22424cec0ed0391) (w 0x149a4cfc2170c66 0x13aa454c5451152 0x190a4d0c84f0236 0x25a43a849a38672))) (q (q (w 0x26262ea89888ea3 0x224d2c1890a4d 0x235c48549a78242 0x108c23484e307a6) (w 0x148c1e988d69353 0x1d2439b49ab88d2 0xa6414e82be8e93 0xafa4d7c645135b)) (q (w 0xac11b49b1848e 0x26ce15f82c3048e 0x26aa4dac3390c65 0x26de23489ab89c6) (w 0x259c4dcc05d0585 0x26ae4d589869377 0x14f42a089970785 0x24f44d5896f0a46))))))) (q (q (q (q (q (q (w 0x110432244e389c6 0x25bc216851f132f 0x265a4d5c05f0d7e 0x265e35f842f087e) (w 0x265c0c089911355 0x13a40e784e300be 0xc441bb44e3927a 0x21a426386429323)) (q (w 0x119c49e812509d6 0x265c28f85211356 0x60400484e300be 0x131e49e805f132e) (w 0x131c4c3894112d9 0x1da439944c7927a 0x14b24a0c6a910d3 0x25b24cbc1cf09ce))) (q (q (w 0x131e27184c708d2 0x164c271c57512b9 0xdec35c86630e46 0x14f425185229357) (w 0x148c30b863e937b 0x26f41e18541088a 0x88c13189aa937b 0xc444dd88150fba)) (q (w 0x24476802f07c2 0x14a40a88185030e 0x205c1e2893d0d1a 0xfdc4de881b0d7e) (w 0x22144c0846508d2 0xfdc44288d7098e 0x131c4c0846908ca 0x1304257468d8a9e)))) (q (q (q (w 0x206e2408466902b 0xb044d5c5fd0bd1 0x85c19c82830c82 0x26f44ad8320937b) (w 0x244cd802b08ce 0x1afc1c0838301d6 0x61c0e784230836 0x2604442893d0d1a)) (q (w 0x224adc4c70a9e 0x26f608e899b8232 0x25644ae85750b85 0x138e2718958937f) (w 0x1aa43318733137d 0x1f7449889b2937f 0x10344df825904c6 0x256c47686bf102e))) (q (q (w 0x26fe263854f0d1a 0x86c11189670fb9 0x1afc4ac89bf12c2 0x108c07f895b11da) (w 0x153c34688851302 0x17543224961898e 0x119c4d58644937f 0x26ec4d782bf005e)) (q (w 0x205c12c82630fba 0x1aec4b9895c8fbb 0x17542e087370cce 0x147c00487dd0c8a) (w 0x25840e781510302 0x153c40b895b11da 0x1a34206841b0846 0x1afc26388851302))))) (q (q (q (q (w 0x1d8c39a44c7927a 0x19ac1ba46678ea6 0x1aee2d886008d1b 0x1cca39bc877055d) (w 0x170c157875392d2 0x1f9a3eec2d309c6 0x15c05283830aa2 0x21de263893d0012)) (q (w 0x22f21c3c187070d 0x25bc22680ab0a9a 0x154405587e6910b 0x21de263893d10ee) (w 0x21dc45ec1870705 0x21de263893d110a 0x10b404f89370419 0x1afc2968527087e))) (q (q (w 0x48c0e48007098e 0x1fca442c93d103a 0x15343f548ed8706 0x24de476818102fe) (w 0x96449e826310ee 0x20ba43bc6bf105e 0x1f74418495b8d7e 0x15d42ea87910c02)) (q (w 0x101439985c30b82 0x230434c85050cc6 0x18dc03b888512ea 0x103400288a910ee) (w 0x13ac22d809f0a7a 0x149c21f842d08be 0x14b426380070d7e 0x2074254893d0246)))) (q (q (q (w 0x217c2ea86008a0b 0x1c4439985710b82 0x1a5c34c866d0cc6 0x181c41445718c92) (w 0x15c415782c505a6 0x1dc3c588d7080a 0x1414276852f098e 0x7240e888770c72)) (q (w 0x13ac22d809f081a 0x149c21f842d08be 0x14b426380070d7e 0x2074254893d0246) (w 0x153440f450592b6 0x141628289868ae3 0x1ae44b9854d1045 0x15c44ba86990cc6))) (q (q (w 0x24f428281510302 0x207431c84c700ee 0x141649e893710ee 0x267c2b8c4cb0c89) (w 0xa0c324c8910532 0x18dc35f80070a0a 0x25b2282c2a3103a 0x24f426380090156)) (q (w 0x24f4052896c8cc7 0x14162828663098e 0x1f8a331c7650de5 0x15443ed866d815e) (w 0x1afc40e85050a9a 0x131e263893d035e 0x1b92282c5a70b19 0x153c26346978eca)))))) (q (q (q (q (q (w 0x1ae60558008898f 0x220a35fc4210a59 0xb142fb46e58156 0x1f84167878e8de7) (w 0x1c92399c2a305a2 0xf7423447258ec6 0x1f6e26283c28ec7 0x11823eec0af08c9)) (q (w 0x6040e747e187a6 0x20c610b83029047 0x180430282510b69 0x1aae35582ac8b6b) (w 0x21de3fd85750ff9 0x1702441c27b0585 0x1cdc2fb48858e92 0x22a605784688e6f))) (q (q (w 0x1b42460c7450bed 0x1b461dd800112a2 0x254a49bc31d0761 0x69249ec307061e) (w 0x9341b4495180ce 0x72a4adc3b30762 0x1aac1a849618122 0x25a611187a48d57)) (q (w 0x15ba365c6cb0ad5 0x1c5c3a5496d88f6 0x150420e85288e97 0x25ce210846092df) (w 0x25d62ae8105036d 0x19ea4c0c5a10b01 0x21642b547698ed2 0x267e481876e930f)))) (q (q (q (w 0x16024d7c64b0a22 0x10b24e0c6370c72 0x270e293852300be 0x27161a688cf0375) (w 0x271e19c861d0c65 0x180a4e4c1870701 0x23642b749cb85f2 0x8041d849cd89b6)) (q (w 0x1c1e3b48706939f 0x1da60b38517108a 0xdfa4e8c5a70c0d 0x5540db49d38672) (w 0x1de40ea879493ab 0x26c64d882c293af 0x276602f805708c9 0x1c524edc1f90399))) (q (q (w 0x5cc0e547158e96 0x21fe43f834c8e97 0xd34464c8c90dfd 0x277e34181b693bb) (w 0x6ea467c8cf0699 0x17ca4f0c4d9119a 0xbdc1da49e388e2 0x192c37e86fe93cb)) (q (w 0x1a0c42246fd89b6 0x1dbe3b7864a908b 0x72236dc6db0775 0x215c2b349e783a2) (w 0x1c5c37f476b8ed6 0x1bf608a86fc8dff 0xdec42bc66b0eed 0x22e41da49e98c96))))) (q (q (q (q (w 0x1ac636786b093d7 0x27b6232802908c1 0x51a4f7c3530769 0x27c608e81cd003a) (w 0xf9a4f9c6b106a1 0x6da4fac46113da 0x232c26c49f7822a 0x1b541dd47138e26)) (q (w 0x96420685d08dab 0x27ee0b3837a93f3 0xeea4fec1670a2d 0x8f42d746d98db2) (w 0x192a11ec58d0b26 0x25c004476b8ed6 0x1c5c38449ff82da 0x28060c5852c8e13))) (q (q (w 0xd3242bc8570c95 0x14f431f4a03822a 0x1734030842a8c7f 0x215c1bb4a058b9e) (w 0x281e42c856c90af 0x267e325899f0a29 0x20da504c3c908a1 0x15c0e64a0b8792)) (q (w 0x1ec0dc4a0d8392 0x1ae605286b8941f 0x258a48ac3d51229 0x19344b64963814a) (w 0x27362a789cc92db 0x1992365c6510d95 0x197400041938326 0x197e32f80008cbb)))) (q (q (q (w 0x232bc6570001 0x196c00046598cb2 0x6e337801a8003 0x84232dc6850421) (w 0x1a2410846658d0e 0x84634582108cdf 0xeea342c6d30775 0x1ddc32543bb8dae)) (q (w 0x192e3b9864a8d0f 0x6a33bc7170ced 0x1d9438d401b8d9e 0x1a2e3b286dc8d13) (w 0x1a3a338c7650ce1 0x1d94348468f8eca 0x195e3b386568d23 0x1962342c7670d09))) (q (q (w 0x1d8433246598ec2 0x1b3e3b086d48ccb 0x19ba000c7430001 0x1d0c1dd466f8e86) (w 0x1b4e38786e08777 0x1b6232ec70f0cb9 0x1b1c32f46d58e1e 0x166e125859a8cbf)) (q (w 0x26aa363c4c1138d 0x15744fb46d7888a 0x1b762ac87688db3 0x1182370c55d0df9) (w 0xbc00446fd878a 0x1c5e2098a088e1f 0xa0a38dc38d0749 0x3c41c0474380ba)))))))) (q (q (q (q (q (q (q (w 0x1d9642a86c88ec3 0x27d2352c65d0d49 0x197c38f47678836 0x1dce02c82828ed3) (w 0x222a3bbc7650751 0x1bda4d5c38313b2 0xbcc10c49c78cbe 0xecc1b2836313ef)) (q (w 0x140ca4a098762 0x284e1a983ae9423 0xec250ac2c50765 0x17543024a1786a6) (w 0xc1f384669433 0x28762178a1b80b6 0x190a379c5d50de5 0xb145094a1f8982))) (q (q (w 0x288e08484d89443 0x1cba512c0270011 0x177c5024a278daa 0x28ae3b485769453) (w 0x22516c0970399 0x28be29089d913da 0xf42518c1810011 0x14a2519c65f0dc6)) (q (w 0x173251ac40d02a2 0x14bc3224a37887e 0x26be20989ae9473 0xf0a3b5c4710ed5) (w 0x191451dc5470a92 0x28fe3308740947b 0x22520c1ef0749 0xbf41d94a4382da)))) (q (q (q (w 0x291e2bb860e948b 0x29261fd83f70c01 0x292e30284010c05 0xeda526c2fd0c0d) (w 0x17944e14a4f85fa 0x10cc2284a518bbe 0x3c32f4a53886e 0x295622a84510092)) (q (w 0x2252bc4410859 0x1c2c29d4a5981da 0x12420c470b8d9e 0x191220cc45508a2) (w 0x10cc2de4a5b8bbe 0x19843984a5d8876 0x29862f3864094bf 0x273a531c4270a51))) (q (q (w 0x147c1c04a659172 0x1c4e389856a94cf 0x1802534c17d0701 0x5e41c14a6b88d6) (w 0x14a407884ae94db 0x1d86079876094df 0x14a2538c2750705 0x1c078842d885a)) (q (w 0x1602539c9c3095e 0x177c4498a050b62 0x150c29f83c2940b 0x1994349826a8a87) (w 0x106434b88de8d27 0x1a5e51385ac8833 0x183a53ac0770395 0x43426e4a77931a))))) (q (q (q (q (w 0x110c41c4a798932 0x29bc2914839898a 0x29ee2f1864494df 0xed253ec1770a4d) (w 0x248c3064a7f858a 0xbd43044a818ee2 0x2a1622183c29507 0x1bf2543c6890cb5)) (q (w 0x7d40e546fd881a 0x27c0e54a89813e 0x29be20d8a6e9517 0x9fa546c3b907a1) (w 0x2540044a8f8532 0x13044324a918136 0x13cc5114a938996 0x29be1e08a6e9447))) (q (q (w 0xf9c01680230295 0x14b40798380952b 0x1c542fb4a978312 0x135c00b83d08e2b) (w 0x1642324a9989b2 0x2a4c46b898e9537 0x2a7636386469527 0x219429480f1145d)) (q (w 0x1a1436f4a2f8842 0x2a861df854a953f 0x1982551c2050761 0x6ea552c2d505b2) (w 0x22e45514aa7822a 0x2aa620684649547 0x22e2555c2030761 0x2ab61d883b305e2)))) (q (q (q (w 0x1f824b8c47d12e1 0x17c0e547e18902 0x7dc1d94aaf88d2 0x272e2d989ca9563) (w 0x11a2559c62b0c85 0x12942934ab587c2 0x29f62558a7c894b 0x191251cc5df1471)) (q (w 0x91c1194ab78bca 0x111622283c29573 0x136255dc3c10bd1 0x5b40e34abd892e) (w 0x2b0624b84d6957f 0x2782561c88b0701 0x27124f0c105092e 0x18b43214ac58206))) (q (q (w 0x2b263168640958f 0xde2565c6ef0e71 0x11243004acd8cd6 0xcf41d84acf8786) (w 0x2b4e14e864095a3 0x25b256ac33d0c81 0x73238ac47b0e2a 0x57428a4ad7813e)) (q (w 0x2b6e02e800895b3 0x10ba56ec2eb0581 0x119223fc46908fe 0x58c32f4adf890a) (w 0xb2c32d4ae182be 0x59432e4ae3858e 0x1c142894ae582c2 0xb2c10845138ada)))))) (q (q (q (q (q (w 0x5f41c14705858e 0x9c15c8ab895cf 0x2ba604c82c09573 0xb02575c2790705) (w 0x11a22ccc5990bfe 0x8dc1614aed814e 0x182c4c04aef9362 0x14a407885229303)) (q (w 0x2bce14282bc95e3 0x119a57ac2ef0581 0x189431d4af7815e 0x10f42174af98afe) (w 0x2bf657b846915f7 0x10aa57fc31906fd 0x2c062e985cf0882 0x140628083bf0a05))) (q (q (w 0xbdc281c3650769 0x2c161b183b09607 0xe02583c2f10765 0x2841604b098636) (w 0x2c362d182369617 0x2c3e01684e90255 0xdfa588c22d0579 0x6e2589c38301de)) (q (w 0xf0a58ac1570ab2 0x2c6645d8b1787aa 0x185e30b84c10c65 0x1eb258dc21b0585) (w 0x26c2334b1d83d2 0x235c2934b1f87be 0x2c8e24084609643 0x22592c3390641)))) (q (q (q (w 0x1baa593c0eb004a 0xaba594c21305c6 0x48c4114b2b8d42 0x231e46383a89047) (w 0x2a12596c0eb0011 0xfdc2968529097e 0x8dc1098284965f 0x2bbc02e896715de)) (q (w 0x2bee57d84669663 0x254a47fc12311fd 0x9dc1c14b33851a 0x2cde272852c966b) (w 0x231a59cc2ed0419 0x29455748c786b6 0x174c54785cc955f 0x2cee09181c8951f))) (q (q (w 0x2cbe2348b2f08c9 0x254a59ec1850395 0x152a10fc225043e 0x89632186410892) (w 0x1e02306c5750c19 0xc443084b3f85a6 0x1a46348865a9683 0x124254fca9f079d)) (q (w 0x255c3084b438886 0x2d1e35082ac968b 0xeba5a4c3110695 0x21a43914b4b85e6) (w 0x2d362a285288e47 0x12fc2944b4f82e6 0x12ba500ca01095e 0xf5c40d4b51897e))))) (q (q (q (q (w 0xf0c2518b2087af 0x14f450f8b209037 0x1dc0e74a1f877e 0x274623589d096a7) (w 0x10ba5aac0ab1235 0xfec1f34b57887e 0x2d6e1fc83e696b3 0x2d7603e808b0ef9)) (q (w 0x2d743e480790f09 0x2d7e1e4845496bb 0x1dd25b0c4750bf1 0x45426c4b638116) (w 0x1f1c0f0878296cb 0x1f4c0aa87be96cf 0x4544e24b698fe2 0x2dae2388452938b))) (q (q (w 0x1a1a4f1c64d13c5 0x22c3e3468d8d1a 0x197434a4b6d8fea 0x862134c26916df) (w 0x7325b8c2e505be 0x2dd608e8b738152 0x28925bbc18111c5 0x289615f82bd00ae)) (q (w 0x12c25bcc3831626 0x18ca5bdc51d097e 0x19145bec6410996 0x4640bf81ce96ff) (w 0x264e05189929703 0x2e0e12682490579 0x2df62f18b7d14f5 0x12b25c2c1f91459)))) (q (q (q (w 0x15c43194b87897e 0x2e2644882990ae3 0x2ca25c5c039028d 0x178c2e74b298bce) (w 0x2e3e05481ce971b 0xdfa5c8c26f0705 0x11ec4064b93866a 0x79c3cc4b9588e6)) (q (w 0x14d43d847998f5e 0x1ba637484528f5f 0x15e25cbc5df0c05 0x104c2284b998e3e) (w 0x2e6e0b68b3a88a3 0x2cea5cec05d0509 0x4945c74b3b82fe 0x12a44978822973f))) (q (q (w 0x9dc0c38b9f0012 0x41c329482384f2 0xc841c041078cb6 0x1641c1492f928e) (w 0xe025d0c1830396 0x1d2593c1cb164e 0x111e06480d1088e 0x512593cba1164d)) (q (w 0x47401b814d0992 0x2e8e22485e88993 0x2e96321864104f2 0x5125d3c33d1726) (w 0x9e45804ba9849e 0x2eb601581cc9757 0x2be25d7c2790ba5 0x26744964bb18c6a))))))) (q (q (q (q (q (q (w 0x2e8c321499d800e 0x2ece19e8ba38c82 0x2e1a5d3cba70761 0x147631286370a3a) (w 0x225c3c22b15d1 0xb025dac0990126 0x2a125dbc0250056 0xef42474a858996)) (q (w 0xf04245448d891a 0x2ee6238856c891f 0x2e0c16080590509 0x2eee12682490426) (w 0x2a163208a850c89 0x104c43e86ef08a5 0x131c3b24bbd8aae 0x2f062ef8640977f))) (q (q (w 0x81a463c651118d 0x104c28b4bc3890a 0x2f1e24483c2978b 0x16fa202c4050b6d) (w 0x22941584bc984c6 0x19441ad87769797 0x218c325477783de 0x10042db48638aea)) (q (w 0x2f3e15c83b4979b 0x20745e8c4f30f55 0x1e7c279880497a7 0x2f5e16f83ae97ab) (w 0x2f6616080590579 0x1914028844b00e5 0x27da5edc1a9035a 0x18d43ea49f785f2)))) (q (q (q (w 0x94412582c097bb 0xef4217883c8497 0x2f8618b838097bf 0xe041c182771659) (w 0xf1e1e3869697c7 0x24e234bc3fd007d 0x26fc2fb493983c6 0x7c01f4be58a5e)) (q (w 0x2f9e07b814e803f 0x22825f4c6310785 0x1b5a450c38d03d6 0x3c45bd46d7853a) (w 0x24e649c8b6696f7 0x2c0a5b3c2011609 0xbc5864b03840a 0x18fe315863e961b))) (q (q (w 0x2d924fec55913f9 0x155455e4b658aba 0x2e1608e8b84957b 0x283a38bc5570e2d) (w 0x15644434a0f8abe 0x29e62ae8a78910f 0x2ee2553c55d154d 0x85c5be4bb98c9a)) (q (w 0x29063288a4096fb 0x13225d3c217174d 0x6044ce44c9842a 0xf1e1e483c6933b) (w 0x1daa3b3c3bd0ecd 0x193438a476b8c9a 0x144e2a685128e2b 0x2da4f0c55913c1))))) (q (q (q (q (w 0x4b205ac0b50006 0x288a05bc129000a 0x155456041298a9e 0x288e2a88b6a825b) (w 0x1322560c5511771 0x15443b544c9800a 0x1dae2ab89ae8aa3 0x2bf24d7c3bd1409)) (q (w 0xe344214a05815e 0x2dae14c85e895fb 0xf24239807d08a9 0x19d40474bb98a9e) (w 0x18842c0408f8cb2 0x24741d74beb8b3e 0x26d630c89b497db 0x2fbe02f851f085d))) (q (q (w 0x63600180050319 0x149a5f8c2eb0765 0x15d42c74bf38a5e 0x28460018a1097eb) (w 0x258a5fbc421165d 0x11cc3da49639352 0xa641424bf98ef6 0x2ff62e4806117f7)) (q (w 0x2fee15e8bd917f5 0xb025ffc3c90b21 0x1812600c0770436 0x2f7c1f34c038bbe) (w 0x301e0308654980b 0x72a604c1e70f65 0x2842334c0b82de 0x1734030827e981b)))) (q (q (q (w 0x7dc1d84c0f8b9e 0x304e52f85ac9823 0x2260ac0ab07ad 0x30660568c17814e) (w 0x20f260dc1d10761 0x109432a4c1d8842 0x108c5974c1f8006 0x308e20985189843)) (q (w 0x2de2612c4130b85 0x112c03a4c2784f2 0xb042cd84668897 0x30a63a183808b37) (w 0x2982615c5e70c89 0xa82530c5e70ae2 0x19bc361407180e2 0x1b0e17283ae8543))) (q (q (w 0x2c4c1c1805f031d 0x30be0828abc985b 0x14a255ac0ad1569 0xbbc15f4c3182fa) (w 0x30d604c82c29867 0x2eca552caa50db5 0x2dec3214c37842e 0x2aec3194c398d8e)) (q (w 0x30b255dcba316fe 0xb4c3be4c3b8a3e 0x30fe206852c987b 0x28925f9c49317e5) (w 0xf243e44c418312 0x3116188834c9887 0x2a7a623c2231011 0x2a143024c498972)))))) (q (q (q (q (q (w 0x31360aa87b89897 0x15d45e486670c1d 0x1d4415646678622 0x2c3c23447518c1e) (w 0x314651385ae989f 0x3132629c4870785 0x25041a54c4d82ce 0xc442ba82231792)) (q (w 0x10d425c8a269283 0x183c1f782430b5e 0x163c2c985c30c26 0x15d41318941055a) (w 0x1ab43a48727117e 0xc441a586a912ae 0x23642b446a98446 0x236608484f3157a))) (q (q (w 0x1e82038c28700e1 0x1de2143c1150206 0xafa3d0c1e903ce 0x289e0018027050a) (w 0x31560ae81670f59 0x1fa262bca27046d 0x31663cd87c5020a 0x316e15788a508a5)) (q (w 0x31762ea840d0b81 0x20aa5a3cb470d0d 0x12143034c5f8446 0x318e08a834e98c3) (w 0xac415680471665 0x319e0fe83b298cb 0x7225c6c2751719 0xb441d34c69804a)))) (q (q (q (w 0x31b6187835098d7 0x31be11d832f0421 0x21f24d3c11b134d 0x125c5a04c71898e) (w 0x31ce4b888929683 0x114c1e48413104d 0x1dfc3ff4c7588aa 0x88c41347338e66)) (q (w 0x31de15888890eff 0xb0263cc09d1865 0x9e45734c7b8456 0x31fe263885498fb) (w 0x5c4593cb270391 0x320e023826c9903 0xac2642c4270ba5 0x2f82641c2ad1906))) (q (q (w 0x541144c8782ea 0x32260ba80088453 0x246a0b6c16d11c5 0x1dc554409b8136) (w 0x2aa604e81ca91c7 0x16fa438c43b10e1 0x10845784c8b8e92 0x3236056896695e3)) (q (w 0x194a4b0c16f12c1 0x2b343434c8f82c6 0xba41718218959b 0x249e2d389269923) (w 0xeca649c3650431 0x2d9c5b84c958402 0x194a64acc95192f 0xcd447d4c998222))))) (q (q (q (q (w 0x32762d98b969937 0x179c3228a4b1475 0x32864b88606993f 0x328e263865115f9) (w 0x210a652c53515b1 0x18a2653c4c70ca2 0x1a3c32d4ca98972 0x32ae263876e8d1f)) (q (w 0x1a1a656c377115a 0x2efc1d24687898e 0x2efe5df83a8995f 0xafa658c31110ad) (w 0x196a659c259013a 0x2d0c2324cb58722 0xcf43214b43907a 0x9545cb8bba996f))) (q (q (w 0x32ee65b83ae9973 0x312a281c1fb0a05 0x1a0c5074cbd9496 0x32fe29a8a068d07) (w 0x163c2c983ef0b5d 0x244c22483c29983 0xbf463044498c0a 0x291e3138a469987)) (q (w 0x331615981b506a1 0x196c647c15f191d 0x32660858c98998f 0x984110821d1279) (w 0x98c3464cc984b6 0x332e2bd85928d1b 0x184a666c71f0026 0x15dc654c60f1952)))) (q (q (q (w 0x19843448ccf8ebe 0xd4c6084cd18cb6 0x21403f865c99a7 0x335e12d82ac99ab) (w 0x16b2667c71f199d 0xa542fb85f507e6 0xa1c3e54cd98522 0x112626284488f97)) (q (w 0x147631280f10a39 0x2cba66dc881055d 0x33762e9897f00ba 0x13e6342870309f1) (w 0x1a1614b829d0ba1 0xdd2243c487178d 0xba465c470384c6 0x32e62ba8612978f))) (q (q (w 0x1aea579cbd915e5 0x28fc2ee4cdf8912 0x338621a85dc947f 0x338e2d884890c0d) (w 0x170a51eccdf1479 0x33962ba876f10d2 0xc52471c8e30b81 0x9dc53643158d4a)) (q (w 0x29b62d98c608d4b 0xaca50cca191065 0xe0a440c1bb1102 0x11ac0664ce78532) (w 0x33ae05682c099d3 0xaa4676c2c10fc5 0x33be16280770436 0xea218ac0dd0629))))))))) (q (q (q (q (q (q (q (q (w 0x1b6216bc35905ae 0xe5a467c115119e 0x29c4d842a18542 0x33c61e488b4872f) (w 0x30d2679c3550cb5 0x2b41614c3584f2 0x332e3448cca99eb 0x1e3a67bc0790ef5)) (q (w 0x2e565ca878508e2 0x15b467cc47b1065 0x2b960428ae499f7 0x200a67ec473100d) (w 0x4243cb4cff92d6 0x6ea680c4cf050e 0xb444214d038116 0x1c2426885149a0b))) (q (q (w 0x28ec55b83c29a0f 0x234e11188d29a13 0x342e41985df105d 0x261c43e8d0713bd) (w 0x1bfc28584d89a0f 0x343643e898713be 0xc8400382831625 0x30a6614837e9a1f)) (q (w 0x34461d382cf0f25 0x14ac03085c90505 0xe0432286c719ce 0x2b9c2a2817d0c86) (w 0x1842e48a5699cf 0x344e1688b6c94af 0x63a68ac4430915 0x194c39e4d1780ae)))) (q (q (q (w 0x14e429b86da9a33 0x341e0b38d069a37 0x2f2e1118bcb16bd 0x2c5268ec1151025) (w 0xfb41e84d1f8cd2 0x240c218851687a3 0x10c6299876f140e 0x6aa3b7c4851805)) (q (w 0x140c7406b80d6 0xce410c418f8006 0x14fc07c81a69a43 0x24ce499882e8a7f) (w 0x29b234ec69d0565 0x253c1a84a6d85f6 0x34163278d04929f 0x348e0f581f10ef5))) (q (q (w 0xe025ffc22317fd 0x10045424d258632 0x2e5e5cb8c030bbe 0x2bf2693c3550cc1) (w 0x15143224afd83d6 0x34ae0f587b49a53 0x34b618884970c25 0x197257ec65115f9)) (q (w 0xd42697c16902d6 0x1eca698c37f060a 0x98c4fd4d3383b2 0x34d629a87b293f7) (w 0x34de0b284150a31 0x86269cc1fb0761 0x7643d84d3b852e 0x34fe1118bf49a7b))))) (q (q (q (q (w 0x35063f98263105d 0x350e0ec81e10ef5 0x1f4a6a2c2171745 0x7843c04c3d987a) (w 0x1fc4131882c9a8f 0x85410b83009a93 0x293e1028a4e9a97 0x2c766a18b1d0ef9)) (q (w 0x275259fcb3f0fe1 0x175439b4d4383b2 0x109c004473784b2 0x85c3168ba29a9b) (w 0x78c0ee879c9a9f 0x78c0f787969aa3 0x13cc0828d0c9aa7 0x7740ec87949a1b))) (q (q (w 0x1e5c0f387ac9aab 0x177c4e54d559aaa 0x35661e488289aaf 0x1fca6adc47110b5) (w 0x357e4128d5d82ce 0x1e4a6b0c19d0c89 0x15b46b1c81108e6 0x359e1788c669acb)) (q (w 0x1e843ca81ed0ef5 0x35a603c87808f43 0x20446b5c4711065 0x7b43cb4d6d8ada) (w 0x7743bc4d6f83c2 0x1e226b7cd6f0efa 0x1ed26b8c80700fa 0x1efa6b9c79f03ce)))) (q (q (q (w 0x3ea6bac7a903ce 0x3ee0d281ab099a 0x133610182f10759 0x27826bbc421151d) (w 0x85c53049e180f2 0x35e62ef8c0e94c3 0x1e026bdc203160d 0x6dc03c878902ce)) (q (w 0x5ec2924d7d8376 0x1c4423986e88a4b 0x2b4e5698ba28dd3 0x8426bfc7af0fd5) (w 0x2d9c10c4d818592 0x361614e83009b07 0x226c3c2010759 0x8144f24d8982ee))) (q (q (w 0x223e44782ae93cb 0x1fa2340c16f0d01 0x9fa3f4c79b09e6 0x24459e4945928a) (w 0x35d42a88d729b17 0x1f44084551930e 0x2940e74d738f26 0x2fbe21f8bee9b1b)) (q (w 0x1cca225c29f0895 0x156c5af47338546 0x11462ab84508ab7 0x350a2a6c54d1949) (w 0x156469b45538aa6 0x25860fa89608ab3 0x21e2425c0eb1095 0x2944b148798c9e)))))) (q (q (q (q (q (w 0x15762ae89c492c7 0x31d2328c6511141 0x153c46c45558aaa 0x83e1078cd89143) (w 0x33ea46cc55f16c5 0x30ec1c1454f8a9e 0x157e2af8682938b 0x114a2abc5571789)) (q (w 0xefc247468388e6 0x12fc1e0842c891f 0x1dea216c92d095e 0x8625afc7890a6a) (w 0x2adc5f44b638532 0x2fa646b8bc58c86 0x30ee3c081ed0f35 0x1f3a63ac2970505))) (q (q (w 0xb4c3c64c439886 0x1dea652c2631a92 0x75458a4cd983b6 0x275e4eb8796962b) (w 0x74e4eb81d319b1 0x2a7a66cc3c9103d 0x1e2a00cc58f0032 0xf3a54fc82905a6)) (q (w 0x5541bb46e38dc6 0x1eb40f2877c99f7 0xed20e9c1d313ae 0x14d441241e585ca) (w 0x34de10d896693af 0x350e62a8c4d0f99 0x156a6c7c26f0431 0x354c3e34d9188e2)))) (q (q (q (w 0x7b43c14d519aa2 0xab468982b29b27 0x1f940f7879a9a27 0x23960fc88e49b2b) (w 0x307a4edc09d13b5 0x22ec1e14d97812a 0x14bc38943d387a6 0x1c4e29685290926)) (q (w 0x1f1a6cccd930f39 0x9ec6424d339a66 0x34d669a87f8990b 0x34cc0f581e30f59) (w 0x1fd40f187c89a67 0x36762a285269b37 0x367e3fd81e30f9d 0x1ff43fc8c230fe9))) (q (q (w 0x52447781449847 0x36866448d3291df 0x11e425b83271549 0xe944c3843110ae) (w 0x2bf40ae8cbf0a9a 0x2154364838d0a6a 0x1f0223cc87d0e12 0x9f44c2454d8a8a)) (q (w 0x1d963b2891e90ab 0x30ca42bc0611535 0x125c65c487d8126 0x2a965308d789537) (w 0xfe61fc83fd0295 0x1e22619c97108c1 0x15c32a4cb999fa 0x116c2154cfd80be))))) (q (q (q (q (w 0x7c40f7877888b7 0x34cc0bc8da09b47 0x36962ba8c249b43 0x7a43c14da78fea) (w 0x314a3d9cd230f66 0x249429f80cf0076 0xbbc43e80650126 0x2a3c1f085808127)) (q (w 0x14fe001842112f6 0xb04161824d1b1d 0x1c0c58a0090fb 0x280610d8bd8924b) (w 0x148a252c1810949 0x31125ecc9c3084e 0x2492629c0ff06a6 0x34043e54da98846))) (q (q (w 0x36ae61685d28f97 0x28b2037c05100dd 0x6145314a2d824a 0x36b612483b494c7) (w 0x16926d7c27715dd 0x25fc0e54db18056 0x36ce05581ce92ff 0xcec07e4db5824a)) (q (w 0x10a207ec147029a 0x59c28a4429887e 0x78c3fe4db7898e 0x36ee0f187f89b73) (w 0x36f63fa81f10f09 0x36fe3c481f10ff1 0x1f326e0c1f10f19 0x36e43e84dbb9b76)))) (q (q (q (w 0x1f4374856c9b73 0x155a374c4c708e6 0x88c34e47078e0e 0x244004469d898e) (w 0x3716075831c9b87 0x20826e3c1f10f15 0x7926e4c80708e2 0x33fc43f41e586ca)) (q (w 0xbbc6714dcb898e 0x3d408d81469b9b 0x37462ef8a4a9b9f 0x1ee2550c3bd1541) (w 0xe8a6e9c7f903d6 0x368c6cc4dd585a2 0x182617986089b33 0x35ba6d1cb030431))) (q (q (w 0x2fc26ebc1d117e2 0x34ac3fa4dd98406 0x376e4b583a89a57 0x35ba304c5e70c11) (w 0x88c3c54ddd948a 0x363e18c8d8e9bbf 0xe026f0c6a51585 0x2ba26c7c3831b1e)) (q (w 0x1c1c0dc4ae98462 0x5c44954707898e 0x378e0fb8c809257 0x37826f2c4711059) (w 0x3792644c6a51912 0x131c22b84550826 0x379610083689bc3 0x361a6f3c171173d))))))) (q (q (q (q (q (q (w 0x9dc0044de986ca 0x37b61628b789bd7 0x1dc26f7c2231051 0x37b41d44771898e) (w 0x216642c8d6c9bdb 0x2fb26f8c1e30fad 0x21626f9cba315a6 0x267a42cc4c71222)) (q (w 0x2a142da499f898e 0x131c0db4df58bbe 0x6ee26381ba836f 0x15ba26bc4c709ad) (w 0x131c2b5456f898e 0x6e626381b88ad7 0x145a0dec4c70379 0x131c28a4517898e))) (q (q (w 0x144626385108a2b 0x15a22b6c4c70ad9 0x131c2b34569898e 0x136e26384da8acf) (w 0x136226ec4c709b9 0x131c28c44d9898e 0x114e26384528a33 0x115a22ac4c708a9)) (q (w 0x131c3ba4457898e 0x261e26389868eeb 0x25b2365c4c70d95 0x131c4ea496d898e) (w 0x21fe263887e93ab 0x2952325c4c70c95 0x131c4f44a55898e 0x277e26389de93d3)))) (q (q (q (w 0x1062529c4c714a5 0x131c38a4419898e 0x2a662638a988e2b 0x2b6242dc4c710b5) (w 0x131c4314ad9898e 0x2a062638a8090c7 0x19423bbc4c70eed 0x131c5034651898e)) (q (w 0x316e2638c5a940f 0x210a346c4c70d19 0x131c65f4843898e 0x33962638ce4997f) (w 0x341a5a3c4c7168d 0x131c4694d07898e 0x2f2e2638bca91a7 0x2b32218c4c70861))) (q (q (w 0x131c6b24acd898e 0x35b62638d6c9acb 0x343257ec4c715f9 0x131c5624d0d898e) (w 0x34162638d04958b 0x223a658c4c71961 0x131c440488f898e 0x1a0e26386829103)) (q (w 0x15426bec4c71af9 0x131c3b24551898e 0x308e2638c228ecb 0x21126adc4c71ab5) (w 0x131c6814845898e 0x1c4e26387129a07 0x31c223cc4c708f1 0x1c2463844c79a3e))))) (q (q (q (q (w 0x37de15f87e29a3f 0x136a6fcc07700fa 0x277426c4dfb8dfe 0x253e111894e93bb) (w 0x13726fec8cd09b9 0x15743cb4dff8792 0xafc01382368f2f 0x104c2aa88169c03)) (q (w 0x205e03d81ba8aab 0x1b6a701c2791b55 0x73227ac4f509ee 0x10ec2fb4e05927e) (w 0x11dc38887450ada 0x11b4299856c88ef 0x38260aa81b89c0f 0x6ea705c1010cbd))) (q (q (w 0x383603c8cdb99b6 0x383e33c87110add 0x2cca708c23b0559 0x35c02580150476) (w 0x6ec0dc82b1055e 0x56196886f0d42 0x176a480c9010ad9 0x91460945db84c6)) (q (w 0xea400a83a69667 0x3540db40158d9a 0x72206ac1010272 0xe241d141019486) (w 0x98432e821106aa 0xabc10e822104b6 0xe8e36686a10562 0x290e6088cb712b5)))) (q (q (q (w 0x862060c0c118cd 0x22e45554c13960a 0x6840654e139af6 0x6860a881bc8197) (w 0x6f470ac86f0d0d 0x230663f88c09c2f 0x3866380886f0375 0x72270dc26313d1)) (q (w 0x10f422d4e1d83f6 0x19340f5847888b7 0x19f44538c6288f3 0x20fe169883e9c3f) (w 0x305a710cabd0ff1 0x2bec2344c1799ea 0x1bec481851095f7 0x267e24b899e9c47))) (q (q (w 0x1f8a712c575105d 0x34642ee4e2785d2 0x10ae21f842a9a33 0x38a6378886f0371) (w 0x119406680550895 0xc0538c069c57 0x301a716c281050a 0x301e14187730006)) (q (w 0x2482717c6d71509 0x380415e4e319726 0x38ce51287e29c03 0x346271ac2c30fc5) (w 0x249268cc26704be 0x1d42492c28300c2 0xaca3a8c2230622 0x4243ce48a5914a)))))) (q (q (q (q (q (w 0x38e608487aa9c6f 0x38ee14a828f06f1 0xd4271ec31113b9 0x26cc3f14e3f8622) (w 0x39060ab87c09367 0xa02714ce2908a5 0x3bc0e74281924a 0x1aa45dd87e2924b)) (q (w 0x6e25ddc35306d6 0x234c3f64e4380f2 0x125c28a4c7798ee 0x391e24b84dc9c8b) (w 0x12961e188d70949 0x15b2724c5df1509 0x1d1c3254e4b8a5e 0x393e16d85f69c9b))) (q (q (w 0x277a728c6ff09b9 0xb445df4e53822a 0x15562aa84529cab 0x6f25a2cb451955) (w 0x12143024e578116 0x9e41768b789cb3 0x26401980d09cb7 0x86417b83b29cbb)) (q (w 0x2216442864a9cbf 0x31c2730c3650991 0xd944e74e63920e 0x35ee6bd8d829ccb) (w 0x2de26c1c5b30c0d 0xf8a733c26f05be 0x1d243254e698052 0x30a414b8bec9cd7)))) (q (q (q (w 0x106c58b4e6d86fe 0x2c5e436846508ce 0x15b2737c0f30641 0x193c72a4e7188f6) (w 0x2e265c48e309cab 0x15ba739c2791bd9 0x14d428b4e7588e2 0x39e61188cf49cef)) (q (w 0x2f9623d8be51ce1 0x39ee5d183391575 0x11742d24e7d84de 0x190273fc2c10c0e) (w 0x2b545bf4e8193a6 0x16941fb8e689d07 0x16cc1168d830582 0xd0e1a18cc09cd3))) (q (q (w 0x3a02660c6ef18e1 0x119a742c2790bbe 0x1902743c5a51572 0x27c2334e898c62) (w 0x251c2ef87429d17 0x22123a1cad51726 0xd8c47d48858826 0x243e4878c229d1b)) (q (w 0x125c611c4130a31 0x1f343e887d51d1f 0x26ac1bf47d58f92 0x27d421f8a1c9357) (w 0xacc6528b3e943b 0x1243684ca58562 0x2b644fe80db096e 0x6e400787090862))))) (q (q (q (q (w 0x5544ef8c710cd2 0xfc6503898707e2 0x1b4627784f10db5 0xa1238bccc10e2d) (w 0x93469d48919122 0x2612748c3b30762 0x160c2d24e939382 0x57473b4e958c6a)) (q (w 0x3a5e1748c7a9cef 0xf246fdcdfb18e1 0x3a6e255892c9d33 0x34148833112a5) (w 0xea406a81390482 0x23da006c1bb0276 0x30dc55d40d58bbe 0x3600683a48273))) (q (q (w 0x388a09dc9071955 0x170a120c12d092e 0x34743e643319cd6 0x1f0247bc12d09b6) (w 0x1fc2711c80303ae 0xe0a735c82102ce 0x18641c04e9d84fa 0x27ce4f986869d3f)) (q (w 0x24442f382f30dd5 0x3a8631a8213120e 0x2482751c60b14c1 0x3a9e3058ea5842e) (w 0x1bae10985e70dd5 0xab2754c31113d1 0xf6c2d24eab85a2 0x136c4648c4487b7)))) (q (q (q (w 0x19042e3837e9193 0x18d430a86210afe 0x137425b849e8c43 0x331c0dc4ead89b6) (w 0x4441aa83590716 0x1dd45df884310de 0x331e1cd89070d0e 0x32641bb83890cb5)) (q (w 0x323c6794eaf836a 0x24f475789df10fe 0xe6c48386870cd6 0x3abe040808719e7) (w 0xea4663838b06b2 0x241c63f86c9074e 0x2a4c4b84cc78736 0x108466e4a938902))) (q (q (w 0x6243b0892c99bb 0xcf410c4761800e 0x30c2758c3b1049a 0xe40a54c318a8a) (w 0x300c12888929d67 0x3ade12c8c5a9d6b 0x9e415f824710e5 0x3aee0b883829d73)) (q (w 0x3a4268bc0ef1a2d 0x1f6a75ec3b1066a 0x101e0a28149080e 0x32a22dc05b08b5) (w 0x37f455340cb833a 0x20e422447db822a 0x202454d88048893 0x2016403880f1016)))))))) (q (q (q (q (q (q (q (w 0x203e3e781dd0f49 0x232c4c38bf309b1 0x197c3684bf38ee2 0x391e1e48e469bfb) (w 0x173a710ce210fed 0x4140dd4ebf84f2 0x221e70a8886820b 0x8621f9c3f31665)) (q (w 0xed2760c249128e 0x171c74a4ec385d6 0x8b42d98b110b4a 0x42426d49cb9396) (w 0x3a40e64b1189e6 0x2bea762c0af113a 0xc67e4ec7805e 0xc0e2fe830299fb))) (q (q (w 0xe0c4d1819d1389 0x38bc2324ec986fe 0x11045b54ecb907a 0xe047658bef0c8a) (w 0x2e8c1608b710672 0x119a766ce6704f2 0x41221ec469087a 0x1dec3ca87b700f2)) (q (w 0x7f456b41058f5a 0x316470481048f2b 0x2a6c3fc41058376 0x1ff43fd87f71002) (w 0x20062a08a6e8f6f 0x29be24083d515ed 0x17a22a0c541156d 0x11a254dcb6b1d4a)))) (q (q (q (w 0x2ade05683df0836 0x2b5e1df84a11641 0x33c06680330411 0x382642581ce98b3) (w 0x34ca767c2d11a91 0x362c0044ed19b3a 0x31aa769cb77170a 0x7cc0b6464f8c9e)) (q (w 0x39c63268e7098d7 0x2f6273ac64d1ce9 0x193423b490b9216 0x2f660038e9a88ef) (w 0x1d0a50dca1b13e9 0x7746864743842e 0x23de26788f69a1b 0x24a734c2e91cd1))) (q (q (w 0x241c6e5409383fe 0x176e14785da9b97 0xe9a73ec2791cf9 0x356a1d3c39b120e) (w 0x5ec0494d5b8c9a 0x2e2610b8b888127 0x31ea74dce9f0c49 0x4745c74c7b815a)) (q (w 0x3b56220842e971f 0x71a494c1731251 0x147276bcb4f00b6 0x3b661c086430c42) (w 0xc526ffc1151bfd 0x280c1c980450022 0xe9455386d918c6 0x3b6e366886f0d62))))) (q (q (q (q (w 0x3b7632285e71851 0x111641e844508c9 0x3b7e2e087530565 0x80c3eb8c550e0d) (w 0x114c3c9856503fa 0x159620981d10d06 0x155422a8cd91025 0x3ee02780fa8aab)) (q (w 0x862383c07d0f1d 0x40c3d148139346 0x64402881ac99b3 0x81401f4191832e) (w 0x2352770c14b0292 0x59c3f34ee38402 0x308a3e4c7c9100e 0x9cc7004c2382ce))) (q (q (w 0x7842398a0684e7 0xc5619383149dcb 0xeba6f8cdf11005 0xfc2379c6450de6) (w 0x104c68543f18a6a 0x17ac4088e29104a 0x121c1fb848a9a17 0x3b9e30186070bca)) (q (w 0x20ca774ce150371 0x1b0a775c8111ab6 0x114a361c2131172 0x383c0dc4acb9596) (w 0x373e4278dce9c1f 0x3bb63e9808b1019 0x135a0c8c1910351 0x305c16144d78792)))) (q (q (q (w 0x3bbe1ef8afa982f 0x2d462948b510a59 0x3bc66b78b671639 0x216a106cd9d0419) (w 0xf141204ef383da 0x9062328467081a 0x1c3e439817f0e1d 0x1f3a6accd591019)) (q (w 0x20e45674ef5822a 0x4243d24839898a 0x1062567c4d709b2 0x3be63ec8ef78866) (w 0xdd4025828b0d25 0x3fc43f469386ee 0x3ae07583229df7 0x1e12455c8ab1321))) (q (q (w 0x2f2a77ec78b1796 0x2bea77fc07d05a6 0x2efc3fc4f018006 0x18cc3204f03920e) (w 0x104c2294f058c6e 0x53419d81469e0f 0xe0c68b837e9e13 0x75e0eb83a89a2f)) (q (w 0x1fac0ab8c550f61 0x179c35d4157989a 0x241c68f890e989b 0x31561318acc921f) (w 0x2d0268fc2f91b05 0x1fe25a0c957131a 0x3272785c7a306b6 0x11d47274f0d85d2)))))) (q (q (q (q (q (w 0x3c3e16885f69c9f 0x2b6200cc0190b19 0x241624b8abd120a 0x32e256cc1f10f25) (w 0x261c42d8bf90a6a 0x1f040fa879297f3 0xe0c18c8e909973 0x335c32d4f118702)) (q (w 0x335e1aa835915c6 0x3c4e13080830d39 0x163a636c10f18d9 0x290278ac2450476) (w 0x29063d5880319fe 0x1fb278bc5471565 0x3c0278cc7ef0aea 0x2bc1618aef005e))) (q (q (w 0x3c6e13188749e03 0x2b6a78ec9c10ba5 0x2aa463c8b750232 0x3ad417f4adb93b6) (w 0x11cc22a4c799806 0x3c8634a826c9e3f 0x28de2ef8a371451 0x24e2791c60b0c75)) (q (w 0x3c960e887b30e96 0x174a793cf1712e1 0x224a39bc5cd0e6e 0x11cc7794f299c92) (w 0x5cc634874a9de7 0x21962a1886498d3 0x52726ce4d0bf1 0x2bea795c2cf00f2)))) (q (q (q (w 0x1f4a796c025005a 0x1de2797c78f00f2 0x1e1c3c4877d1a1a 0x1eac61787d68f0f) (w 0x30be40e8835104a 0x1a1a798c1e30fa5 0x944b24f2b9e56 0x3b407486be92cb)) (q (w 0xc0538dae9e67 0x20c610a88309b5f 0x1f6e1e280770fb5 0x102620482570b6d) (w 0x71a71ec4971c79 0x387279ac16f0122 0x7d479a4f37823e 0x3ce60fb8c0a9e6b))) (q (q (w 0x28420e2cbcf0389 0x4940e681cf03ee 0x3cee0fb8b9a979f 0x7f41608dad046d) (w 0x36b600282eb013a 0x84432e80171e3d 0x4d47794f1f86aa 0x200c0e281fb0f56)) (q (w 0x8fc07f80d71e3e 0x86c1a5835106a6 0x20440a882bd1bf2 0x1a1c35882c511ba) (w 0x207209ac64b1146 0x24b44cc84930252 0x15943418825081a 0x1a1c1d981fb0f56))))) (q (q (q (q (w 0x1abc35888a30dfe 0x54441787f30d5a 0x41a2b2c0a31022 0x7ec3d5835706ba) (w 0xd441a980ff038a 0x97c13385650696 0x37e41b88151105e 0x86c3f988dd1022)) (q (w 0x9c051800901a6 0x24cc12c82bd057e 0x1d1c29786f2804f 0x244423d864b140e) (w 0x9c17683ab1066 0xec2083c93303a2 0xb7c17282191766 0x24cc083802705da))) (q (q (w 0x1e4c0fe8aa8804f 0x24cc3eb8151004e 0x41e65987d6804f 0xb1455481d11085) (w 0xdbc0a88793020e 0x241c49987d70fe6 0x210a083c0271006 0x200c083813503e2)) (q (w 0x9643eb8027120e 0x20bc12f893304ce 0x9e3f9836f06e2 0x2584083cb9b0011) (w 0x352c1d74135945a 0xd761028aac838b 0x159616988e91ce1 0x277a421c33b0349)))) (q (q (q (w 0x285c43f48e9909a 0x1a8415782b11992 0x1dba4ccca150d0e 0x27dc1da476f85fa) (w 0x2ece0558bce955b 0x21045b388b91559 0x32ce66e8d76955b 0x192c3ba874911c5)) (q (w 0x14c423786da91c7 0x381c27a898710b6 0x2efa36dcc71113e 0x14621afc2cb06be) (w 0x1c240b089df01b6 0x240422940db98e2 0x14b4293840d0a5e 0x1c4472585229203))) (q (q (w 0x6e47148679081a 0x31e2480c90102a2 0x26f40804c7994c2 0x9141fa8c50937b) (w 0x24847648ba698a3 0x2382664c279175e 0x2bd459c4d7782de 0xba473f4b398582)) (q (w 0x21ca116c5b3045a 0x274a6fcc02b004a 0x18c43214e0784f2 0x142628487d88c63) (w 0x32da714c52f130d 0x18457d4e4b8a5e 0x1845ef4e7f88d2 0x13d2779c3e70caa))))))) (q (q (q (q (q (q (w 0x166c30344f59c16 0x382e1ea8b228b37 0x3ab261ac2311869 0x76c40b4f1f8dee) (w 0x3ee07d81ca902f 0x1b3c18684950c25 0x28fc39e873f0ca6 0xa4c12185ef0bba)) (q (w 0x2d1c1f780490026 0x1a1c3508bf50566 0x32ac4ab864b0e4e 0xc362ba8331086a) (w 0x20d2228ccc108a1 0x14cc46f44958c6a 0x14242b345318a62 0x41e51681068a13))) (q (q (w 0x20d22b3c5450355 0xcb432d45dd8c6e 0x1d143888be48d9f 0x39a251fcc7f0e7b) (w 0xda455d822d0c72 0x2b0a5f2c5831712 0x310a660c1c10152 0x5f44e581931a16)) (q (w 0x25c41038bd31dce 0x180c303846b018a 0xcf4315836904aa 0x18dc40e87cb1db2) (w 0x1dc1d783b303a2 0x64e5bc837d02a2 0x54403b89111c2d 0x18dc3eb87cb0326)))) (q (q (q (w 0xc1456287968327 0xecc0e88637103a 0xe043eb83af06a6 0x3b620c9c0770326) (w 0x9241be82190c5a 0x33040c947979d82 0x2de413b87970582 0x64e1d983af1cce)) (q (w 0x1e5e3c9807b1021 0xebc73388b90325 0x2bfc3168ba49397 0xbb417282df0432) (w 0x1c3c23349cb9396 0x10ac0e08225122e 0x25e45d78cc90a3e 0x1c3e3218aeb033a))) (q (q (w 0x36a42318aa10921 0x305c00482b90b42 0x118e2c082791cf2 0x2bac02b8beb1105) (w 0x383a2d0c27906fe 0x1c543e9488389da 0x244427688830efa 0x741038b950296)) (q (w 0x8c443980770382 0x118c2d080091bf2 0xcdc38785810b8a 0x5440ce837f1626) (w 0x17542f08aeb04f2 0x272c32086431746 0xeac0e882eb058a 0xbb41728219174e))))) (q (q (q (q (w 0x118e72987d68757 0x27322d0c1d1140d 0x240188109078a 0x14bc2d040318082) (w 0x1eac5e980308083 0x20740fd81bf02fe 0xef4231891103a2 0x244402086450bd2)) (q (w 0x744175881d172a 0xad415b8277174e 0xce41c0815113a6 0x8641d58e0705da) (w 0xadc15a8ecd05ca 0xb9410c83ab13a6 0x2334617403185da 0x2fa45e987d712ea))) (q (q (w 0x74440e820719c6 0xb0411880088083 0x67402081c102fe 0x251c19e81510c86) (w 0x1eac13b83b317ca 0x38c413c81391172 0x18ec4e58031075e 0x9bc75240319396)) (q (w 0x3a92018c9cb0062 0x85c4ad40418c92 0x19146c28bec8757 0x27c444544638426) (w 0x1904550862b09fe 0xa740cf818706fe 0xecc5d08f111d22 0x85c0fd8de3116e)))) (q (q (q (w 0x233c3eb419f8082 0x1f5c0f0879289ff 0xdfc18284ff0b43 0x2c1c748835302a2) (w 0x85c40e83b11e22 0x317a27fc19f0082 0x19f44538c630c6a 0x1e4c08a80790376)) (q (w 0x10440e83530fae 0x7440cf80310fc6 0x1e4a020c4ff040a 0x3852324c9110a9e) (w 0x281a38ac6d91222 0x14bc488871510c2 0xa741c1864502a2 0x1041d78b4b052e))) (q (q (w 0x67c27f81d1040a 0x24444c34041903a 0xbc4231852f17a6 0x74401883af1696) (w 0x1041b480410756 0x216a020c2170426 0x38c40e2419f972a 0x352c4ad41c59242)) (q (w 0x229c69842f18766 0x220433e82590757 0x18ea231c2230376 0x256c19e83351db2) (w 0xc6476c44ff8762 0x38a432147158c5a 0x2f4c430c63b0c32 0x220e48884ff03a2)))))) (q (q (q (q (q (w 0x23a2466c6190c75 0x7443e587d71106 0x1912441c91109fe 0x10f424885c91542) (w 0xdfc0e0846708d2 0x7f46f183811852 0x7445e9804110c2 0x220c27f80311222)) (q (w 0x233e23d879290c3 0x21ec2b548e983fa 0x136c37c871111d2 0x2f4c43083c5139a) (w 0x378c40e891103a2 0xa0a430c4ff1106 0x22f438984210846 0x2f4c0208861030e))) (q (q (w 0xc448884ff03a2 0x1ea2430c883103a 0x38e443047a98212 0x220c0fe819f103a) (w 0x244427f81d117a6 0x218671c881c833f 0xbe410c87150c75 0x220e0208353075e)) (q (w 0x11ac321852f0ad1 0x95461486070c32 0x86417c83af172e 0x104018863b0e2a) (w 0x220c1a786af113e 0x67c3f181d10446 0x13fc430803117a6 0x39ec614419f9056)))) (q (q (q (w 0x61c54b8b5089ff 0x136c1e28e948ad3 0xc141a686af0dfe 0x4e2430cc9d1852) (w 0x220e6148ba30c32 0x171c2d283c51bf5 0x220c31a8e311d06 0x92412a88611222)) (q (w 0x220e17b83af06a6 0x204a474c5c91d91 0x277c0a883811c52 0x25d6020891117a6) (w 0x10fc19c8a670a95 0x23a432286411d12 0x1f2c441897491d3 0xc40cf81d117a6))) (q (q (w 0x1f5c0fe8041103a 0x1d0c1d7497583fa 0x220c10c897505fa 0x20740fe8bd30f96) (w 0x220e0cf80410062 0x25d63c989e11049 0x1de455e80791c31 0x339c3eb89750f46)) (q (w 0xc440e82070fc6 0x20d45e9888303a2 0x29418b800892eb 0x2d540a882410702) (w 0x11cc48188110a2a 0x2af445086fb08d6 0x1e4c4128535092e 0x20743d58de30f82))))) (q (q (q (q (w 0x2f4c44181d1033e 0x90638a8975106a 0xce414085c90c81 0x9044e488bd0ad2) (w 0x104018871512ea 0xd4c12488608483 0x86417c85b3075e 0x104018881d0482)) (q (w 0x207471c8bd3033e 0x25b45af856a8483 0x227c2b5887b0df7 0x7443eb8de318e2) (w 0x9044888bd31106 0x17244da864090c3 0x61c4e48569143e 0x7144308ce7040e))) (q (q (w 0x220c020803109fe 0x15a60cf86350482 0x24443c380790ee9 0x7443f18287035e) (w 0x220c2b480310482 0x15a40d7820719ce 0x15aa120c0311106 0x355436c86790e22)) (q (w 0x339c4e487d7050f 0x251c0a88335103a 0x2f4c19e86430a5e 0xec44ad87431222) (w 0x1f322b4c0310482 0x2c3c6d84787933e 0x16dc0048097039a 0x9346f1817f1542)))) (q (q (q (w 0x171c321874305e2 0x251c02e83b318ea 0x256c56a8b93067a 0x1dc70b48618762) (w 0x16942048bcd0196 0x2d1c3f140cb82a2 0x28ea204c3b3058a 0x32c2cb800907b6)) (q (w 0xa1c0ba84090436 0x15a443087cb0f0e 0x67c40e8bd31222 0x1c5441a8259049a) (w 0x171c0a8874305e2 0x1741d9803118ea 0x14bc56a8b93128e 0xec44ad833d0c86))) (q (q (w 0x6e43eb40cb8482 0xac434f8669033f 0x177c47485cc8483 0xf5c5ae8240850f) (w 0xc04119818f17d2 0x86c55c82470432 0xebc16287e314ca 0xec40fd820503a2)) (q (w 0x32c01880411172 0xf6c5f4424182a2 0x20e47704247831e 0x169412388d107f2) (w 0x268c19b8e810bf6 0x18ec1438c2906fa 0x299417c82190e2a 0xec412081fb075e)))))))))) (q (q (q (q (q (q (w 0x32c01880411172 0xf8c2488464848f 0x16942f085c91092 0xa1e31d84ff1242) (w 0x172444787370fa5 0x35346d543e384b2 0x2d741f18b130ba6 0x2c42488467172a)) (q (w 0x5443f189790bc2 0x30a44668ba28813 0xa1c31a83e70812 0x2d741f142879222) (w 0x17241fc8469172a 0x2c40048b1301c6 0xa1c1de85e912f2 0x23440a887e31222))) (q (q (w 0xc041288d4b058a 0x265440a86428163 0x1431d83db11ae 0x185c31e8522850f) (w 0xdf42e482871db2 0x63c18082511a96 0x8140fd82410162 0x91c53283af03a2)) (q (w 0xc402088b90762 0x271432140b18196 0xdfc49085d30c32 0x352c0fd8a650162) (w 0x8141d78031048e 0x32c02088b90762 0x2e8c30c84fe8163 0xc402080b11852)))) (q (q (q (w 0x186459240b1848e 0x2a841e1418f81de 0x30a42e6851f087e 0x191432084cb031e) (w 0xc40208a650162 0x223c3eb40b18196 0x23a4619825916ba 0x2dfc26589d31a96)) (q (w 0x1f8c53286450c82 0x8140e883af058a 0x10445c83b103f6 0x712120c0cb0062) (w 0x167412085df0b8e 0x2c431085830b02 0x10445c83b1040a 0x2c60a880cb0062))) (q (q (w 0x193441f88510e79 0x9063268a3e838b 0x1e4a123c77d0fa6 0xe0c12c87e3038a) (w 0x3cbc08a8cda838b 0xe0c12c87e3038a 0x3b820e2c2c5048e 0x152c550812f098a)) (q (w 0x179463a82810006 0xc5c19b86411782 0x27dc40987150672 0xe0c1c081c505f2) (w 0x74410281fb0162 0x299445c83af0762 0x207401880410196 0x1dd40aa8d688083))))) (q (q (q (q (w 0x2c63ba8cf713be 0x1f8c4998e0d0f25 0x71616281150197 0x252a123c1091c79) (w 0x21041d883b31726 0x9646a08911120e 0xa1e31c882a8503 0x74403c804108c6)) (q (w 0xf8e4838d410502 0xebc204c2fd0f25 0x19f4453834d06a6 0xe0c1828151036e) (w 0xf8c0e8890706fe 0x244414082591a82 0xfe4011803e87c7 0x213c01fc4eb0296))) (q (q (w 0xcdc0ce85e5040e 0x8644098c391d02 0xebc17c82fd0c6e 0x241c1c1837f1696) (w 0x118e31b8e3087f3 0x207407f81af07f2 0xa0448883e3022a 0x35c21f1cd4104b2)) (q (w 0x1a8438482b10aae 0xf142c9872b0e52 0x2044111857509d6 0x894765882b098a) (w 0x2fbc41a8c390c72 0x204c31b83390a5e 0xb1417c82f30432 0x7f475d882f1222)))) (q (q (q (w 0x54402088bd06fe 0x9641c181bf0382 0x1f5c14089071a82 0x118c1d741bf87c6) (w 0x350412c8041037e 0x34e43d541bf920e 0x20d42ba882a8503 0x175431b86390b7e)) (q (w 0xab434c88690c82 0x88c14343e3858a 0xce40df882f07c6 0x42414087d687f3) (w 0x2074140c907022a 0xbcc10c833507f2 0x24921fcc90705f2 0x1dc31a832301d6))) (q (q (w 0x56c0ac895281d7 0x22b4381837b0722 0x317c07582af0d32 0x1fcc182821d0442) (w 0x32c3eb8c110f82 0x20bc15183b103a2 0x241c3558335064a 0xb1402081bf060a)) (q (w 0xbe4179821905fa 0x20ac31c83f9120e 0x6fc1fc86ab0446 0x32e48882c5060a) (w 0x3ae1de85e51895 0xcd418f8b891a1d 0x20ac5a9894e863f 0x136c2b983c50b4a)))))) (q (q (q (q (q (w 0x17543a486ff0b7e 0xd3430186ad0d5e 0x2f4c08482550492 0xd4c0fd87ab06d2) (w 0x2f0a191c907103a 0x9541b286071e4e 0x8140384391920e 0x8641b485e7193e)) (q (w 0x157404588110722 0x3bc07583230fae 0x1046e2831d000e 0xa8c18f8637103a) (w 0xecc0e88305037e 0x241c1d7833506a6 0x1c6488882f0196 0x32e2c887230b81))) (q (q (w 0xdea075c1d30209 0x1a84358866b198a 0x86431883c2820b 0x3a1a0e9c5e70bca) (w 0xf5456386070b06 0x179c0e982190b62 0xc764838d1f0c8a 0x16fc18fc5751069)) (q (w 0x191410c85d5158e 0xc8e48382f905e6 0x17542c886fd1dbd 0xc8c30386050b4e) (w 0x1a6434d88690e4a 0xc7441582230566 0xc8e408882f037e 0x20d42ba89bf0b7d)))) (q (q (q (w 0xacc34c88691566 0x20bc0df882b0446 0xe463eb879300f2 0x2c746b780f917b5) (w 0x284c2ae43f983a2 0x1043f9831107f2 0x191436b8639103a 0x25c41c8883514c2)) (q (w 0x1f5c3c980790646 0xe4431a8811120e 0x1e4c03c832312e2 0x21021c8c8110fae) (w 0x85c1098b4b1bca 0x118e0e9864487f3 0xe4448382fd1975 0x220403b8e2a898b))) (q (q (w 0x2aac3d581d10206 0x88c48389e5076a 0x29b412a82571056 0x12142f384c50432) (w 0xe4417e8cc31cb2 0x204448381bf0fae 0x10341e280ca84af 0xc8c03b846508ce)) (q (w 0x169c2ea882b0446 0x6fc30386051a3e 0x241c17c8811105e 0x3a5411780088197) (w 0x20941e284a512c6 0x16144ac8e3d1192 0x2f4c08487f31426 0x20d431c89590082))))) (q (q (q (q (w 0x1eac2c285b30c6a 0xc8e48382f90a06 0xbe42f58bbb075d 0x2acc41a4391920e) (w 0x1fca1c8c82f0722 0x20ac1c884a59852 0x11f424083c30646 0x1c415182130196)) (q (w 0x20d2065c2571022 0x199c10c82578c5a 0x191431385d50bce 0x1fcc417882b0c86) (w 0xa8c03880cb1dba 0x191424081d28647 0x32c4088323063a 0xec442088988197))) (q (q (w 0xf8a18ec90703f6 0xebc16287510c4e 0x88c2ba86a906a6 0x17ac0df86391056) (w 0x3c8c191c907105e 0xf8e66987c08723 0x4245e989051c7a 0x131648387ab103a)) (q (w 0x16c41ea82330b49 0x20044b883c316aa 0xe4426288250a7a 0xa8c30585830646) (w 0xc74065852f1022 0x21d4510834e8467 0x136438086a10d62 0x8643168af90926)))) (q (q (q (w 0x2f4c75082230212 0x18d431b882b103a 0x1eac4838071037e 0x39b43f94323863a) (w 0xc7419188350466 0x8ce48380710546 0x34fc18ec5a71985 0x41403c872b0f26)) (q (w 0x241c1888223129e 0x125c3848db68647 0x181a1c8c9fb0d7a 0x25c42d883d51d0e) (w 0x24c2262c53d11ae 0x14bc26288250722 0x10d462443918622 0x170c307861307de))) (q (q (w 0x1d6469f85930b7e 0x454088872b0e76 0x88c2ba8323020a 0x204418883911056) (w 0xc8e5308c28820b 0x182c2c181050fe6 0x20bc03881bf0546 0x41611987d70196)) (q (w 0xe4648386370081 0xec452781d10389 0x207410c8363075e 0xe4448386371d42) (w 0x38b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,3568508561318233475046334014597286735756050442),(10,1072094762045659914401258659854),(12,7261360160768925175141195976376392),(13,130868802688602808906743815),(15,900812294585450633),(19,1053944570272006171),(24,117660697714863),(31,4381532852081048213366829793575056),(32,14362878139),(53,8117346603139205382289),(55,774704908217745549),(56,128654873993263),(71,23575750664013640577925126),(73,72845861093901949281116299),(77,1040445877024596103),(88,460560848034365212621613031446),(90,927837191354318991),(91,117658348617879),(96,869282148988870797),(101,8892384606795745312815),(106,1085496716370075823),(109,4722776351119813894163),(117,47524241745527376853886844540404621326),(125,445706777042293249384404631691),(126,534854175943384603354314457224),(128,5903674262249538666630),(130,72846414464683567462596655),(131,7932820615057198162058),(148,188022327492633),(150,12618090910408166268998),(154,968361891486474385),(156,1090003066923983020),(157,3408064),(171,8043618172539943247899),(182,720663362091032723),(198,837756402579759239),(199,16443138203),(200,544759510605645776477924524178),(201,8965986917367074381976),(207,1288116356994252814),(208,1288114707659669518),(219,1288047087694594070),(220,1288047087694594062),(221,1288047087694561294),(222,1288046537603203086),(223,128651517878315),(226,601711705507186540209228488735),(233,1085497817089769640),(235,96718788228417968947847197),(242,869290946692645017),(262,66196437121191554804023440),(263,111234457636801836506128429),(264,222104838832168),(271,31131758528153741401669642),(274,134155050057884),(276,10847144907794660253719),(278,8892371099300633370793),(281,72846414464700061076537391),(282,313095504809186272934324138565507451306119),(286,108816532138533191454097478),(288,62125628456977),(291,34759975017706603835490329),(293,128104850071694),(299,16443154546),(306,32340684347767820887670790),(308,17531121683048928624328710),(313,8671005639326553186472),(320,101163727511575),(323,1761382),(336,2250764014361208225820),(363,11806492703663296086033),(376,8855306445776917561488),(385,71636566415978035972210832),(390,2596433188423626103368691254378534),(394,34456525938062699905761286),(398,1085481322602963049),(399,133048088453219),(401,8929309627841030537390),(408,576519582752784426),(417,891425031278863904390959751208),(430,12953264273),(431,4722659242686699274265),(435,134702590853272),(451,986391134678106271),(456,16308985985),(459,932341341543014539),(465,1072094762045709454547922075662),(467,1441187618913386528),(469,1896118258868994070),(477,220457719136328),(483,31737512876698645807292456),(488,12027736552154121953286),(489,8080642294766793973914),(491,1085481323139809415),(493,8560329705973458714759),(497,106113542856732),(498,72846340956976084891861126),(504,4722776342873476685853),(505,3874275667175044186156),(508,132504104575133),(511,8855414550312466382990),(514,131957033476264),(515,66800678634040638034854036),(516,132504104607760),(524,6774587278111916776881606179225670),(532,1053963823470985419),(533,995415378242396298),(534,599233709255209296722970951818),(536,576510785250131994),(542,113813212414094),(546,1067469673812541582),(547,435806883542358030672054009992),(548,132505983983792),(549,130302598029450),(552,4722848418062922276934),(553,1504246261309063182),(554,1504246261309030414),(555,1504245711217672206),(557,119860794843279),(561,132505916735656),(571,1855545174051389472),(572,508956790034489373),(575,579421832554398342737652990090),(579,132505379938449),(582,131955422773392),(583,117112015798416),(586,1892466),(594,1053940181017919546),(610,8892371099301573255375),(611,4722776328030002585614),(612,55616823422433217888854151),(614,869295894763380881),(619,12618036865563303231567),(620,1540279456911474710),(622,1540278906820018198),(625,7181459542),(634,26901403531150036876476422),(636,3283907800872843280408),(640,14564376728),(641,869291496448450713),(642,1612416766616289350),(644,7140235163120614554705016107163718),(648,1558296054712647754),(649,316940458708585247415208247322),(650,1558296054712647706),(651,1558296054712582170),(652,1558295504352788506),(654,9003105606939358675099),(658,8117553796212875042955),(664,213311497658440),(671,599234011486632664189098901639),(672,16175030477),(673,121510733349021),(678,14832853020),(679,106394327139754083635953681),(680,72543149938081232161833048),(681,1288061931101593622),(682,827014676889565655717609332750),(683,12765628834750780792858),(684,12765628834200420605963),(685,12322888959833724805134),(687,4722722284834474115089),(690,34155548816712912097910798),(691,986376289861714060),(693,1585337443753328672),(694,1585337443753263136),(695,1585337443484827680),(696,134706416681140),(716,8892380109248801398926),(717,8892267506061763010702),(720,10604380193),(730,1085497268005109960),(749,13429720619805338624043),(750,1761394),(772,1085495067505336493),(774,13651113095330943262802),(779,16443400372),(799,133606502260949),(804,12987588770973105184800),(805,3473536),(807,11806425149670160719904),(808,3394561233270834855965),(809,213856219643910),(810,8486466158039661658246),(811,216055242899462),(812,218254266155014),(813,213308745809960),(814,222652312666118),(815,224851335921670),(816,224853617901608),(817,3187027),(818,218256548134952),(820,3514655),(821,3547451),(822,113810124955694),(823,220455571390504),(824,3186959),(827,3514649),(828,3383583),(831,8633787858466026315806),(832,932333094467510411),(833,1504245711217238030),(834,129206173704365),(835,3539072),(836,3187043),(837,3187015),(838,4722848401019082522671),(839,162181455118376),(840,164380478373928),(841,6368939076971017257972522568499240),(843,896308694488260742),(846,576517380306714638),(848,3547439),(850,102816082534539),(851,3383607),(856,3547447),(859,3383611),(860,113810124980367),(861,1085497268072218825),(863,1058466323049865370),(865,106114617516185),(867,16443400371),(869,3394597262067920928800),(870,3547457),(871,1747430194349965352),(872,224306345467980),(873,3318087),(874,222656742391880),(875,130307833077937),(876,1288077324331507738),(877,15053119674932378468377),(878,27808651491856696322809878),(880,576509136654090271),(881,15052930516600733884422),(882,932333094467477639),(884,38689020784402751794970641),(885,132506587627693),(886,8486340030308973068315),(887,3514703),(889,111229292841234208018800720),(892,3383639),(893,871575679870109450539054596128),(895,3514711),(897,11585037196439035723823),(898,1819489987075645487),(899,8855085735304879267855),(900,3514715),(901,3431499767861029175324),(903,40546362808846269415491220849837744272),(905,542278793643060783018334748694),(907,38689574294820702671994959),(909,96718788228419618752167965),(912,3383655),(914,3449191),(915,3481959),(921,1080969473349263407),(931,3481969),(932,3481963),(933,986376289995956366),(935,1860050425496748082),(936,287236849531992808751834193962),(937,2973999),(944,1053962723153895571),(945,1040449725315760270),(946,4722659247634904252433),(947,8486488679886492393677),(948,195164521971718),(949,4722848418613416312911),(950,3383667),(951,1085496716705669265),(952,3440768),(953,1053937981860438159),(954,576478346570022926),(955,4362469401),(959,1053968763755814951),(968,79172488314896),(970,932351236409311377),(971,113259361591311),(972,783712107270357025),(976,85772108693537),(980,1080947480969535511),(983,837755298839748666),(985,105563586428961),(987,7505090787060779112545626662371378),(993,747772005199160331514836926478),(996,8043708259925788049435),(997,117658348617751),(1002,7018312956572696246439134701535258),(1004,1504246261309063238),(1005,7342448203917374521375),(1006,936862535503962271),(1007,11142315338119445266446),(1008,1085485721589465289),(1012,963872585039945786),(1026,7505090787060779112545627602010162),(1031,1035914785915191329),(1033,120958292951208),(1034,1103514963975757970),(1035,10551893411576533925905),(1037,1094495119666118810),(1041,8080642281020750913695),(1048,1080969475833340048),(1051,1504264403250921542),(1053,113813010628689),(1054,113813011112078),(1055,11142342353119804121105),(1056,132504104575136),(1057,6826110546776555733132),(1058,4722776342873476685846),(1059,10552519497145815408662),(1060,6420237140058287759494),(1061,12550594707),(1062,12550815771),(1063,119311441690777),(1065,8486484160886587252763),(1066,1085496717980688523),(1067,114363102224523),(1068,131955220512800),(1069,70374650413088),(1070,2892091),(1071,1080990364070625361),(1073,4722884455657577693222),(1074,8670956118424497488029),(1075,1094495670428688586),(1076,3416427),(1077,977397681265098894),(1078,116562259992721),(1079,3547423),(1080,4021867640762111950892),(1081,1058448728514674830),(1082,1360143715536330794),(1083,8634112159971199967296),(1084,11806425149669892284448),(1085,1080983767806247005),(1086,6899915548466227757198),(1087,70372502683670),(1090,4722852930459380867114),(1091,4722776342873476685838),(1092,11142315338119512449038),(1093,1094477525801844870),(1094,8043712770668483002454),(1096,1099006964422500490),(1097,132506923630800),(1098,7490080713748104462364),(1099,132506923581642),(1101,968361891486441614),(1102,932341340871843994),(1103,3514721),(1105,3481935),(1106,1508731716511252494),(1107,3449143),(1108,932356186829086879),(1109,1562812296643174426),(1110,3416379),(1111,2580767),(1112,102814874558598),(1113,87421711769734),(1114,1612345298024710191),(1115,120959232483488),(1116,106115288629401),(1117,120410416455834),(1118,120409073991839),(1119,3481903),(1120,576522881958805552),(1121,986375739971616902),(1122,120407194820742),(1123,2398292923257224110102),(1125,3449175),(1127,9664602193),(1128,963857192078991494),(1129,576517380373864462),(1130,106114617548960),(1131,14832853192),(1132,4722722293080878473238),(1133,932347937941610635),(1134,932341891634380959),(1135,213310893555784),(1136,788217906391629963),(1137,4219253743425422801911143379230742),(1138,842260551761551505),(1139,12550815883),(1140,71031882122726037018362012),(1141,986391133402873998),(1142,11409768506),(1143,455612715245090992391564951686),(1144,102815008776326),(1145,788217356300238987),(1146,842269348257251467),(1147,103371201069098900751310918),(1148,932341340804694166),(1149,132504104665263),(1150,1094504467595583658),(1151,986406526632845459),(1152,542281210535253142710180372494),(1153,3416411),(1155,1572993),(1156,62871780463815627174445190),(1157,990912328639283339),(1158,8486340029205837258813),(1159,599233709218279772077454524442),(1160,1966209),(1161,132505715417264),(1162,8892371093803075444872),(1163,131955691233424),(1164,986375739971674263),(1165,1040445877024571527),(1166,12416557208),(1167,96718788228417968880746513),(1168,133053457793194),(1169,3449203),(1171,132502963200105),(1172,986375740105891990),(1173,968376734893449369),(1174,8634062630277010899082),(1175,1089973926577258642),(1176,1892438),(1177,128655344123947),(1178,1035947767102824487),(1179,869296994677686418),(1180,105563720646689),(1181,968387732895285383),(1182,2176945508470663233542),(1183,118208171532426),(1184,34760602292582298973306927),(1185,113812742193233),(1186,6862972516324592582815),(1187,102816753819802),(1188,968380033428299918),(1190,2066260542078180442126),(1192,6383294111765882896523),(1193,1918659564040838266886),(1194,6862832853051513225232),(1195,3416435),(1196,835670),(1197,106114952986776),(1198,933974),(1199,117657945956491),(1200,87421711687819),(1202,114363102060679),(1203,8633913992245169733770),(1204,1035911480333361176),(1205,10201079865),(1206,1585329197147226129),(1207,129207314784410),(1208,132505379938511),(1209,1058466322915647686),(1211,932333094467453063),(1212,129207784136843),(1213,1058466322848465038),(1214,8892393606303452627088),(1215,8670987616130876784779),(1216,124807925784691),(1217,72543482209186732198461582),(1218,132506923581610),(1219,70374918914080),(1220,14764908653),(1221,1058448728581857422),(1222,1802357),(1223,134156593750236),(1224,1414193508939948058),(1225,96217938935951),(1226,120410617757896),(1227,8080642289266014240910),(1228,58336574331002635786829838),(1229,716156463526002822),(1230,8634062628074900676755),(1231,4722884447410435317786),(1232,7933045819780329840787),(1233,14765433011),(1234,990912328639144083),(1235,118207768879242),(1236,986406529786822795),(1237,8966054482357339373702),(1238,130303873360014),(1239,73148904475794366233428169),(1240,96218677321870),(1241,1035921382918176814),(1243,986406529787314318),(1244,788221204657979531),(1245,8633913992245169840270),(1246,5903674262249739993222),(1248,1859799),(1249,8634067138824709456076),(1251,186368428949510),(1252,120409074057375),(1255,106115221397657),(1256,132502963167313),(1258,10551803340134145040406),(1259,14630494237),(1260,114363102093451),(1261,788217356233130129),(1262,3247018815224197562390),(1263,576478346570055702),(1265,1657386792527921231),(1267,87421510402081),(1268,576493191252230170),(1269,869291496649785497),(1270,114363102478471),(1271,106114684551225),(1273,70372099932182),(1274,8486466158589753508040),(1275,132504104632497),(1276,129758143275051),(1277,94904624852840169098043423),(1278,12765561280205473407007),(1279,5866771765803017691274),(1280,96768768434215),(1281,1396163716999168031),(1282,70730204160225930347012234),(1283,70374918848544),(1284,132504104468633),(1285,12322934004626561294410),(1286,87971601760395),(1287,10551893412126692425745),(1288,981886983818403975),(1290,12953321521),(1291,12953321529),(1292,114361021366381),(1293,8486466158589753491595),(1294,579425459774628592790428836040),(1295,14698586266),(1296,12952477745),(1297,1504264403250921486),(1298,792729753094414482),(1299,70729023428980979902242951),(1300,8892389113699881304268),(1301,3911169165215450349574),(1302,968361891486376071),(1303,1058466873409667279),(1304,986375739971551366),(1305,30830486416546749686562822),(1306,120960976511003),(1307,8892389113700082729166),(1308,16175161437),(1309,14832697501),(1310,1085497268071800977),(1312,175934746591292),(1313,8117436675131887034520),(1314,132504104468625),(1315,111838699712602522761609266),(1316,132506990485703),(1317,132506990485680),(1318,1085495067505336465),(1320,8892398117600668303566),(1321,1504253408134668358),(1322,123624987840968476690931730),(1323,130305953980587),(1324,116008611299462),(1325,16175161564),(1326,1630361895557636173),(1327,198465338834984),(1329,1058466873409265803),(1330,106114416091289),(1332,120409074057373),(1333,132506990739537),(1335,8892371088854870253727),(1336,129205167038618),(1337,599233709292125307270466224332),(1338,87971601793039),(1339,1666452816124461106),(1340,12618090908207934595091),(1341,15772385453),(1342,1094495670428213395),(1343,106115221422129),(1344,576524531696156754),(1345,8892393620597372199057),(1346,15839404232),(1347,195166803951656),(1348,932332544577454225),(1349,932333094467485841),(1350,12027736546106740891654),(1351,8670987639222433071242),(1352,113809252556943),(1353,1085496717511106767),(1354,569517707961641409315949715604),(1355,120410080764051),(1356,846849518089030855946956030024),(1357,8929305125893824938171),(1358,129757137756339),(1359,8855473062466562695215),(1360,121510666248348),(1361,106114416058513),(1362,8929309628393403662510),(1363,1288077324331507726),(1364,788217906391629969),(1365,106115221397649),(1366,1085473623807074457),(1367,932353985255563403),(1368,106114684543133),(1370,1040445326933483655),(1371,8080642292017880490119),(1373,1090003066923942060),(1374,12618090910408166268950),(1375,5903674262249538740366),(1376,1585329197416046624),(1377,1094477524124123270),(1379,16309256373),(1380,16309387445),(1381,1634850650502807566),(1382,576493741612023834),(1383,103371643763920228542201935),(1384,134703127896224),(1385,134156526633137),(1386,15839207605),(1387,120410953392282),(1388,9664208929),(1389,8892118861434395500689),(1390,869290946491195534),(1391,1085481323206942862),(1392,1842004685268148230),(1393,1747432393037717551),(1394,14942272553111431372815),(1395,120409073991837),(1396,1040428282691068039),(1397,129205167055002),(1398,932356186829086859),(1399,1035924132972314758),(1400,1058466873409659027),(1401,8633913992795529773222),(1402,1085463728604979342),(1403,936862535235526815),(1404,9003065076741266096306),(1405,8634058125027579117706),(1406,35738087718941),(1407,133603213615274),(1408,8670987648019868237962),(1409,106114214731921),(1410,106115020095641),(1411,106114483224721),(1412,133603213394067),(1413,932341891634348177),(1414,13356040359),(1415,109411608748178),(1416,188022327394329),(1417,12550750355),(1418,10551947454772330766350),(1419,8523382166934332252302),(1420,8523382166934332694682),(1421,96218677100583),(1422,86871888756769),(1423,968388282986668167),(1424,120410617741466),(1425,1085481323207401670),(1426,134706416214162),(1427,102815075917978),(1428,132506587619501),(1429,1950085030084952078),(1430,98416425255046),(1431,986402131404865678),(1432,70730646787495461475434630),(1433,3874275662227241861164),(1434,102816082509963),(1435,8080642289268698595479),(1436,72844237739893265418879118),(1437,968376734960574611),(1438,986376289995833483),(1439,8855274904080005603375),(1440,15385575412619813773371),(1441,8855432564711244300430),(1442,576524531696025650),(1443,576487143736950822),(1444,1396179110363332646),(1446,120410080518298),(1447,120410080534685),(1448,8929210537655118545042),(1450,1040445877024710791),(1451,1053963823470960778),(1452,1049465171377447046),(1453,1035947225669755014),(1454,927828394320977935),(1456,111225898279992691517685777),(1457,130304208887976),(1458,1540279456911474719),(1459,106115020071065),(1460,8855274911783164182555),(1461,1080994218401956011),(1462,7600923336362504347663),(1463,164378196393990),(1464,106114953126063),(1465,788217906391597191),(1466,788217906391621767),(1467,986376289995923603),(1469,133055739748507),(1470,16242270381),(1471,16242278580),(1472,842260551761551502),(1473,101716571013289),(1474,87421443252359),(1475,792729753027223687),(1476,133053457834157),(1477,65289410570967669760229511),(1478,129207784399021),(1479,788217356300263559),(1480,102816082665626),(1482,131955220938833),(1483,16175161520),(1484,224308023312483),(1485,968361891486474387),(1486,1053944578930204827),(1487,968370137823658119),(1489,134156526633132),(1491,8855306452925152616608),(1492,55617118610871343442477204),(1493,71032730812578761746538634),(1494,752189109372567687),(1495,1058470170803527855),(1496,9003105611336935686322),(1497,65894390201300223350005895),(1498,96217066512527),(1499,96768768532615),(1500,12322888959833657434129),(1502,4722848418062922276878),(1503,576496490189815840),(1504,16376537323),(1506,132505916735669),(1507,1085469777194246313),(1508,13355929156955920621615),(1509,31133049948876930831212558),(1510,131957033410728),(1511,65894390138245978464043143),(1512,10201276503),(1513,14362542169),(1514,963883580156223566),(1515,106115221545133),(1516,8966171582545995710611),(1518,127004197142558),(1519,8634058125027780444298),(1520,102816485163155),(1521,842269347921715334),(1522,599233709697809545758934163608),(1523,65288783476248604570755208),(1524,132505849626805),(1527,128657693171867),(1528,106114617442449),(1529,66194370797584786510839830),(1530,13208386729564038815782),(1531,1058466322848104590),(1532,65894057930196373654405152),(1533,8744810635517526139046),(1534,130305752514731),(1535,13208337187767973437487),(1536,96768767614991),(1537,132506923434160),(1538,4746653365566915461945481910894726),(1539,70730646913613844503167147),(1540,864776894657339417),(1541,720663362090942603),(1542,936862535235526801),(1543,8707921672960638042284),(1544,106115221414045),(1545,869289297358094489),(1546,1085481323139948679),(1547,932341341542989970),(1548,113811198722191),(1549,12953518113),(1550,1058466322848489614),(1551,8671005660219421343883),(1552,986402128183541899),(1553,104576031409769848825667615),(1554,13355924648408021327914),(1555,129205167063215),(1556,1053945129088696492),(1557,16175038637),(1558,8043694749677467713692),(1560,120410080764061),(1561,1085484072322023622),(1562,8671010148973494280327),(1563,131957100322997),(1564,133055068397723),(1565,837753103238774817),(1566,8855148803289835233310),(1567,120410617364555),(1568,8080516174183870578843),(1570,1396179110363332630),(1571,1035941169227751463),(1574,1085494517749588141),(1575,7637861857213501554830),(1576,4132543599405718667321),(1577,1396217599444803643),(1578,4722848401019082498074),(1579,579425458483167335003517681831),(1580,4219216619733198971018831429992583),(1581,24181431311148993462222862),(1582,1630433370859986986),(1583,15435423783),(1584,1085495067438088337),(1585,1396163716999069727),(1586,6125438744705404038538038238920710),(1587,106114684543121),(1588,986376289995956359),(1589,87421711753363),(1590,1396163717200396307),(1591,1819518574713471015),(1592,3506304),(1593,1085496718383546575),(1595,747786514375157155654841786382),(1596,73148904475788867601285264),(1597,932341891634372743),(1598,1058466321506099357),(1599,3383424),(1600,102815075917981),(1601,747805852612901954708832616486),(1602,1058470171944280203),(1603,102816485187731),(1604,1094477525533565062),(1605,1914089222441812010),(1606,70729798237268071574225031),(1607,1751932692720738310),(1608,132503232192687),(1609,869296444989079705),(1610,106114617417881),(1611,869292046606901401),(1612,213857092165642),(1613,1085473625216540847),(1616,1085495067773886640),(1617,292766414593589277),(1618,747788327911460538984306098190),(1619,35738154827808),(1620,13726043985930529177650),(1621,3408000),(1622,576493741612089370),(1623,576496490458316832),(1624,576523978249035802),(1625,8670987648569691291822),(1626,14314948153214964662301),(1627,14765465781),(1628,88521356574736),(1630,16175169712),(1631,576510785451458589),(1633,1085495067438227601),(1634,767614100101202774585883484187),(1635,2914878330060702744607),(1637,117581244339748101828427814),(1638,1010267275124060900622499700743),(1639,123324084709278958997635122),(1640,916110389599664463393199587368),(1642,1823983689688825871),(1643,117276946628805965713367078),(1644,981868287690530839),(1646,1058470171944542347),(1647,1085497268072161425),(1648,1639371844329496620),(1650,4722884455657577725994),(1652,6493907013966452818001),(1653,932341891634348167),(1654,96768164479022),(1655,3288653839),(1656,13208332681419566997551),(1657,1318502714461654151848058628947974),(1658,932341341542989959),(1660,16106790929),(1661,11584825526706189361181),(1662,1035945575932190859),(1663,12886147129),(1664,86871619854359),(1665,10551893420373096783894),(1666,508942496047685664),(1667,38689020838453094954303519),(1668,132505379864733),(1670,576510785921212441),(1672,96719378807960052785602592),(1673,747778050492341194612722188326),(1674,995410430440046736),(1675,8043622682736775626895),(1676,277331515976455218006417620998),(1677,224306613780509),(1678,981902372550991895),(1679,1085494517749522601),(1680,134702188298408),(1681,85771571175457),(1682,133603213615258),(1683,1842007985548001320),(1684,15839486109),(1685,927847086824210465),(1686,13651108582384393183291),(1687,1824007880823758854),(1689,105563720744993),(1690,981890282352779328),(1691,8633913992243559088167),(1693,98967926169768),(1694,837755296490463263),(1695,13208386729564038815791),(1696,128655343083563),(1697,981871590654828571),(1698,134156526633141),(1699,837748699420696607),(1700,8855491099955487432747),(1701,1080963428250927248),(1703,133606770819253),(1704,105563720712225),(1705,86871619674145),(1706,86871888822305),(1707,1085496718316282025),(1708,8855473096552094556231),(1709,62128313196576),(1710,102260688543771),(1711,119859249930267),(1712,129753177890971),(1713,13825605713),(1714,12987435648588190548000),(1715,106114483216529),(1717,16106790991),(1718,12987588805060381605920),(1719,86871620321313),(1721,113259361722383),(1722,1080949682677350433),(1723,788217906391654539),(1724,8892389113697733558444),(1725,869287097596584081),(1726,708167595791243854139286085654),(1727,981886983817895994),(1728,14905478146905801613352),(1729,1085494517749383337),(1730,8855504605810728960144),(1731,869295894964707481),(1732,986374640459923590),(1733,986376289995858059),(1734,932332544376094859),(1735,1094477525533655194),(1736,12322934004626561294350),(1737,864770297587572761),(1738,864793393237540897),(1739,8671005660219421368459),(1740,105563317993505),(1741,927847086958428193),(1742,120410617389210),(1743,1035933478015516705),(1744,7084391984306607669281),(1745,869293695672983697),(1746,109412029908202684592807978),(1747,7342742365850772844723108072390698),(1750,8486371564852415193233),(1751,1035941726299480203),(1753,932332544376094855),(1754,968387730009702535),(1756,1053947876525031457),(1757,981890282486972449),(1758,927847086018904097),(1759,981890281547448353),(1760,1053921484755968033),(1761,716152614832693382),(1763,1035907085978050593),(1764,1080983771161509969),(1765,105563317223446),(1766,1085494517279613073),(1767,64987289796530653948436616),(1768,132506923376816),(1769,981890282352754721),(1770,96718788444595699669467183),(1771,869290945954381857),(1772,106114617417873),(1773,11806600824690579996704),(1774,8892199926227621052449),(1775,1035907082286850064),(1776,100954161428869262558674958),(1777,106115422740637),(1779,7932942221043364503687),(1780,869291496448434329),(1781,842269349062525062),(1782,792338148881836467957459779616),(1783,1080990361922691111),(1784,12886196257),(1785,1099010266178789528),(1786,132506923614408),(1787,96768432914478),(1788,1058448728514551943),(1790,3283912300070531317766),(1791,12618036865013211848735),(1792,1035924683063902376),(1793,71032730812568315580629148),(1794,968361891486351498),(1796,842260551828660366),(1797,1085494517682487497),(1800,11142090152090762821673),(1801,106113409425553),(1802,2351232),(1803,576477796478664718),(1805,4722848400468722704410),(1806,869282149592932502),(1807,1292580925569548319),(1808,846816881224440323224990384150),(1809,105563585519647),(1810,128650578813027),(1811,132503030800430),(1814,70730646913613845308473515),(1815,128656887840945),(1816,133053457834154),(1817,792727003308638254),(1818,93469629595694),(1819,864774697177841687),(1820,10201260055),(1821,1414190210337841178),(1822,34759975017706603835490326),(1823,1396179110363185174),(1824,85768014127131),(1825,10551749296938616569873),(1826,12765664863547799822362),(1827,103367400792108542871592982),(1828,132506923442376),(1829,12416622685),(1830,576522881690370096),(1831,111225898279994890541080593),(1832,1932092074401251350),(1833,576508583206969370),(1834,508942495779250208),(1835,10551893420373029634070),(1836,1085497266461343889),(1837,1085496715766096047),(1838,62870636662092568835793031),(1839,869293695673041041),(1840,58336906516566133531943047),(1841,3506368),(1842,106114214764697),(1843,106115422871725),(1844,72846304045474638944657577),(1845,8855419042361449373723),(1847,133055068405939),(1848,1585329197415661585),(1849,792352656434416219274722344992),(1850,1585329197147611168),(1851,1558295503815794717),(1852,1040445325121503367),(1854,8929305098402343018667),(1855,8634058125027579355278),(1856,129754922918058),(1858,1085496715363393711),(1861,936862535235395729),(1862,1085473625216508057),(1863,104576326629737570555781146),(1864,106114953076896),(1865,132506923491498),(1866,1053969871657287846),(1867,1085463728806281351),(1868,4722830402015615115286),(1869,8966135548799899549850),(1870,129205166882955),(1871,134706483388570),(1872,16308871297),(1873,16174653555),(1875,102815948423283),(1876,576523978181787674),(1877,11142342363015744405542),(1878,846853145309220564801958363154),(1879,195614173428572802231862288399),(1880,1103488023457530016),(1881,65289410679054060817121415),(1882,132506923434153),(1883,51684530623402246461054990),(1884,1058448728514699406),(1886,106114885968032),(1887,1062978719843836079),(1889,869295894897623185),(1890,932341340871843987),(1891,70730204160208885702017159),(1894,594273787889433070812320284814),(1895,72544183090809514660061227),(1896,8080619765770252140577),(1897,986376289995923601),(1898,1067481769178652810),(1899,66194592298163197122363531),(1901,71947061702564464526714112396490956829),(1905,869290946961055897),(1906,576511335140155409),(1907,8892375595203612434608),(1908,576478346570055694),(1909,131955220480032),(1910,8855364983772758269967),(1911,70730204196259672953536647),(1912,869294244489199649),(1913,4746653365566915461945483857084550),(1914,1035914782559625239),(1915,55497418989722276008234279252146061382),(1916,6774587279018832520536411041497158),(1917,83021718290482),(1918,4665464283660609374090963609321486),(1919,34155954825249611701411857),(1920,70730646931628243079741599),(1921,8043645156747601379360),(1922,129756802220212),(1923,12322906976431257542670),(1924,7969808679346279465096),(1925,981890282084319289),(1926,1085496718316134569),(1927,111225898279994890608189487),(1929,4722830397065933479947),(1930,1612345298024603689),(1931,16309199005),(1932,8634112156672665083962),(1933,11142315362309506465839),(1934,129207046324394),(1935,1010262439420710375717817466898),(1936,14905446625006609326090),(1937,15436791923),(1938,986393881175244833),(1940,132506923630792),(1941,4722659242686095286289),(1942,8634058125024424968327),(1943,8855148803294063091727),(1944,1080950779504238625),(1945,1058466322848080019),(1946,716158662482206859),(1947,968380033428308121),(1948,869282149794168971),(1949,968380033428332691)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568399,get4 s2568399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac443a8a2118c5 0x124c26c87010d42 0x2f4c316822315f2 0x864415881d0f96) (w 0x3a8431a8637038a 0x1f5c03881bf0546 0x41441a89070466 0x95425f8ca0820b)) (q (w 0xbe431e83af15f2 0x12fc57c41c5920e 0x71430289710996 0x241c17c86370c6a) (w 0x241c17c8cbc838b 0x2f4c12388248467 0x20ac31c84c5103a 0xd943f989410f56))) (q (q (w 0x17541d78c2906a6 0xbe4109882f0466 0x7142c18835120e 0x1c440880cb020a) (w 0x9241d740cb8546 0x7163058b7e820b 0x1f43eb8c670f25 0x156a123c9070116)) (q (w 0x18dc40e8bff13a2 0x1a6c34f87250dde 0x32c0df82470566 0x10d6483822305f2) (w 0x10d621a86351055 0x3a52262cacb0b81 0x14aa082c907020a 0x1f5c26081030342)))) (q (q (q (w 0x319c321886f0f56 0x123c29e86f11606 0x11341e28ee708aa 0x16fa0d0c90705f2) (w 0x88c2ba82b30ea6 0x104c0d088248983 0x41423584c5081a 0x130441585b31b06)) (q (w 0x175421a8835048e 0x32c0df82f90466 0x74a082c907105e 0x25320d0ca8511ae) (w 0xebc3f983530622 0x3a5431c821b0082 0x6841fb84c11056 0x11ac2628413104a))) (q (q (w 0x241c41780cb037e 0x22942ad4233820a 0x207431a882b0446 0x1b5c11988350c6e) (w 0x8ce06581bf08d6 0x86c1408e3f0fe5 0x18e42d2881d0082 0x20d42c184c11056)) (q (w 0x1a6c56a862d114e 0xb1417982af0432 0xfdc1198641197a 0x131420988250342) (w 0x20bc06581bf08d6 0x6842008105120e 0x11ac2628413104a 0x41441780cb037e))))) (q (q (q (q (w 0x2f4c1b182808343 0x189424984d709ba 0x169c30482190c5a 0x18dc40e83c917fe) (w 0x20d434d88cb0e4a 0x20ac11184c10566 0x32c03881bf0afe 0x6844838105105e)) (q (w 0xd8c07587d68467 0x3b40598341039e 0x2d44002800701ce 0x15141bd81510a5a) (w 0x29cc41a83110c7a 0x209402086350fe6 0x170420684130c72 0x1a7c45688690cd2))) (q (q (w 0x86416282af0d32 0x1aec2d88607149a 0xa8c1de83bf189a 0x32c2268071037e) (w 0x6844838105105e 0x125c28840e78466 0x18e40e9881d0a5e 0x1c2415782c50c0a)) (q (w 0x170439d87390d42 0x235c23140eb8826 0x32c0df80eb104a 0x8cc0738105105e) (w 0x39e11984950342 0x241c03e8409048d 0x144424b893081d7 0x104c41a86450a5e)))) (q (q (q (w 0x1aec5648be9104a 0x241c1798219105e 0x30a43a887f28343 0x20ac2ba86410c4e) (w 0x20bc03882a30342 0xb1415786991206 0x8645648835037e 0x3ac07385d505e6)) (q (w 0x68648381050196 0x189c30783110949 0x11ac62d85bb0c82 0x255c56488350342) (w 0xbcc15782190d32 0x1c40df82a3058a 0x3ac07385d5105e 0x32f448380cb020a))) (q (q (w 0x32c07580e70baa 0x32e49e837480e3 0x3342038c0711221 0xc2c1bb40e79246) (w 0x103475b4105871e 0x1020d0c5cd0b9e 0x74e48381bf8c72 0x225a119c52f1681)) (q (w 0x3ca41e1843f0b2a 0x177c3228bc10996 0x114a123c0711222 0x1a8445182af13f2) (w 0x11ac16287590eaa 0x31cc40880eb0d76 0x191426582470b62 0x1c45e085df172e)))))) (q (q (q (q (q (w 0x74c3f942819222 0x2f04313860f0622 0xbcc10c8ac9106a 0x177c4838d57172e) (w 0x74e140891100e2 0x3ac0e985730341 0x1aec639846b1022 0xb1426582470b62)) (q (w 0x177c3228b971782 0x2092075c91100e2 0x240c0a8851f0a2e 0x348460786990702) (w 0xb1417982f910ea 0x19145cb8bc10a5e 0x20ac2ef89070546 0x10344c2825901d6))) (q (q (w 0x6860388911112e 0x16045cb8ac913ed 0x24442ef80eb0342 0x32f2038c90700e2) (w 0x1c43f1891105da 0x38f441a40eb920e 0x2f4c5d881090fe6 0x1eac483881d0082)) (q (w 0x235c25f88250c72 0xbb41a98b970786 0x23ec19e8c9b0bca 0x241c2f382191d1a) (w 0x3ac48880710fc6 0x40c36e87f28343 0x2ac40ce87d70702 0x7444128aa10826)))) (q (q (q (w 0xbb45cb882f0766 0x241c74687ab1936 0x14bc48880710fc6 0x24b44af88f283a7) (w 0x289c46289dd0926 0x1fcc5fd81090622 0x272440e8bd3106a 0x151410386390c6a)) (q (w 0x181c240881103a6 0xecc0d08dcd0b62 0x23ec1a982ed172e 0x86474687ab1936) (w 0x1f8c48380eb0bce 0xcf4321891100e2 0x3ac2f3821911f6 0x244403887e3120e))) (q (q (w 0x1f8c62b8bfa8343 0xbc27541d380e2 0x241c1768237176e 0x67a123c0710fc6) (w 0x91c59c80770382 0x15d42df873b10de 0x5445bd819d0892 0xe441c08643106a)) (q (w 0x380412c81d30062 0x3a3419e81a11056 0x74447d82191936 0xbb45cb882f0766) (w 0x175403887e3120e 0x67e48880eb0bce 0x6760ce81c1040d 0x13ac1f2845d091d))))) (q (q (q (q (w 0xe04002884b1cde 0x23ec224819d125e 0x181c06283910062 0x1c43f182ed0766) (w 0x22c41034031920e 0xc140578ceb0702 0x189c319860f091e 0x1cd449180310c86)) (q (w 0x31441585750b7e 0x96443e883517ca 0x2e0c12483910c0e 0x8545e386c304aa) (w 0x20bc07585d5033e 0xbb447d83b3172e 0x241c03887e31222 0x1c630a88348063))) (q (q (w 0x3bfa075c18511c1 0xc470a419d88ea 0x18dc18f8330833f 0x20ac12c8279105e) (w 0xf7c0568469081a 0x30e427541a18062 0x2dc457f837f07fe 0x2b451282ed05d6)) (q (w 0x141ef8cf50056 0x1b244278dda83a7 0x31fc3eb8e2309d6 0x2bec0c3817d0a42) (w 0xf7c234843d0006 0x81e0188803015a 0x17542fe88c11065 0x27040e982071d7e)))) (q (q (q (w 0x33d4512802b058a 0x119c23580050342 0x68601883df015a 0x31c2e7829d0605) (w 0x25dc4d88bcf1382 0x25ec0cb88dd127e 0x2b423380050006 0x262430741d387be)) (q (w 0x192c49187490b7a 0xc442ba80310ee2 0x20bc5f78637106a 0x2b4234840d1056) (w 0x25da103c7f307be 0x65c5fe893f1ac2 0x81c4bd81d31422 0x2b423480050006))) (q (q (w 0x20ca0cbc1a107be 0x237c176858d0b52 0xb0425c8803078a 0x183c30981d715f6) (w 0xd241a3807719de 0x15d441289df098e 0x1b243b889230e4a 0x686018882f18fe)) (q (w 0x388c0ea8bf10f25 0x6820e9c7c103a2 0x2bec1e288630436 0x277c2638c9900ee) (w 0xcc4208841503a6 0x20bc31b88350aea 0x20ac0a8825904f2 0x5d43e088f10fae))))))) (q (q (q (q (q (q (w 0x36bc0048189104a 0x2bba0d0c0310c72 0x31c433481b900ee 0x5fc3eb800502a2) (w 0x1f020e9c0310b0a 0x1f5c0e981d583b2 0x20720e9c17502fe 0x74c41586391ca6)) (q (w 0x5fc0ba87d703aa 0x1b620e9c03102a2 0x20740ea819f833e 0x2431c87d702f2) (w 0x75e0a88e7911e2 0x45436c83ab0cf9 0x65c40e821b02a2 0x75c6d7800919ea))) (q (q (w 0x81e018868683af 0xc141a882478d62 0x74c60b821b06fe 0x2c4c00441d38706) (w 0x26c41cb80ad0503 0x75e58981d6853b 0x200c17cc2eb0f25 0x5143d58d5303b6)) (q (w 0x1a94004802b0042 0xcdc0eb81d103aa 0x289414e8219066a 0xe0c1bf8c17035e) (w 0x77c0eb41d59626 0x399c17088030f26 0x2c4c1c18a2503aa 0xb5c665865a83ab)))) (q (q (q (w 0x1b343908393072a 0x134438c87110d96 0x144c2b6849709aa 0x1eac0fd88030a6a) (w 0x7443c981d30212 0x16e4206846b018e 0x86c415881d12ee 0x2bec2348467104a)) (q (w 0x65c015802f0f82 0x5c40c382c31cf2 0x1f5c60c88f10306 0x54451282c503aa) (w 0x74e0188b130706 0xc44178bbd1049 0x75e08a895c83ab 0x1eac4378103102d))) (q (q (w 0x10145b0814b0e9a 0x76e01885a71066 0x76c2d289c10081 0x74c4088bc11062) (w 0x1e4c6fc8c27058a 0x248419b82151c62 0x18d459282790c6a 0x3a1464841db8fae)) (q (w 0x23a45d3429d984e 0x2ebc5d5883102fa 0xb8613c85811242 0x2dc440181df0abd) (w 0x54414e82e10632 0x1f5c5758c271022 0xc413c81d30f26 0x264014801d03b6))))) (q (q (q (q (w 0x309c00482b90152 0x76575805701de 0xdfa014c0a911e1 0x286200ec279003a) (w 0x754442846b08ea 0x24b4018882f104a 0x964408838101e6 0x2bc0148077056e)) (q (w 0x28c0548009003a 0xe1a0edc09d0f26 0x75214ec92d01e6 0x76c14e82b988e6) (w 0x2bc408802900ee 0x28c0548009003a 0x1d82014c09d0f26 0x28d450741db803a))) (q (q (w 0x14bc45186690d06 0x11cc503864b18e2 0x20443eb80770062 0x76c5da85a10f26) (w 0x1dc15c41db8052 0xa760ed801d1022 0x74417783b31be1 0xa403b81d51ad6)) (q (w 0x1e4c00e81db1022 0x12dc4c342b9853a 0x194c29888df0ed6 0x115c0dc801702ca) (w 0x11bc23688a30cd2 0x7543258c710eea 0x104c01487d700ee 0x7441781db104a)))) (q (q (q (w 0x1e4c5da80d31022 0x5e01882b9053a 0xc43eb85a10ee9 0xc44268e1681a7) (w 0x207418d87d7022a 0x2401480770c6e 0x75600b80a7015a 0x45440e81a10701)) (q (w 0x74c01487d7015a 0x77c40141db802e 0x143c3e081b91bd2 0x184c2968825162a) (w 0x8640ed830501e6 0x248c334840d17c2 0x1eac3b88c710662 0x18e441581030aea))) (q (q (w 0x1dc08a881d0342 0x96401487d7105e 0x1e4c0e982b704de 0x29c05680090142) (w 0x740ea8835002e 0x5c05080d30062 0x3ba200ec0770052 0x3752069c0310116)) (q (w 0xc472641a18062 0x100c00f814883ab 0x7e10a8be701ee 0x8fc18883550d25) (w 0x108c2a185248293 0x77e0188efa83b7 0x3aa418882ab13e5 0x1f4623429d8062)))))) (q (q (q (q (q (w 0x1c1c40642b99bbe 0xc2e47e883485c3 0x7f4408808b0fad 0x129c41a431b9ae6) (w 0xc6618c8834863f 0x20d21a0c62f1069 0x15f441a43878c4a 0xe5630586328723)) (q (w 0x160a1cbc88b1069 0x186c41a43ab8c16 0xfde30f883487cb 0xc821d4c0310751) (w 0x182c25843218c16 0x100e018856e87ff 0x20d2202c0310ad5 0x128c41a44098c56))) (q (q (w 0x10d630584ae8823 0x20d222bc60b0965 0x188c41a445d8956 0x11d630e883488c7) (w 0x17ca251c0310bed 0xc42fa44a58062 0x12ae018856c894f 0xe92257c6191069)) (q (w 0xc42fc43a58062 0x12ce01887748963 0x1602260c60b1029 0xc44c344c58c16) (w 0x136e018887e898f 0x31fa27fc0310dc1 0xc43b8450f8062 0x14960188caa8a27)))) (q (q (q (w 0x192a295c03118e1 0xc43b5455d8062 0x15a601889e88abf 0x277a2b5c63f1069) (w 0x182c4d7456d8062 0x15f653e88348adf 0x20d22c0c03110b5 0x182c2b845839036)) (q (w 0x165e3058b7a8ae3 0x218a28ec51d1069 0x2c2441a45b38062 0x171e305892e8b77) (w 0x2a022e6c60b16f9 0xc45b045e58062 0x17d60188a068be7 0x30e22fbc60b1575))) (q (q (w 0xc465645f98c16 0x17f6018868c8bf7 0x83a301c031197d 0xc4672420f8062) (w 0x18560188b468c13 0x247a30cc0311a0d 0xc4469461b8062 0x187e01888d88c3b)) (q (w 0x2b32218c0310861 0xc416b46218062 0x153e018854e85af 0x35b2311c0311ac9) (w 0xc468646258062 0x18b630589208c57 0x1542317c0311961 0xc43b245518062))))) (q (q (q (q (w 0x18ce3058aa48c63 0x1c4a31ac0311089 0x182c29f46378062 0x18ee01886e88a7f) (w 0x376a31fc0310d39 0x219c41a464b8062 0x199e0188dec8c9b 0x20d2343cd8f1069)) (q (w 0xc400a468d9586 0x1a4e018899e802b 0x38c2216c60b0859 0xc45df46998c16) (w 0xe8e01883a28d37 0x2c9234ec03118ed 0xc4754469f8c16 0x1aa6018871a8d4b))) (q (q (w 0x32355c0311a21 0x182c5c4400d8062 0x1b0e74f88348d5b 0x3a62365cbd91069) (w 0xc419846dd8062 0x1b864d588348663 0x1f52374c0311ce5 0xc41f846f18c16)) (q (w 0x1bf63058e7c87e3 0x2fca380c0310e2d 0x182c54d47078062 0x1c560188e168e27) (w 0x3b6a38bc60b0f6d 0x182c40247198062 0x1c860188b448e37 0x2d42391ce9b1069)))) (q (q (q (w 0xc45fc47298c16 0x1cd6305890e8e57 0x20d239bcc891069 0xc46574739958e) (w 0x1cf60188e4e8e77 0x221a3a1c0311c35 0xc4379474d8062 0x1d460188f128de7)) (q (w 0xd7a3a9cf171069 0xc4795435f8062 0x1d6669288348eab 0x3b923b0c03118a9) (w 0x182c63c47658062 0x1b6e01886da8ed7 0x26623b8c0311e1d 0xc447147758062))) (q (q (w 0x1ede01889008f0f 0xc3206dc03101b5 0xc4228430d8062 0x1426018850888a3) (w 0x20d209cc60b0271 0x182c38741938326 0x1bee01886fa8e1f 0x20d2018c0310161)) (q (w 0x182c19140b19592 0x182e6a788348647 0x8442d6828f10e9 0x10ec1fa86d50e5e) (w 0x1d1c45f87710962 0xa2c1d3443b85a2 0xd1432d838b06e6 0x19ac366835906aa)))))))) (q (q (q (q (q (q (q (w 0xdce0f78d92868b 0x35da2d6c0a9179d 0x155c40847d583ee 0x1c244128197105e) (w 0x28120cbc1510a56 0x1fe2400c00307be 0x1f02402c7fb1b4e 0x21cc0cb881593ae)) (q (w 0x61c31c80a91bce 0x138c6124197973e 0x155a40bc8251022 0x199c78187f51a6a) (w 0x52c26183fe8ccf 0x276c39584ed09d6 0x199a1ffc35319fe 0x205a333c2bf058a))) (q (q (w 0x544267866704b2 0x14ac384850f0d92 0x20041ff855d0e92 0x7340e8802f0042) (w 0x140928de70152 0x17740cb8b9f030e 0x31c18143ff905e 0x2eac75f8af7135a)) (q (w 0xbc11583ff1316 0x61c00189c1032e 0x2a409281cd173e 0x165c22484ea832f) (w 0x8641d7833d0c86 0x25245cf82ed0326 0xbc733822b0152 0xeba115c197024a)))) (q (q (q (w 0x399c4a481930272 0x64e05481970456 0xad41bf818f1be5 0x25245cf822b0326) (w 0x17d20c9c0a9032e 0x143c3a2422b972a 0x19142ea887b0946 0xb145ca822b0a5e)) (q (w 0x20040c982c11672 0x7445cf81871bce 0x7340cb81fd1292 0x1c3a0c9c0a9024a) (w 0xdfc2ee89c1031e 0x64c13c898b05da 0x4940e6819703fa 0x8920c7cb9f0152))) (q (q (w 0x23e4303848f072a 0x208c10c812304aa 0x1bac4a385c71b5a 0x18e46f18383075e) (w 0xe5a0c9c2ed0bba 0xe0c1c082770dfa 0xe0a0c9c193031e 0x38220cbc5bb1bd6)) (q (w 0x64a00bc009002e 0x14920c9c18f11e2 0x63c47842259206 0x9560c780088457) (w 0x48c47c818f002d 0x8ac59a82550456 0x28c13d8aee802f 0xb1432840a38006))))) (q (q (q (q (w 0x1a9c622418f88e6 0x25ac34d422b8d92 0x15742ba8c8a84ab 0xcf6404880b0607) (w 0x14d41bc885d0955 0x1fb21bcc15d071a 0x129a1ffc7ef0b66 0x250a1f9c4a307e6)) (q (w 0x34fc3f6448f80ee 0x7bc3d544a78fde 0x199e3ae8ca88b77 0x1c3e3fd8d3f0ff9) (w 0x1d0a400c31109b5 0x165c2ee480b8622 0x21c0de459789d6 0x206e4658512902f))) (q (q (w 0x1c442014823957a 0x20e61628888906b 0x1f5a013c02706e9 0x328c3f988bd0eaa) (w 0x1f8c3e087931006 0xbcc1718d3b0f66 0x84c10b82c505ea 0x1c9c2ae47558a8a)) (q (w 0x179c3aa8a4a908b 0x1254375475591ae 0x179c3aa864490a3 0x216e03e861c8eab) (w 0x1f02244c4891505 0x200a42ec80303d6 0x2144179886195b2 0xbd442842f39d46)))) (q (q (q (w 0x722179cea305e6 0x7ac3d8485182de 0x2dd43f141eb8fca 0x219e29785f490c7) (w 0x1fcc43ecf1b1055 0x220603c861c90ff 0x17742d38bff1039 0xbd472c84891022)) (q (w 0xd5478d82a08913 0x1e4c30d82cf05ae 0x1a8439284890d56 0x342410385130d9a) (w 0x1f8c401882f1056 0x66417982891652 0xa262f38ea30ea6 0x1aec150c46b0be9))) (q (q (w 0x191429787531a12 0x3a8c17982890bce 0x169c422858e8513 0x18ec40889710c02) (w 0x15cc415879318be 0x10343f189850616 0x1a1417a82e31a76 0x84c10b8289172e)) (q (w 0x1914297875305e6 0xa261fc85e71d46 0x32a217ac8150be9 0x19843ae87310686) (w 0xc2e1aa83590cde 0xd0e109826f1c01 0xfe63e0815d1049 0x2a8422184950b69)))))) (q (q (q (q (q (w 0x1904265854b1d46 0xa242f386450eaa 0x110e44f84aa8513 0xdfa244c7110955) (w 0x9922a5c259060a 0x184c1aa83590936 0xf2c3f9854b0696 0x88c612859304c6)) (q (w 0x1c9410386b10aea 0x15743a485131246 0x126e417882b0797 0x17d43a3852f0de5) (w 0xbb45cb454b8aba 0x64e0c980408b27 0x8a61a682290695 0x101a1a6cef11271))) (q (q (w 0x27ac6aa44079172 0xbcc0e88b1d05fa 0x179e1798a651a66 0x37c42f381d11bb9) (w 0x18060f282188bcf 0x2d2230dc8d51bae 0xa7438a463b942e 0x1aae0ee87aa853b)) (q (w 0x136c41183110fd5 0x304441187cc8d77 0x1cc60848353026e 0x42439884f30d75) (w 0x151440e87ab0082 0x4dc41146bb8d56 0x38e41238c451e16 0x15143d58d95103a)))) (q (q (q (w 0x74464041378d76 0x4de09b86bb1aa2 0x1aee4b08a2d0011 0x4d63d5813506e5) (w 0xdce09b81d11aa2 0x209a35dcf3b0d75 0xbc4405861d0c66 0x2c0461b47318fc6)) (q (w 0x1cc41768c19056e 0x1cc64ad82c500ee 0x6923a3c1d11c09 0x1cc419d807302a2) (w 0x270431c895b123a 0x15246f18c3b0e8e 0x30442a28f3b1562 0x1aee0e881370d76))) (q (q (w 0x302c027884301f5 0x3cec60886bb02de 0x1aac3eb813703a2 0x7bc60440fb86e6) (w 0x5be07d81378f56 0xec41b9c35309b5 0x1ec418881d10d57 0x207402081090d77)) (q (w 0x4cc52285508e63 0x1dc04e87990eea 0x48c3d88795039a 0x4ce0f381d11676) (w 0x7340c180ff0d75 0x4cc00480910396 0x1cc40f381d1145a 0x3ec6aa852f03ce))))) (q (q (q (q (w 0x1314580413382de 0x1e8409987aa82df 0x306c3d940fb81f6 0x87411082648267) (w 0xabc18483130fde 0x1dc26d8c45069e 0x1a8470e81cb01fe 0x1e022a8c2070d62)) (q (w 0x1e3235dc7b103d2 0xc443a187bd03d2 0xb142a881510d76 0x173435683b30fc6) (w 0xd941b1821911aa 0x1ecc58e813306a6 0xac2099c0fb03a2 0x326432d821d059a))) (q (q (w 0x31bc30745518366 0x2c1c10c46ad8aee 0x1cc65c280088d77 0x2a623a3c46b0b01) (w 0x2c6c1a54755892e 0x2644352839f04b2 0x14944568513114e 0x39419047758622)) (q (w 0x3961c081a9066e 0x1d5a3ccc1831669 0xdc0a244438886 0x2a411882c2806f) (w 0x1d5e71c84da8587 0x5fc58982bb1c11 0xaee11887990012 0xb0c00482791625)))) (q (q (q (w 0x4da161c79904f2 0x7340b888f1023a 0x20923d8c1d10396 0x2e3c0a881871d1e) (w 0x9544818b810012 0x2044401882f0a4a 0xb0416287990f62 0x207415d82c30052)) (q (w 0xf8450247b18082 0x2f3240ac18711e2 0xf842d285ff04a2 0x2f8c0e7482796aa) (w 0x1ec44138799102a 0xb0c1d580290582 0x1c82014c7e30576 0x22743f142bb892e))) (q (q (w 0x11ec16d84a28587 0x1ec616988808f33 0x136235cc0ed0d71 0x11ac25148159036) (w 0x210e03c84b2904f 0x22063f88e550fc9 0x69e02a805f034d 0x14aa441c17b1699)) (q (w 0x66c38548859ca2 0xb6c2778477194e 0x20cc40187930c92 0x1bfc44f856d09b2) (w 0x2074295850f0fae 0xf0c4b883e91272 0x141c24980ff0822 0x940168965087a))))))) (q (q (q (q (q (q (w 0x10d2385c0ed025e 0x11a4290870b143e 0x3b40978025005a 0x1e464687e28e17) (w 0x1e4c02080030966 0x25ec01580ff0fae 0x3b40978025005a 0x4fc1d848878e16)) (q (w 0x221c0e88b1d0352 0x146c29080b70e16 0x4bc012802d08d2 0xc4447640b781da) (w 0x18242ba82590c26 0x144c491882f1056 0x124c05b886d0822 0x1484206896512f6))) (q (q (w 0x4bc012802d08d2 0x130432140b781da 0x146c05b84950983 0x4bc012802d08d2) (w 0x211c40140b781da 0x148621784688a37 0x14cc0b281611bf9 0x1c2426c85110a32)) (q (w 0x2c07f852b0dfe 0xb4234840d0fae 0x124c097881d004a 0x139c05b882501da) (w 0x1f340ee87a2816f 0x3cbc0f081ba8a23 0x78442145198f1e 0x69c69945338f16)))) (q (q (q (w 0x4fc4e741a783a2 0x1be441a470b834a 0x2f4c4b284d908d6 0x124c07f881d0256) (w 0x12b237cc4e701da 0x221e0c3c10836 0x1be408e80ed084a 0x11ac17a441b816e)) (q (w 0x115c24a8a1b0f47 0xf0421784ad077e 0x7cc20d80ed023e 0x2940e580b70df2) (w 0x47c1e0842f00be 0x106c07680b70df2 0xf0421180088783 0x2dc07686f9023a))) (q (q (w 0x2dc35c8b2f0783 0x70c1e084688837 0x20720e1c41b016e 0x70c1e284e5110a) (w 0x35da0e1c49301fe 0x115c24a441b83e6 0x70c25683bf07ce 0x70e01684e501da)) (q (w 0xf040e180a508d1 0x2ac23446b9816e 0xf0405b86b914b2 0x4945e941c38386) (w 0x3fc40a80b7023a 0x2dc092881d0926 0x139455743c194b2 0xf040e181d112be))))) (q (q (q (q (w 0x74455744e5816e 0x1ae424a83e68d73 0x3b422b84ad077e 0x139408f83c10006) (w 0x2cf2076c1c3016e 0x2dc05281c303a2 0xffa05bc3c101da 0x3b63e782231c7e)) (q (w 0x88c3d885b30f19 0x19a407685330a32 0x3b628988a70a56 0x171c190801f10ad) (w 0x49c10088e70706 0x124200fc00302f2 0x944b2843d17be 0x1c2a0e1c009005a))) (q (q (w 0x2b4c1d943c18402 0x242448b8b67072a 0x49c0768201078a 0x3fc0e18003003e) (w 0x3ce2076c2a30c72 0x4940e1c009014a 0x1f5400440ed81da 0x3cb40044395824a)) (q (w 0x1845a181aa88af 0x2bbc598820100a6 0xc053801f024e 0x3b43f1839508ae) (w 0xbac6c3401f8c72 0x1772029c2711172 0x2bbc13d8053003e 0x7e05380030c72)))) (q (q (q (w 0x14e27084fb10d5 0x210417688b91b0d 0x76c00f40ed8402 0x2bbc03080ed107a) (w 0xc05380530c72 0x5ec296401f816e 0x13c1e040538846 0x351a076c46900ae)) (q (w 0x35f411183510622 0x229c29586690a66 0x88c71f41db8a26 0x229c0ed87cf0f8a) (w 0x13a407641db8a26 0x3b6001812f024e 0xe0c2ee8e1303b5 0x18402f805301fe))) (q (q (w 0x3b4093801f0fc6 0xc09780b70c72 0x5ec51d8190803f 0x14e27e820102f2) (w 0x213c03482010349 0x49c097814100a6 0x93c1db40538006 0x49c0a189ce80bf)) (q (w 0x254445c40698006 0x49c1008069029e 0x76a034c0530006 0x10a453880ed8c72) (w 0x6ac03185670bba 0xa5c26687e3016a 0x8041d682df00ce 0x15602a83c080c7)))))) (q (q (q (q (q (w 0x102a033c1a30a51 0x6ac2a1848d166e 0x2c0c09e805500ce 0xeb407b821904a2) (w 0x3b202ac201027e 0x1a8415782590706 0x1542ee80ff040e 0x2c0c17287e316ba)) (q (w 0xeb416280630432 0x7c100812f01fe 0x1a407b813f00a6 0x20fa029c003024e) (w 0x1f1202acdef054a 0x177438a84db0622 0x5444e780ff06a6 0x4bc093805302f2))) (q (q (w 0x325c15f40638006 0x1f8c5ae806280cf 0x15c02e801f00ce 0x35ec001812700a6) (w 0x2ab400181271cca 0x7e00181270402 0x185410382b91655 0x194c1c78cb480a7)) (q (w 0xc440ad81590bfa 0x18e10e82211016 0x19e15f88d50509 0x127a034c2ed0765) (w 0x221425b80df138e 0x11404383c90dba 0x180205ac4b30ada 0x902076cee316ce)))) (q (q (q (w 0x1f4c10c877d069a 0xbb417282eb05be 0xd1c34d4127858a 0x50660e8994827b) (w 0x6e20a1c38d19f5 0x18120a7c08102ca 0x1cd43fb4165890e 0x68e23684aa8323)) (q (w 0x6ae0928097039d 0x26520edc421136d 0x9061e182018942 0x1912127c9a30641) (w 0x121458f42518a3e 0x9ce109827284e3 0xd4463180450629 0x21bc35886d9154e))) (q (q (w 0xf7427f881c84f7 0xca433042a5878a 0x136c39d835f058e 0x7bc1ad87770db6) (w 0x1b2432788328573 0x12ec21d435f8a1e 0xd6477584711582 0x227c2ae8e55065a)) (q (w 0xe3e408835f0a56 0xe5604480830ca5 0x2afa1c7c38f1065 0xaa413d43b783ea) (w 0x12cc103869b010a 0x2b940db427b822a 0xccc15d43c18376 0x4c51942bb8652))))) (q (q (q (q (w 0x2214278804502c2 0x125c41184b30ada 0x102e2ee804087bb 0x100a214ca3714b5) (w 0x3264298440389e6 0x131c334846f029e 0x114221dc52b0b02 0x11462b0853107da)) (q (w 0x115e36c815115d5 0x1f4a237cf310ffd 0x1972246c7bf03b2 0x280c1a88c6f044e) (w 0x4542594491822a 0x2fdc3ed8972893f 0x12b62ba882c8957 0x12de2a988af0285))) (q (q (w 0x1012115c22b0d51 0x2aa2202c87b1aea 0x96435244cd83ea 0x13960e88b9a89c3) (w 0xd3a27dc367070d 0x13fe6f782070d62 0x7a0abc1af02ad 0x23c46d0401f800e)) (q (w 0x14ce00b85ac8a33 0xfc22a9ca2715e5 0x5c01443f183b2 0xdbe1b782ae8053) (w 0x25465245ad874e 0x174577460580ee 0x29c00184230ec6 0x329c16d87928d73)))) (q (q (q (w 0x108c35c8b2e8db7 0x26e459746b9814e 0x1ae432a8aed0b46 0x29e2118003014e) (w 0x13c04a85671639 0x13e0e88c21014a 0x14a429782a108c1 0x12841e9804f0846)) (q (w 0x30f402a8dde8943 0x15605280950c0a 0x128621184a10a59 0x25c46198b590c0d) (w 0x1a8434e82c500aa 0x29c3f18003040e 0x12fc2508c2100ee 0x1254211852d0a52))) (q (q (w 0x108c25080070e52 0x1f2c5e8863680ab 0x2c645ad83fd01fa 0xc097881d009e) (w 0x12840038c21014a 0x151446b852d097e 0x159207ec4230a52 0x1f4c3be87cf0446)) (q (w 0x4bc03b849e825f 0x82c07e8c33092a 0x29c3f185450082 0x3084052809500ee) (w 0x1c394881d009e 0x14a425f852f0942 0x13e02a84230a5a 0x14b402783f719b9))))))))) (q (q (q (q (q (q (q (q (w 0x108c25080070e52 0x11ac33c8488809f 0x193202ac4ab154e 0x307c26284450a7a) (w 0x1742118cdd0ba2 0x25c204ac04f00ae 0x20f423286550402 0x13c02b84230006)) (q (w 0x4be2ee8cfc81fb 0x15c4d44201809e 0x1b8c2d943f7809e 0x129c111865f0b52) (w 0x111640587f10fda 0x15b408a83f71039 0x3ab21fbc04f02a2 0x24f433183cd001e))) (q (q (w 0x1bfc166881d0cb6 0x1774194830f0522 0x1d84295863f0c2a 0x98c111880b0ad2) (w 0x1f443e787c50fa6 0xa7469e43298a0e 0xca41fb881d022a 0x10c05387e302a2)) (q (w 0x8040bd80fd030a 0x1226027818b012a 0x1114250c31306a1 0x1fb43f780850446) (w 0x81c358829d0e2a 0x1542255c5130e4a 0x1fbc3de82c9020a 0x4440d984450d3a)))) (q (q (q (w 0x122426784ab0216 0x144c350866b0e4a 0xfdc2468201040e 0x113404a80fd0652) (w 0x54405387e30086 0x13c0c2818b02f6 0x130204ac4950087 0x20f4003899511ae)) (q (w 0x15c21180430ec6 0x22021c04f012a 0x149a027c04315e2 0xa3c1344095863e) (w 0x29e2098c250b7a 0x3f6167807d055d 0x1b42082c84517e9 0x43c2698a5514a6))) (q (q (w 0x9a659189f48403 0xa3e1ba804b06ed 0x1e9218fc65f199d 0x2d0a0f6c78b03da) (w 0x147400480a90b8a 0x1ce3408073034a 0x22194c1d10765 0x124c43243f7975a)) (q (w 0x1b9476280088847 0x2dd408044458d02 0x46608c83b68203 0xede3f281e30f89) (w 0x19ac622839f06e9 0xc442898207114e 0x12ae23887b68913 0x1a4a186c30d0605))))) (q (q (q (q (w 0x6cc0d88abd0ac6 0xcb41fa8b328367 0x1c441d383a91cea 0x86c1a544bf8d92) (w 0x9641d782bd06a6 0xc4435786bd06f6 0x130651d8bc4857b 0x4f4677884d0371)) (q (w 0x17d209ec52b0cd2 0x1bbc23684530866 0xbec6c144338a56 0x37846e4845488db) (w 0xfb4329853088ab 0x14343ec84530026 0x81a229c14f02c2 0x13f451d44d3802a))) (q (q (w 0xbac64a8b1c8a3b 0x1f5a29ec1d10766 0x256a2a8c7ab03ba 0x3ec52145638e72) (w 0x17742a881d10acb 0x1f8a2a8c1e70f82 0xc4435545a39d86 0x15462a887aa8b8b)) (q (w 0x174612d826112a5 0x24f2302c223153d 0xddc310825b04c2 0x1b7a1bbc2070cd6) (w 0x2c0c35d46078cae 0x306a310c55103a2 0xd8e2a8862106c6 0xd8c58e8b670aa1)))) (q (q (q (w 0x22e401b82188c43 0x7c00440378242 0xd8c58e85510236 0xdc14d83b2803f) (w 0xd9402f8144806f 0x373c34b89a080bf 0x3c402f821900da 0x14401b801f0012)) (q (w 0x15440e881a9035a 0xde3108363163a 0x14627e81211715 0x694782829f080d) (w 0xefc27e83fd0b2e 0x15440e88a3b077a 0xdc3108363163a 0x14740a3405f803e))) (q (q (w 0x15440e8801f00be 0x7e01b8363163a 0xdc00f80511475 0xd8c58e855103a2) (w 0xbcc64983ac803f 0x154431089f703a2 0xecc6c28f04806f 0xdc1b2853d00a3)) (q (w 0x2c741d880f90c42 0x154400f81d106c6 0x140c1b28ba8803f 0x2201bc0e30432) (w 0x226c02b805f8dca 0x3044264406d9e6e 0x1b405988b90432 0x226c02b811f006e)))))) (q (q (q (q (q (w 0x3c645b806d9e6e 0x84c420854700a1 0x2c14078806d0266 0x17740e88551003e) (w 0x2c1446a860080a3 0xde01b800880db 0x47c02888d516ea 0x2c1479b889b00ae)) (q (w 0x1460e88551003e 0x1445168d67006d 0x226c02b811f160a 0x154400f8f3703a2) (w 0xde6e38802803f 0x1874028c01f0c72 0xf2c6e0405780ee 0x3a4c2ee880300a2))) (q (q (w 0x15c39982f304fe 0x36fc3f18dbd0006 0x1ecc494892b003e 0x2ac04b8b75003e) (w 0x7440e681d1024a 0x28b46cc4051824a 0x146028801f03a2 0x37c202bc9670fc5)) (q (w 0x3b42028c01f00a2 0x7c69984a902ee 0x3c4441800881e3 0x46e00f8d3300a2) (w 0x32412684e70299 0x213c1e182190076 0x242c07b80f900d6 0x69c0bd805b083e)))) (q (q (q (w 0x3c4004854500ca 0x34cc6a8805103a2 0xee08d801f1272 0x74447f80510011) (w 0x47c76b405b8076 0x362c6cc406583a2 0x7c02d806503a2 0x370c0e3405b8076)) (q (w 0x16c09b87b3023e 0x74447f8051003e 0xec47f88c30076 0x200a01dc05103a2) (w 0x18e42628b010936 0x9643f1801f1ba6 0x7ac01d81510d4a 0x27c695811f13b6))) (q (q (w 0x177400f81370f66 0x4dc08f81d1039a 0x47c0e881c9003e 0x73201dc01f026e) (w 0x1ecc08f803b0122 0xee00f81d1026e 0x2202dc961127d 0x3cd4032c05109ca)) (q (w 0x19202dc03b00b6 0x366408f81d110a2 0xee01d805b003e 0x16e317839f1001) (w 0xec032c01f1be1 0x3260a886a48077 0x722078c2ef0fc5 0x74409b811f0a32))))) (q (q (q (q (w 0xec0328051003e 0x144495813480a3 0x74400f803b00ca 0x25840fa8106803f) (w 0x1461ad834e8077 0x18542d68045043d 0x81c350850f0d92 0x3de16884d280cb)) (q (w 0xc04d83e108fd 0x3e676287e28137 0x41e05780b70399 0x1c1a08dc4930e41) (w 0x21c570412182a2 0x1dc69b83508267 0x4d610384b30d62 0x4e00880130b65))) (q (q (w 0x38420a2c3b9082d 0x9bc3f14147847e 0x5ee5c887e2829b 0x1f8a0d2c5730a09) (w 0x2af441241a79d72 0x71e1c583a6835b 0x1f8a10fc4570fc5 0x1ba43f1426f95d6)) (q (w 0x19a4364800c84ff 0x1a2c298400d8cee 0x1bfc09683eb0eaa 0x4b629584c70b02) (w 0x194a139c2df04e5 0xe740a4429b8ab2 0x6b646581ac8293 0x3bda14fc1151c7d)))) (q (q (q (w 0xe0a179c4ef09e2 0xd8e00482770316 0x20a2171c2e30685 0x31ba1a1c8091ab6) (w 0x104c50543a78daa 0x20cc4128811105e 0x434089829a8773 0x20bc24b86190a62)) (q (w 0x1fcc412851b0fae 0xf7214dc81d09e2 0x2f021e5c81d022a 0x11c438043dd84ae) (w 0x20cc415882f07d7 0x14221fec811104a 0x20ac23884d70792 0x101e40888251066))) (q (q (w 0x23ba0b2c2ef02c9 0x2d4408441f8416 0x1a3c11444579056 0x11fe70f8aa68453) (w 0xac224dc7690af5 0x145a254c2b31d9e 0x1e5a227c5f5089e 0xbfa264c07715ea)) (q (w 0x2f0451e8571042a 0x134e2ef8ea3172e 0x191429786931261 0x326422844d78bbe) (w 0x53c417843b08a3 0x24c221dc52b0cd2 0x14ac3348d5d0db2 0x135c6dc44e5904a))))))) (q (q (q (q (q (q (w 0xedc24b81671846 0x139400f881d1b76 0x12540d7813b1206 0x15b421d844e89af) (w 0x10ee29586690372 0xf2e2c286390795 0x78c412849509ae 0x326432d444f9006)) (q (w 0xe2c1c4804705b2 0x15a4663874d0c6a 0x59c41983110bf6 0x1fcc408844f09af) (w 0x11341e5444f904a 0x200c0f18825089e 0x11c425f84b08797 0xf2e1e58494889f))) (q (q (w 0x296a25fc1151261 0x28e43b2450591ae 0x9aa284c8110f26 0x337c282451b96de) (w 0x14241e585df0a0b 0x113e3a2844e8a3b 0x52466883890e75 0xb5416c866b12ae)) (q (w 0x331c103813b05a2 0x16e42c288330622 0x125440887f30a3a 0xb5416c8eae8a3b) (w 0x113a29eccc70966 0x36220e3c6c9038e 0x1dc3e08b2f0a7e 0x1f8c16880f715fa)))) (q (q (q (w 0x113e3f980430842 0x28ba29fc0771075 0x382c2a3ca9311ae 0x154628e83cb0842) (w 0x14b403b849300a9 0x1f042a18177183a 0x18e440e8115096e 0x2ad4004804f0a5e)) (q (w 0x1fcc4198311089e 0x14742a880430842 0x78c40184950796 0xf542418460809f) (w 0x13e027880280ab 0x1fcc3e083110285 0xe2c12f83748287 0x58c008835919e6))) (q (q (w 0xa7c36c8aa71406 0x229c3358639103a 0x144c10383110cd2 0x13c3f9882f0a56) (w 0x5de24a880303c6 0x15b21e5c1110375 0x4cc2b641218242 0x42c32f41338966)) (q (w 0xd42099c1330222 0x22c07b43d586e2 0x142207bc8111066 0x13143198b9705de) (w 0x19ac0a142ef82ee 0x59c21d444f840e 0x2044412852b0e12 0x346c0d1443b8fe6))))) (q (q (q (q (w 0xe4c10886610daa 0x124c4c686108347 0xe4e28989231386 0xc441c98545089d) (w 0xbbc21d85410fe6 0x1c2451c89fc85df 0x9640b3837b0d7a 0x131444b840d130a)) (q (w 0x10843f988250622 0xbbc0bb84c5112e 0x9063f0824086f7 0xcc42de80db1a31) (w 0xe4e31a874d001e 0x13d41fa84cf09f1 0x160425a858d0536 0x11a42358971078a))) (q (q (w 0xe4c206841508ca 0x19a4384872510d2 0x4ec2188077001e 0x18d429585750a26) (w 0x20ac41781670e9a 0x17ac0bb81af104a 0xa6e3f9837b05de 0x5440aa854d0a51)) (q (w 0xf140a2823c8727 0x1964234872d0dce 0x43403b80490ca6 0xe4c2b681b90226) (w 0x17ac2068241103a 0x14ac3348507089a 0x50a086c5130e4a 0x4342de85d51a52)))) (q (q (q (w 0x81c09d866b10d2 0x5dc415882f0aea 0xdec3f9829b0a82 0x135c408410d85de) (w 0x21e41354113904a 0x19743298695068a 0x18bc08580470716 0x59c3a6800f0d4a)) (q (w 0x6bc4128833108e 0x19a428786c9040e 0x1fcc2dc810d0a56 0x323c04081b88277) (w 0x1cec1c4865b1932 0x52416a82d90222 0x204407b8cc70a7a 0x14ac33488330fe6))) (q (q (w 0x138207bc2070cd6 0x3dc21085d30726 0x4ec2dc84c50fe6 0x1fca07bc177021a) (w 0x33ca086c10d0226 0x97c133808f05ae 0x444085880b0d4a 0x20bc42381670e9a)) (q (w 0x143c36481af104a 0x11343f9852b0cd2 0x29da086c0f7021a 0x50c2ba83110a8a) (w 0x144c491882b105e 0x3dc3f982070cd6 0xcc207bc10d02ee 0x32a41b685bf19c2)))))) (q (q (q (q (q (w 0xe2c33087410ebe 0x43628989230712 0x44e12f82930b7d 0x43412182390209) (w 0x4162ba873b0d36 0x2b0207bc0f71005 0x119a086c47108a6 0xf14408813b92e2)) (q (w 0x2a9c05a888500ee 0x19a44158507022a 0xe2c03241438a56 0x24cc68282d10712) (w 0xb6c23b40658fc6 0x2d9455386d1011e 0x2c57080650546 0x204421080430012))) (q (q (w 0x10340af81631416 0x1bfc37786690a1e 0x20740a188330a56 0x2542be84930822) (w 0xe4c3e085451b3a 0x1fcc0aa81511056 0x2e0bb80f71abe 0x1964b78dd10b05)) (q (w 0x16d204aced50c89 0x50e2ef889307f6 0x51621481a51125 0x2c2b680f703ad) (w 0x3de0b287e28017 0x1f8a0b2c4ab1065 0x10244c740998132 0x3ad46e889711476)))) (q (q (q (w 0x6961ee821905d2 0x151c5498a4904d1 0x8f621085dd0bbe 0x2fdc22e80ad0011) (w 0x200a120c0430d7e 0x391c412400b8016 0x10dc25242699056 0x78c005426b8bae)) (q (w 0x38432f8f1e8017 0x6f440b84dd0102 0x200a070c6ff0cd2 0x10cc29d400b8016) (w 0xb641d441bd8e1a 0x21c1e5429386b2 0xa6e2ee8d1c810f 0x26146bc8297172d))) (q (q (w 0x6f625d81bc852f 0xb0216ac57514ed 0x1f8c1a8821b05f2 0x187c453807700f6) (w 0x1fcc18885130966 0xb6624a8811097e 0xa94259848f0b01 0x4d418887f2854b)) (q (w 0x15b403b815117ee 0x139416c80430966 0x1ad41b042e9897e 0x17f40a38cd5065a) (w 0xc44622815f04c6 0xa9440e87f309e6 0x1dc0a88bf7105e 0x12cc2b688a70d42))))) (q (q (q (q (w 0xb641cd8513040e 0x1f8c25f84e50c72 0x2e62152c49505d2 0xb6613183310cbe) (w 0x3112174c889105d 0x229c08a81d1142e 0xbbe00f881d0a26 0x862152c7f3054a)) (q (w 0xb9417582df069a 0x3b216fc1d1076a 0x174415740ed83a2 0x1ab217cc2070d42) (w 0x2b8412d865d0e3e 0x1c0c147837502be 0x144c49183110c5e 0xd1611082070cd6))) (q (q (w 0xa741a6c1b106dd 0x1a840e88a7f068a 0x45426d8353040e 0x144c453829f0622) (w 0x280a14ec01f103a 0x24f40658c8f0d9e 0x1f7c11c82c90442 0x229c0d88163055e)) (q (w 0x81c33586a10a26 0xd16131801f103a 0x280a1b7c40d05b1 0x8841d6893d06a6) (w 0x1f7c16282cd0592 0x6c40b18e6b05d2 0x1a8428988a703a2 0x20bc00f881d040e)))) (q (q (q (w 0xa96152849486f7 0x14a42a283450919 0x1f7c11082d9081a 0x5440d8816302be) (w 0xd1610386a1035e 0x44a1c9c9ef09b5 0x1ac2f441138af2 0x20fc2a28d290f16)) (q (w 0x37bc11188bb0f76 0x202c662815102aa 0x144c45382630622 0x1ae15282070d42) (w 0x1eec41f82030f15 0x33140aa8def0446 0x98c03583111016 0x1a8428988a7105e))) (q (q (w 0x6f2035c2a5040e 0x4cc1a18ac10116 0x58c6f78223188e 0xc444058cc502aa) (w 0x143c388826300d6 0x81c3508513114e 0x1ae28382a5105e 0x207414e8223053d)) (q (w 0x24d46624133803e 0x1ac188880b13f6 0x229c350866b0266 0x98c1528513040e) (w 0x13cc1b0406b905e 0x34a462e8528837b 0xb2449e429d8a8a 0xd445b4829f859a)))))))) (q (q (q (q (q (q (w 0xa743dd8f1b0446 0x27540a88163010a 0x6bc08a86d9154e 0x177440e882f04c6) (w 0x14ac33487e300d6 0x81c3508513114e 0xd0e152852510d2 0xb141d6c9ef069d)) (q (w 0xf2e78d8223076b 0x98c0d8863f0689 0x3ab45468416868b 0x1bd437386df05b2) (w 0x432c86570796 0x1d0c042807f061e 0x4541a28e570e2a 0x229c350834303a2))) (q (q (w 0x144c10386690dfe 0x141c2ee881d0a56 0xd0e3f1806b105e 0x18fc6628085053d) (w 0x58c7358f1b0446 0x144c453826310a6 0x25721a2c2070d42 0x19a41a283dd8db2)) (q (w 0x1ac41782a50a56 0xe621a2c3430fc6 0x15e40ec8bc90bb2 0xf2c38e86c51052) (w 0x229c350886919aa 0x149438a8307061e 0x1d0c3b08513040e 0x7c40e837b022a)))) (q (q (q (w 0x1ac1a1834503a2 0x20bc152839b0fc6 0x183c25c849c80d7 0x3b8c48e43438c26) (w 0x110442f85e90de6 0x15146948dd90a52 0x1d140d788290dda 0xd160a882a50a1e)) (q (w 0x10e42f684910031 0x16f42fa8ac104be 0xfa4206852f0b86 0x12e4590852d0a4e) (w 0x15d4309860f0926 0x229c28787110622 0x21a428989230e4a 0x161c13540198a4a))) (q (q (w 0x39c4756853b14ba 0x2b8404786f70e1a 0x1bfc28787450e22 0x55429288690a56) (w 0x59c05a815f02c6 0xdc414e87c0811f 0x144c453822706a2 0x2d60a8852510d2)) (q (w 0x1c1c05a84ef011d 0x177440e8115154e 0x58c29586690032 0x660a8815502be) (w 0x84c5eb8ee306d1 0x14a422085e9042e 0x645b485451a52 0x54415181af068a))))) (q (q (q (q (w 0x256200cc167104a 0x437a83430aea 0x177418886a504ce 0x207428989230a0e) (w 0x23e64a87ba8003 0x2d640f87a507e2 0x3264199875b1951 0x1a942ba82670c1e)) (q (w 0x144c491862f0622 0x405a85dd0ada 0x207408581110206 0x19a400c86d90ada) (w 0x1ac41782a50a56 0x6bc047880e8003 0x23e08a85c48033 0x2074047860b0c35))) (q (q (w 0x1ac00081d1003e 0xa944154001835e 0x454120845680d7 0x23e15285dd103a) (w 0x36745b386170c85 0x40c3e087ab0a8a 0x152a05ac15502a2 0x2fdc16082eb172a)) (q (w 0xd4403b83530436 0x229c05a84b3188a 0x20cc18881510a26 0xd9466c40b58002) (w 0xd4c65b8c450432 0x11ec738854b0a5e 0x39ac0ab8dd90f12 0x59c1528273016a)))) (q (q (q (w 0x144c453850f0e22 0x23c6af40b58002 0x59c0a88001016a 0x11c146851a811f) (w 0x3c31786a50216 0x14ac2b686690372 0x23c00082a30b72 0x2d40eb856c816b)) (q (w 0x311c1a8408f811e 0x46c0b240b58c3e 0x8fc4a9832f1022 0x18fc30e8b4904b6) (w 0x1bdc1a185770446 0x57c0da8ae10e3e 0x141c49185b902c6 0x32cc05a81150222))) (q (q (w 0x229c1888001098a 0xa9404787e30a26 0x46c06988108237 0x23c3f180011966) (w 0x187208dc2a5098a 0x33641a9820514fe 0xd445a48789036a 0x214c73589350f62)) (q (w 0x144c45387e302ce 0xe620aac311054a 0x1b04196882507e2 0x96c15586531692) (w 0x1a94085811100fe 0x5542b681b90c5e 0x19a43f1839b0236 0x23c28988a70a56)))))) (q (q (q (q (w 0xdc414f88748237 0x2d4404880d02ab 0x187c03b808517ee 0x5440b181d70966) (w 0x81c3508513114e 0x596295866907ba 0x552102c1670535 0x8142598351010a)) (q (w 0x58c4298e6b126a 0x1a8428988a702ce 0x5941ee82a5040e 0x19a43f180010236) (w 0x23e152808f0a56 0x46e3f182470265 0x36443cf80ed0f69 0x14ac377801f103a))) (q (q (w 0x7740ec882b1066 0x4ce0a882410362 0xe4a00cc1d90031 0x204417583c901c2) (w 0x4540e881af0b42 0x64295801f103a 0x63421188848033 0x30744bd8655078a)) (q (w 0x64070c42117ee 0x6bc099871500ee 0x141c00f881d022a 0x4152808f05de) (w 0x88c1ea863e8033 0x4540d8806b0267 0x144c45387e3103a 0x1ae047801f0032)))) (q (q (q (w 0x126c35a8f1506c1 0xd3c636830719aa 0xe6c4048c4706a2 0x395c2898725114e) (w 0x1fc042852b0cd2 0x1dc07081150e2a 0x643f1806b0e2a 0x16e40d781dd05de)) (q (w 0x207408a82a50002 0x4ca00cc08f003e 0x7c40e81150362 0x386177808e80d7) (w 0x4cc28880ed0fc5 0x6c40b3815710a6 0x6440e8115035e 0x23c00f8513114e))) (q (q (w 0x86c1d64019854a 0x3b628988a70582 0xbac5b88b051add 0x1dc0e881af01da) (w 0x7c40e81150e2a 0x5561488c6481db 0x126c78a8377127a 0xd441a78c6d060e)) (q (w 0x21403f882b0446 0x6438a80ed0fc6 0x229c39286a101c2 0x42dc8513040e) (w 0x7c40e8115054a 0x1811e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1080970025923731487),(5,12886425631),(6,71288207844619912197656454469051924490),(9,517972787932028935),(10,130868618266211813188427790),(11,118210050777247),(13,130868802688602808906743815),(14,12550791311),(15,1761313),(19,777497073694125312279914463259),(20,8523238031402069811246),(24,56220806644775441016283158),(27,1035933477075992609),(29,118208171581585),(31,4381532852081048213366829793575056),(32,14362878139),(33,14698537099),(39,1058472918911500319),(40,1396151621163098134),(41,8486430094597690875946),(42,1040445326933696657),(43,8633913987295756763182),(45,4243043903366783778838),(47,7637672709877576908938),(49,4243233054552072970269),(50,8892389109848771608690),(51,579414275919335899682846130314),(52,132504104591520),(53,93695551315151163960320027),(54,106114617442457),(55,774704908217745549),(56,16443531378),(57,100387831484907151805685747275656946044157972046310470527747227762),(67,1288072926284996615),(73,72845861093901949281116299),(74,1053963273715146890),(76,79724190687278),(77,70730683825116388485349511),(81,1058472368014614667),(83,60149737269758787654810196241998233606),(88,15839174770),(90,767592345191847375805377404950),(91,14161666199),(96,869282148988870797),(100,85219869155370),(101,777444480735427014248030617606),(105,355810211233259546),(106,1085496716370075823),(109,409868250168680467),(114,8117409653533988569203),(115,1042380273606773251432910258216),(117,986384536400289931),(120,132503030603822),(123,1085497266796634158),(124,932333094467428398),(125,121506236358689),(126,11142189240628413808657),(128,52896408282402276133486730),(130,7342517036584811347280022206873632),(131,950373332574011551),(134,58492806847479776049039024765580599323),(137,896375582583990803753886687277),(140,5866771764703640297614),(141,7121226902012927680543),(144,8080070268882895757334),(147,869292046606909470),(148,188022327492633),(150,34760380859587575962779680),(151,1035941724151701618),(153,93695551315151163557593102),(154,579412159893151998946272600086),(155,105563586494497),(156,1080992565845917811),(157,1085484072321990798),(158,56523849400629572921450519),(160,8670956118424497504398),(161,1085496718249296071),(162,886437914579915671960839577670),(163,1360118426701742121),(164,777461105199535243267045466158),(166,102815948431406),(167,10551947481160811274251),(170,6125438744705367136042691565076486),(182,720663362091032723),(183,71032878386531350281797747),(187,127006479433759),(189,102815948292142),(199,53498362074677012188078097),(200,579421832738861276574572347418),(201,106115422871711),(203,842269347921576050),(206,4169428079254035619857),(207,47830903545882),(208,11806425149670160793647),(209,58487735732559294418277742332101263389),(210,72846451533837392942440562),(211,1058448728111824942),(213,968361341395017863),(214,15533140358010034118678),(217,103367400738063144695619599),(219,1288047087694594070),(220,1288047087694594062),(221,1288047087694561294),(222,94299497842234551706222632),(223,15503728827),(225,7637821328665548570758),(226,15839166579),(227,1020096748289049070936462327840),(233,113812004266154),(234,62129386946608),(235,7650664471),(237,1058466323385409678),(239,10133897266),(242,869290946692645017),(245,864793393505976353),(246,1035911486843437089),(256,100948737433087447025704983),(259,432),(262,66196437121191554804023440),(263,13578424996245335941165),(264,222104838832168),(271,86446866914381591642112031),(274,347),(276,767553654031605494408383135784),(277,34759015656393337502670870),(278,8892371099300633370793),(281,15385102522564311965755),(282,313095504809186272934324138565507451306119),(286,8892389115898971676786),(293,128104850071694),(295,120958292738163),(296,129757070581915),(298,83567246180384),(299,16443154546),(306,32340684347767820887670790),(308,103371644061172647355605014),(311,129205166882862),(312,1085485721588998279),(313,1058472369222705325),(317,282276625491981290011659337759),(319,96722736381093845670412320),(320,102815746834566),(323,1761382),(324,1974445),(327,1414163272303001611),(329,1441214007527940128),(331,1085496717980680366),(334,13356429084006107930666),(335,34154331349624494097514502),(336,14026506272),(338,127006546542623),(348,3357663241522982887446),(349,517963990765641781),(350,129362183934707522983125018),(353,932333094467485742),(362,13651581469692189794354),(363,1441187617638187025),(364,2312459644815036283742985773989894),(367,869295894897606689),(368,8855364976076176875535),(369,1085493966584275117),(372,11142887295272188502030),(376,8855306445776917561488),(377,55497418989722276192733245736657444934),(378,119857237065760),(380,146092642442428984867411836934),(385,517973337956999210),(389,7505377953179996237655052512600108),(390,34760565381062160053256230),(394,34456525938062699905761286),(396,102816485367922),(397,927847636915314703),(398,1085481322602963049),(399,7504776311600451284117089274642438),(400,98968060182643),(401,8892384588657092575347),(404,12953452577),(408,58830449360938),(414,70730646877534465519370282),(416,134704470073458),(417,916177787546131378791088799762),(422,747734222024050808454564274203),(430,12953264273),(431,1080899648723738656),(433,986391134476583046),(435,134702590853272),(439,4117611432212775238984553929457670),(441,12415549462),(443,2213875027064368873478),(444,27506014168051021443760157),(451,1099002567986659442),(455,1080977164629041184),(456,129208120270962),(457,869291495843577878),(458,1751943688910684175),(459,842271545871089778),(465,130868618315751959851843598),(466,1441187618913452064),(467,35364179619045444489150503),(468,1441187618644951072),(469,15705333875),(470,11437850617195765481494),(474,11437850608392223375382),(475,864793393640194081),(476,100954161428939090070134871),(477,220457719136328),(480,122414291183444772564230166),(483,31737512876698645807292456),(485,6288294751252320437560920643067926),(488,12027736552154121953286),(489,8080642294766793973914),(491,1085481323139809415),(493,8560329705973458714759),(494,1288092167738482714),(497,106113542856732),(498,134705409581170),(501,4169446102449443758159),(505,911158025053400114022767263788),(507,6161933183980342984842),(508,119857236893723),(510,8855491124151858085975),(511,70730646787462470421659686),(513,1585314902959194137),(514,106394327545113238834118744),(515,7140255032426420600262155014176855),(517,12953542770),(520,120410819158130),(524,6774587278111916776881606179225670),(525,788217356501590155),(527,31905204278200664382885210173144694918),(532,1085496717980942542),(533,995415378242396298),(534,579422134970316159343226077299),(538,963886882650996851),(542,113813212414094),(545,203965581623328),(546,7637740264422146023577),(547,435806883542358030672054009992),(548,132505983983792),(549,130302598029450),(552,264947279290085704171488731146),(554,827016490425869025852934111246),(555,569514681957248100459239170070),(557,119860794843279),(558,120410684416114),(561,14161436786),(566,1085494517749325969),(567,1080969474289303585),(570,134704335839346),(571,1855545174051389472),(572,508956790034489373),(575,3209985691297463394318),(579,132505379938449),(580,4243043903367387815958),(586,1892466),(589,4206335084793312657414),(591,47830903545870),(592,1396179108953767955),(593,1657386792527724592),(595,886435798775119739300476305455),(596,747788327911460495553596801038),(598,8855491060922825105507),(599,16443138162),(600,1657386792259289136),(601,17594266599438),(607,15502401559),(608,132504574402717),(610,15436898419),(611,6174736416),(612,8892258481269649956879),(614,788217356501598353),(617,72846451641933129982386291),(620,1540279456911474710),(621,3758506006),(622,1540278906820018198),(625,7181459542),(636,3283907800872843280408),(637,68312057274001304719655026),(639,8855473044871289626646),(640,14564376728),(641,869291496448450713),(642,8892393622248183521425),(647,413),(649,420),(650,1558296054712647706),(651,1558296054712582170),(652,864793943195303969),(656,70730204160229230425260170),(658,416),(661,428),(664,213311497658440),(665,8043748796171866595463),(671,113813010128911),(672,16175030477),(675,1085496717511090376),(677,869295890736218144),(679,12987588742385466867729),(681,8633913992795529773191),(682,827014676889565655717609332750),(683,12765628834750780792858),(685,12322888959833724805134),(686,424),(687,481935743771099215),(689,990898031632253042),(690,58336574470668107352268833),(691,986376289861714060),(692,32438948806682),(693,129757070663794),(694,17594266632214),(695,72846451583395133067436147),(704,5906235424),(705,986400482003206258),(713,132506923311279),(715,8154433776309922652310),(716,8892380109248801398926),(717,8892267506061763010702),(721,869295893890867246),(729,517972787932479526),(730,1085497268005109960),(733,10201079841),(738,869282696730730518),(739,842274845479813235),(742,15772000371),(749,13429720619805338624043),(750,1761394),(754,63779392733266),(755,16174530593),(761,13577312602188029493265),(762,6174670880),(763,1080992565510373491),(764,116010490486899),(765,32989308665882),(766,481918149437308975),(769,50033148035101),(770,8855473062463005909031),(771,179771359182854),(772,517972787932512298),(773,131957100290162),(774,13651113095330943262802),(778,26391433527334),(782,56628070440974),(783,355810211233259542),(785,1585380328196505632),(786,1585399024054927392),(789,50033617788953),(790,102816418185331),(791,63225945612314),(792,292764765259038737),(793,8892389113697733558387),(797,11437850608396652732454),(799,56628003291150),(804,12987588770973105184800),(805,1441235448004739104),(807,11806425149670160719904),(808,3394561233270834855965),(809,213856219643910),(811,216055242899462),(812,218254266155014),(813,213308745809960),(814,222652312666118),(815,224851335921670),(816,224853617901608),(818,218256548134952),(819,14759061654058264068146),(820,3514655),(821,3547451),(822,113810124955694),(823,220455571390504),(824,3186959),(831,8633787858466026315806),(833,1504245711217238030),(834,129206173704365),(835,842269348861263986),(836,3187043),(838,842257801975742578),(840,164380478373928),(841,517964540790104090),(844,102816753729651),(845,35737886392352),(846,91282533493061170858680334),(847,134702188085363),(848,3547439),(850,63225878364186),(851,3383607),(852,11806208973589243494429),(856,3547447),(859,3383611),(863,1058466323049865370),(865,134702725021810),(867,16443400371),(869,8634062628074497925234),(870,3547457),(872,224306345467980),(873,3318087),(875,130307833077937),(876,1288077324331507738),(877,648580473110888480),(878,463919145969901590),(880,7674777882601785966706),(882,932333094467477639),(885,132506587627693),(886,8486340030308973068315),(887,3514703),(888,7018293144695921463842028973703194),(893,106393515609144219029667872),(894,8855279426928939196531),(895,3514711),(896,3948067152569081397327),(897,11585037196439035723823),(898,1819489987075645487),(899,8080367507011749019670),(900,3514715),(903,886435798775146760898240577583),(905,8855504637148823773299),(906,17044175241230),(907,7505070978810781986962331767668786),(908,8782565635006665274859170459541533),(909,7505070978810781986970028349177906),(912,63779392602162),(913,8338874180054748971122),(914,3449191),(915,3481959),(916,8080637785666051260531),(917,8043708243432174190624),(920,716156463190515850),(921,1080969473349263407),(923,842269348122902642),(924,14765432946),(925,35738154893344),(926,13577312604387052888081),(929,481917599077490714),(931,14026473504),(932,3481963),(933,986376289995956366),(935,1860050425496748082),(936,463914196288266251),(937,14295474290),(939,83568722640946),(940,102816485163122),(947,8486488679886492393677),(949,72846451538350338552758387),(950,3383667),(951,1085496716705669265),(952,13577312604387119996975),(953,1053937981860438159),(954,52895744001406655141257242),(959,1053968763755814951),(963,515045622238861879591110434838),(968,79172488314896),(970,932351236409311377),(971,113259361591311),(972,1657386792527601681),(976,85772108693537),(977,119860794458144),(980,1080947480969535511),(983,837755298839748666),(985,105563586428961),(993,747772005199160331514836926478),(996,8043708259925788049435),(997,117658348617751),(1004,1504246261309063238),(1006,936862535503962271),(1007,11142315338119445266446),(1012,963872585039945786),(1026,7342801794834034060705374474338346),(1029,517972784979501082),(1031,1035914785915191329),(1033,120958292951208),(1037,343),(1041,517963990832963606),(1043,1657439569421631536),(1048,1080969475833340048),(1051,1504264403250921542),(1052,11142630616482445647886),(1054,113813011112078),(1055,11142342353119804121105),(1060,6420237140058287759494),(1061,12550594707),(1065,8486484160886587252763),(1066,1085496717980688523),(1067,114363102224523),(1068,131955220512800),(1069,463914195550068753),(1070,12886179873),(1071,1080990364070625361),(1072,12886081569),(1073,720663361822449710),(1075,14831714336),(1076,3416427),(1078,116562259992721),(1079,3547423),(1080,4021867640762111950892),(1081,1058448728514674830),(1082,1360143715536330794),(1083,8634112159971199967296),(1084,11806425149669892284448),(1086,11142869307262696292399),(1087,11142869350696626815023),(1088,72542633564303475236790304),(1090,47834259308566),(1092,11142315338119512449038),(1094,8043712770668483002454),(1096,1099006964422500490),(1097,132506923630800),(1098,7490080713748104462364),(1099,132506923581642),(1102,932341340871843994),(1103,3514721),(1105,3481935),(1107,3449143),(1108,932356186829086879),(1109,1562812296643174426),(1113,87421711769734),(1114,1612345298024710191),(1115,120959232483488),(1116,106115288629401),(1117,120410416455834),(1118,120409073991839),(1119,3481903),(1122,120407194820742),(1123,2398292923257224110102),(1125,3449175),(1127,9664602193),(1128,963857192078991494),(1130,106114617548960),(1133,932347937941610635),(1134,932341891634380959),(1138,842260551761551505),(1141,986391133402873998),(1144,102815008776326),(1146,842269348257251467),(1147,103371201069098900751310918),(1148,932341340804694166),(1149,132504104665263),(1151,986406526632845459),(1153,3416411),(1158,8486340029205837258813),(1161,132505715417264),(1162,8892371093803075444872),(1164,986375739971674263),(1165,1040445877024571527),(1169,3449203),(1171,132502963200105),(1172,986375740105891990),(1174,8634062630277010899082),(1176,1892438),(1177,128655344123947),(1178,1035947767102824487),(1179,869296994677686418),(1180,105563720646689),(1181,968387732895285383),(1182,2176945508470663233542),(1183,118208171532426),(1185,113812742193233),(1186,6862972516324592582815),(1187,102816753819802),(1188,968380033428299918),(1193,1918659564040838266886),(1194,6862832853051513225232),(1196,835670),(1198,933974),(1199,117657945956491),(1202,114363102060679),(1203,8633913992245169733770),(1204,1035911480333361176),(1205,10201079865),(1206,1585329197147226129),(1208,132505379938511),(1209,1058466322915647686),(1211,932333094467453063),(1212,129207784136843),(1213,1058466322848465038),(1214,8892393606303452627088),(1215,8670987616130876784779),(1216,124807925784691),(1217,72543482209186732198461582),(1218,132506923581610),(1223,134156593750236),(1225,96217938935951),(1227,8080642289266014240910),(1229,716156463526002822),(1230,8634062628074900676755),(1234,990912328639144083),(1235,118207768879242),(1240,96218677321870),(1241,1035921382918176814),(1245,8633913992245169840270),(1246,5903674262249739993222),(1249,8634067138824709456076),(1252,120409074057375),(1255,106115221397657),(1259,14630494237),(1260,114363102093451),(1265,1657386792527921231),(1267,87421510402081),(1270,114363102478471),(1271,106114684551225),(1275,132504104632497),(1279,5866771765803017691274),(1280,96768768434215),(1284,132504104468633),(1285,12322934004626561294410),(1286,87971601760395),(1287,10551893412126692425745),(1288,981886983818403975),(1290,12953321521),(1294,579425459774628592790428836040),(1295,14698586266),(1297,1504264403250921486),(1300,8892389113699881304268),(1301,3911169165215450349574),(1302,968361891486376071),(1304,986375739971551366),(1309,14832697501),(1312,175934746591292),(1313,8117436675131887034520),(1314,132504104468625),(1315,111838699712602522761609266),(1316,132506990485703),(1320,8892398117600668303566),(1322,123624987840968476690931730),(1323,130305953980587),(1324,116008611299462),(1325,16175161564),(1327,198465338834984),(1329,1058466873409265803),(1332,120409074057373),(1333,132506990739537),(1335,8892371088854870253727),(1338,87971601793039),(1339,1666452816124461106),(1340,12618090908207934595091),(1341,15772385453),(1343,106115221422129),(1346,15839404232),(1347,195166803951656),(1348,932332544577454225),(1349,932333094467485841),(1351,8670987639222433071242),(1352,113809252556943),(1353,1085496717511106767),(1354,569517707961641409315949715604),(1355,120410080764051),(1358,129757137756339),(1359,8855473062466562695215),(1360,121510666248348),(1361,106114416058513),(1363,1288077324331507726),(1364,788217906391629969),(1365,106115221397649),(1368,106114684543133),(1371,8080642292017880490119),(1376,1585329197416046624),(1383,103371643763920228542201935),(1384,134703127896224),(1387,120410953392282),(1389,8892118861434395500689),(1390,869290946491195534),(1391,1085481323206942862),(1392,1842004685268148230),(1393,1747432393037717551),(1395,120409073991837),(1396,1040428282691068039),(1400,1058466873409659027),(1401,8633913992795529773222),(1403,936862535235526815),(1405,8634058125027579117706),(1406,35738087718941),(1408,8670987648019868237962),(1409,106114214731921),(1410,106115020095641),(1413,932341891634348177),(1414,13356040359),(1415,109411608748178),(1416,188022327394329),(1417,12550750355),(1419,8523382166934332252302),(1423,968388282986668167),(1427,102815075917978),(1430,98416425255046),(1434,102816082509963),(1437,968376734960574611),(1439,8855274904080005603375),(1440,15385575412619813773371),(1444,1396179110363332646),(1447,120410080534685),(1450,1040445877024710791),(1451,1053963823470960778),(1452,1049465171377447046),(1454,927828394320977935),(1457,130304208887976),(1458,1540279456911474719),(1461,1080994218401956011),(1462,7600923336362504347663),(1463,164378196393990),(1464,106114953126063),(1465,788217906391597191),(1466,788217906391621767),(1467,986376289995923603),(1472,842260551761551502),(1474,87421443252359),(1475,792729753027223687),(1478,129207784399021),(1479,788217356300263559),(1482,131955220938833),(1483,16175161520),(1485,968361891486474387),(1486,1053944578930204827),(1489,134156526633132),(1493,71032730812578761746538634),(1497,65894390201300223350005895),(1499,96768768532615),(1500,12322888959833657434129),(1504,16376537323),(1507,1085469777194246313),(1508,13355929156955920621615),(1509,31133049948876930831212558),(1512,10201276503),(1513,14362542169),(1514,963883580156223566),(1518,127004197142558),(1519,8634058125027780444298),(1524,132505849626805),(1527,128657693171867),(1528,106114617442449),(1531,1058466322848104590),(1536,96768767614991),(1537,132506923434160),(1538,4746653365566915461945481910894726),(1539,70730646913613844503167147),(1542,936862535235526801),(1544,106115221414045),(1545,869289297358094489),(1546,1085481323139948679),(1547,932341341542989970),(1551,8671005660219421343883),(1556,1053945129088696492),(1557,16175038637),(1558,8043694749677467713692),(1560,120410080764061),(1562,8671010148973494280327),(1566,8855148803289835233310),(1567,120410617364555),(1568,8080516174183870578843),(1570,1396179110363332630),(1571,1035941169227751463),(1575,7637861857213501554830),(1576,4132543599405718667321),(1577,1396217599444803643),(1580,4219216619733198971018831429992583),(1583,15435423783),(1584,1085495067438088337),(1586,6125438744705404038538038238920710),(1587,106114684543121),(1588,986376289995956359),(1589,87421711753363),(1590,1396163717200396307),(1597,932341891634372743),(1598,1058466321506099357),(1600,102815075917981),(1601,747805852612901954708832616486),(1602,1058470171944280203),(1603,102816485187731),(1607,1751932692720738310),(1608,132503232192687),(1609,869296444989079705),(1610,106114617417881),(1613,1085473625216540847),(1619,35738154827808),(1625,8670987648569691291822),(1627,14765465781),(1628,88521356574736),(1630,16175169712),(1633,1085495067438227601),(1634,767614100101202774585883484187),(1638,1010267275124060900622499700743),(1640,916110389599664463393199587368),(1642,1823983689688825871),(1643,117276946628805965713367078),(1652,6493907013966452818001),(1653,932341891634348167),(1654,96768164479022),(1656,13208332681419566997551),(1660,16106790929),(1662,1035945575932190859),(1663,12886147129),(1664,86871619854359),(1665,10551893420373096783894),(1666,508942496047685664),(1673,747778050492341194612722188326),(1674,995410430440046736),(1675,8043622682736775626895),(1679,1085494517749522601),(1681,85771571175457),(1683,1842007985548001320),(1684,15839486109),(1686,13651108582384393183291),(1687,1824007880823758854),(1689,105563720744993),(1695,13208386729564038815791),(1696,128655343083563),(1697,981871590654828571),(1698,134156526633141),(1700,8855491099955487432747),(1701,1080963428250927248),(1704,105563720712225),(1707,1085496718316282025),(1708,8855473096552094556231),(1709,62128313196576),(1713,13825605713),(1715,106114483216529),(1726,708167595791243854139286085654),(1727,981886983817895994),(1728,14905478146905801613352),(1733,986376289995858059),(1734,932332544376094859),(1736,12322934004626561294350),(1738,864793393237540897),(1739,8671005660219421368459),(1740,105563317993505),(1741,927847086958428193),(1742,120410617389210),(1743,1035933478015516705),(1744,7084391984306607669281),(1745,869293695672983697),(1746,109412029908202684592807978),(1751,1035941726299480203),(1753,932332544376094855),(1754,968387730009702535),(1757,981890282486972449),(1758,927847086018904097),(1761,716152614832693382),(1764,1080983771161509969),(1765,105563317223446),(1775,1035907082286850064),(1781,842269349062525062),(1783,1080990361922691111),(1784,12886196257),(1786,132506923614408),(1787,96768432914478),(1791,12618036865013211848735),(1793,71032730812568315580629148),(1796,842260551828660366),(1808,846816881224440323224990384150),(1810,128650578813027),(1811,132503030800430),(1814,70730646913613845308473515),(1815,128656887840945),(1817,792727003308638254),(1818,93469629595694),(1819,864774697177841687),(1820,10201260055),(1821,1414190210337841178),(1824,85768014127131),(1825,10551749296938616569873),(1826,12765664863547799822362),(1827,103367400792108542871592982),(1828,132506923442376),(1829,12416622685),(1834,508942495779250208),(1835,10551893420373029634070),(1836,1085497266461343889),(1837,1085496715766096047),(1838,62870636662092568835793031),(1839,869293695673041041),(1840,58336906516566133531943047),(1841,3506368),(1844,72846304045474638944657577),(1848,1585329197415661585),(1851,1558295503815794717),(1852,1040445325121503367),(1855,8634058125027579355278),(1856,129754922918058),(1861,936862535235395729),(1864,106114953076896),(1867,1085463728806281351),(1870,129205166882955),(1873,16174653555),(1875,102815948423283),(1877,11142342363015744405542),(1880,1103488023457530016),(1881,65289410679054060817121415),(1882,132506923434153),(1886,106114885968032),(1887,1062978719843836079),(1890,932341340871843987),(1891,70730204160208885702017159),(1894,594273787889433070812320284814),(1897,986376289995923601),(1909,131955220480032),(1910,8855364983772758269967),(1911,70730204196259672953536647),(1913,4746653365566915461945483857084550),(1914,1035914782559625239),(1916,6774587279018832520536411041497158),(1918,4665464283660609374090963609321486),(1920,70730646931628243079741599),(1923,12322906976431257542670),(1924,7969808679346279465096),(1925,981890282084319289),(1926,1085496718316134569),(1930,1612345298024603689),(1932,8634112156672665083962),(1933,11142315362309506465839),(1934,129207046324394),(1936,14905446625006609326090),(1937,15436791923),(1938,986393881175244833),(1940,132506923630792),(1945,1058466322848080019),(1947,968380033428308121),(1949,968380033428332691)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568399 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15d43768c950f49 0x40c57086f70686 0xa940d781150222 0x660af81670622) (w 0x6409a8a0106a1 0xbb428988a71246 0x66000882f0622 0x1dc15f82590ad1)) (q (w 0x6415e86690372 0x6600082ed0622 0x86c1a7835311f5 0x229c25980770582) (w 0x640eb82ed0a26 0x2842cd40198002 0xa74376408f890a 0x59c66289350446))) (q (q (w 0x6bc405831102a2 0x1a8428988a704c6 0xa942928869040e 0xc414e8d7c81c3) (w 0x19a4131815103ae 0x38429288690a56 0x1b643c840318fc6 0x14ac33480311c86)) (q (w 0x6f2018c7e301c2 0x8fc40e81210d66 0x1774183834f191e 0x1f2405a8c471e36) (w 0x229c0d7839b1012 0x340c10386a10a26 0x12cc042852b0cd2 0x2d615280e103ae)))) (q (q (q (w 0x121472c85d50f0d 0x38413181d7016a 0x38401883dd05fa 0x643f1852b0cd2) (w 0x200cc001105e 0xd42018c0190b26 0x144c45384b31802 0x42628296816b)) (q (w 0x38615280190062 0x24d43c4831d0b1d 0x115a076c8530f92 0x1dc40e82a517ee) (w 0x1e424d80ed0966 0x144c2598725010a 0x187c2dc82a5035e 0x58c0af85dd02a2))) (q (q (w 0x3840eb87e302ce 0x15b400080190062 0xa7200cc0e103ae 0x14943f1886904c6) (w 0x74417683928063 0x46c00f881d022a 0x38600c80010622 0x214a076c1d100d1)) (q (w 0x54403586ed053a 0x144c4538263035e 0x46e152852510d2 0x1e2c404840d15bd) (w 0x21403f83cb05b2 0x1c5472b830f00ee 0x229c350811b0e86 0x14ac28982070cd2))))) (q (q (q (q (w 0x441780ed0fc6 0x207408a82a503a2 0x38400c81e1003e 0x1e2c17e80648237) (w 0x144c453806b10a6 0xa9407687e303c2 0x54400080e10236 0xbf41d640658032)) (q (w 0x144c4538b5d188e 0xfec01983e680d7 0x1214661846701a2 0x744407878b05fa) (w 0x5541bb4033803e 0xc1c78a8cd50422 0x31b41a8834f0936 0x1fc03580330446))) (q (q (w 0x1a8403b808b010a 0x81c38a88a70e4a 0x4540e881af0a26 0x1f8c032801f103a) (w 0x38408d85b901da 0x6400082a503c2 0x181c1e740018fe6 0x6608a81110216)) (q (w 0xc2418683cd04c9 0xd441ff85ab0626 0x1fbc3f68223094e 0xce2898725114e) (w 0x2141a88315069d 0x3c82032c0450446 0x1874025828b0cba 0x42c08881b50c7e)))) (q (q (q (w 0x6e40268a228097 0x1940dd404d8102 0x19643786b1036e 0x2a3a035c8fb0fc5) (w 0x2a44050845d098a 0x10c21086bf17ee 0xdc44f7834a8103 0x1ac430e863f058a)) (q (w 0x3863e78223040e 0x3b604686570ce5 0x1f8c070811b801e 0x1f143e6816b17e2) (w 0x407f80d70392 0x3860a880bb089a 0xb2414f86611999 0xc441b88875028e))) (q (q (w 0x88c1a78351064e 0x2fc40b587e30266 0x1f143e787cd0fa6 0x1ac435080011512) (w 0x5442898725040e 0x1f144aa81ca8267 0x1dbc09941358002 0x2046a180e10b72)) (q (w 0x2a2c22680bb026a 0x15cc659408182a2 0x2fdc24980a10c26 0x28ac69640e18d7e) (w 0x4ce2c28931022e 0x234307832f05f1 0x196438f86750aee 0x8ec1108a7f0cbe)))))) (q (q (q (q (q (w 0x4cc622835106a6 0x5a40b58bf10fc6 0x2f7418880e10f9a 0x1ac42dc80810b0a) (w 0x4d42898923040e 0x544545844d0176 0xbac03340818002 0x35c08d40678142)) (q (w 0xb141d680e1808a 0x98c1118f1b0c7e 0x1a843e78bf10fc6 0x2ec09a82070d62) (w 0x404087d1089a 0xdba099c1511516 0x1eb402a815b00c6 0x22ec14e8a1f0786))) (q (q (w 0x35c07087df0442 0x21a410386a1089a 0x40a880bb0a4a 0x1563f182630b0a) (w 0x35e26d835314fd 0x2ec0a880310269 0x1c7c0894031889a 0x35c031865f127a)) (q (w 0x1f0c3ef82390442 0x149443482070d42 0x2c5a031c7e30002 0x5640318077143e) (w 0x15401887ad02b6 0x2ec09a804300ce 0x2a2c00087d1089a 0x24c2018c58502a2)))) (q (q (q (w 0x17c42fa40558576 0xb642bc850d1792 0xa4416e821100aa 0x34bc381871d0d46) (w 0x1f7c11c82210692 0x11341cd80e10f86 0x21a4103866b0d42 0x161400087d10a4a)) (q (w 0x1563f1816b02d2 0x24f4188871d0225 0x8e411080d71a5e 0x81c35087c30fbe) (w 0x5ac000852510d2 0xed415640638fc6 0x15403180ed0442 0x5ac5f887e304c6))) (q (q (w 0x161401887cd02d2 0x1a8404087d10266 0x2ec09a82070d62 0x40a88a8b089a) (w 0x25ec1248b0c8063 0x2841758b0b0b46 0x219c57840558546 0x25ec4b98a9108d6)) (q (w 0x22d42ce87ce80c7 0x1c943f18cb30ae6 0x1541e280010a26 0x2dc0a0405580c6) (w 0x108402a8795013e 0x18e13086a480ab 0x22040c0010fad 0x6543a9886d12ca))))) (q (q (q (q (w 0x12542ee8d970143 0x3fc02a87f30b8a 0x204545879501d2 0x16042358e8a80ab) (w 0x474516802d0fd2 0x3ac463340d7918a 0x35c40583871ace 0x19c3f1882f0afe)) (q (w 0x24dc3ca80b70086 0x1d1a06bca8b0302 0x4745168b550fd2 0x35c24a880b118a) (w 0x1f8c04087951516 0x20bc018804300ce 0x2fc43f1406780aa 0x27643d782a081af))) (q (q (w 0x1fb404d80091166 0xec41a9834f0446 0x35c10386b10fd6 0x2a2c07480ff013e) (w 0x38ec543409b8f2a 0x12419885c10af2 0x185400880ed043a 0x319c1e582c51112)) (q (w 0x98c3a18307061e 0x1e5407f809b1016 0x403380d70102 0x19ac35886a1089a) (w 0x2ec2928869040e 0x4602a882f0062 0x108408380af0281 0x60479981c88063)))) (q (q (q (w 0x2ac587897a8093 0x12400486e512ee 0xfdc4dd40498086 0x15644e80af1d8a) (w 0x1dc50a88890fe5 0x20bc10386a10396 0x20402480550fc6 0x250c20140678086)) (q (w 0xb4092879b103a 0x231437289770156 0x19c0a8880b0137 0x1f8c417852b113e) (w 0x10c040804900aa 0x125450a869c80cf 0x1543f181cb00ee 0x21f2070c0430092))) (q (q (w 0x227c04d83b3058a 0x1f8c10386a10a56 0x1254021804900aa 0x81c350806701c2) (w 0x19e0408049105e 0x5440e48c530761 0x2f431f409b9016 0x1fca05ec2631e36)) (q (w 0x2bc0e680ff0b8a 0x88c1f18b4881c3 0x245cd87ba81db 0x10944128e7701da) (w 0x25145d98f1d081a 0x1c243f185cd1e46 0x3b610386b10a56 0xa5c34485310c91))))))) (q (q (q (q (q (q (w 0x4b42b9857709e2 0x18e440e88251a5a 0x11343f980ed0b0a 0x144c491852b113e) (w 0x20400885b901c2 0x26c3f940ed80ce 0x81c35887e30227 0x20407680e1105e)) (q (w 0xcec21e807281c3 0x164c1b38a430162 0x2edc5b8802d1822 0x24dc004819516ea) (w 0x3b1413980a3039a 0x1ce24a889d015e 0x304439c8a7b1925 0x160417a852f17a6))) (q (q (w 0x33e43c940b18bea 0x177c038864081db 0x3b409ac2970267 0x4403985dd0162) (w 0x1ce070808100ce 0x2c644e812f00a9 0x2f41628ab105e9 0x1a843f9879310fe)) (q (w 0x20bc41587e3040e 0x20403380110162 0x38424a80e100e6 0x3c0402e80548023) (w 0x285430a405d913a 0x28c004406784c6 0x29244b940739d8a 0x2c654985470bbe)))) (q (q (q (w 0x38649f8b730011 0x3be2097cf2311fe 0x13bc2388ac10792 0x3214097414189e2) (w 0x317c3f1412f898a 0x1ac43f9863b025e 0x219a097c081040e 0x51e6c58a63172a)) (q (w 0x48c6bf80c90391 0x96400488591e76 0x131405185331602 0x3a4410b89448193) (w 0x5bc4bc897e82ab 0x20426280c902aa 0x55604e8adc8193 0x3c8c008812f0191))) (q (q (w 0x1314008812f0852 0x4be5ba80088193 0x2e542c08bd316ee 0x1c74523415582aa) (w 0x43c130865d0c86 0x144c49185c50d4a 0x9452c41578622 0x5440e481cb0a4e)) (q (w 0x5543f1822102ae 0x14bc3f9863b0436 0x81c44f86b10c4a 0x20742dc81470a56) (w 0x32431c80810b0a 0x2b445e041478022 0x5561448d570432 0x1c0c284270e51))))) (q (q (q (q (w 0x3240aa814682af 0x14945a08dc8828f 0xdcc60841598a5e 0x20442c082f50402) (w 0x1bbc44f862502b2 0x1f5c3f983110a56 0x4431c8001103a 0x3240aa81470192)) (q (w 0x1f8c07580e08193 0x81c35887f30136 0x4064882f0fae 0x3243eb899d1e46) (w 0x207a070c0010022 0x3c1c22a84b10b12 0x259c5798077058a 0x14ac37784710436))) (q (q (w 0x51e419850f0e8a 0x51c50680ff0b89 0x18ec3f188d51022 0x81c35887f30136) (w 0x384000882f0fae 0x1712070c0c90022 0x356c2388ac10402 0x51e295889f0dde)) (q (w 0x20ca070c63901c1 0x20743f98811028e 0x1f8a070c01101c2 0x1fcc04d814780d2) (w 0xecc5ae883882b3 0x1a8403487e3148a 0x20bc00087c5040e 0x81c358815880d3)))) (q (q (q (w 0x3240088069105e 0x50440e406981c2 0x4440840c98bba 0x30441b28a4281c3) (w 0x16e430180c88283 0x14ac44f84710dde 0x22dc0a0821882b3 0x14bc0ac87c10e72)) (q (w 0x3bac41588331582 0x204034801101c2 0x1a424a852b113e 0x4d62c9813481c3) (w 0x3820a0c1330851 0x14a070c069026a 0x1f8c4998135858a 0x2f4c0f285031606))) (q (q (w 0x22dc3058eeb0432 0x14ac44f86250a5e 0x4404085dd092a 0x19a008c06901c2) (w 0xef42da40e18446 0x19a0adca511386 0x158a0afc7e7188e 0x17745e984c70a5e)) (q (w 0x4603480111412 0x3c8c65980af03b5 0x25b43c94069898a 0x1a431c8bd302c7) (w 0x7ec28787111066 0x596008808103fa 0x1a9420682591e39 0x1f04412815d1cee)))))) (q (q (q (q (q (w 0x59e295870917a6 0x1fca0b4c6fb0809 0x14ac44f816902ce 0x440fb81fd03f6) (w 0x23720b2c08102ca 0x17bc78d416796e2 0x59c3f18bc91a7e 0x183c3138d451122)) (q (w 0x1c9410386a10aea 0x149443485131246 0xa1c41983110086 0x2040b287f3105e) (w 0x70448d800882cf 0x15d4293885f0302 0x189c390860f0926 0x131c235852f0c86))) (q (q (w 0xc440b38bd30b02 0x7f40fd882f0fe6 0x144c49180110102 0x1f8a0b3c04302ca) (w 0x202c20681698fba 0x180c0ae8e7708d6 0x1c243f988250f82 0x20bc0b3815d8a56)) (q (w 0x4404081f702ca 0x162c1ab8b4882cb 0x124c39086130c52 0xeec1e2875d09d6) (w 0x1eac49f84f70832 0x18e4412882b14c6 0x2f4c18886030a72 0x16e440887f30f82)))) (q (q (q (w 0x81c358852b0dde 0x12ec29785131246 0x2e542c084ed0bea 0xb4c11182b082cf) (w 0x1efc3bd87bb00fa 0x7ec0b3416b8f6a 0x4404081fd03ee 0x15d4143416782ca)) (q (w 0x1fcc5e9831114ee 0x144c491882f03f6 0x59c2fa852f0b02 0x4404081fd172a) (w 0x17745e9416582ca 0x14ac44f816302cf 0x4404081fd03f6 0xa5a0b1c83302ca))) (q (q (w 0x131409941658b26 0x5be0b1813382ca 0x2c43228aa11e51 0x7dc2ef81650b2a) (w 0x2040b1816f0022 0x1c44188874e831b 0x14bc31386230fe6 0x5942b98a5b1782)) (q (w 0x5bc24a801103fa 0x5960c6808102c6 0xcc20b7c2ed11b9 0x248c3098493187e) (w 0x202c0a884e30a26 0x133c0b787e304c6 0xa240218f23050a 0x2bc2cd418d8622))))) (q (q (q (q (w 0x6340ae40af85da 0x2040fb882f0fe6 0x5760b281630022 0x1a842c080bd0f25) (w 0x1f8c3f9882b040e 0x17747168bd302de 0x594417828902ba 0x2040fe81fb02c6)) (q (w 0xb1449340bd8022 0x98c78d8d3f0606 0x8dc5e388fa82bb 0xa241768af30aa6) (w 0x1eea0b7c16502c6 0x202c2fe815d0336 0x7dc417816f0fc6 0x144c39282070d42))) (q (q (w 0xc44295889f0c46 0x2040fe81630fe6 0x57605e81650022 0x5be0948acf0f3d) (w 0x20740b7849302b5 0x1604395846b0bba 0x188c297815d02ce 0x2f429586ff113e)) (q (w 0x7dc0fe81fb02ca 0x2f60b180110102 0x1ee20adc28717a5 0x4b448a821917d2) (w 0x17f440e85010336 0xf43f186391016 0x11ac5aa8d1f015e 0x11340ad84c70b02)))) (q (q (q (w 0x7f41448585105e 0x7dc3f9831102ca 0x20424a801103f6 0x2f4a01ec163017a) (w 0x11cc3bc40af8c72 0x124c40e81290f3e 0x16042a089c30c72 0x188c29780af0e56)) (q (w 0x14ac37f889f007a 0x7dc0fe81fb02ca 0x58c05e80810022 0x1cc508889c8023) (w 0x26c3bf863a807b 0x26e3f982070d62 0x29da057c2330d25 0x45c00d40bd8622))) (q (q (w 0x156c30e849b017e 0xb843c7875119e2 0x88c636880d1ab2 0x6743c9401b8d62) (w 0x1bbc103801b1022 0x6e28987250a56 0x33c436e81170935 0x3ac09740bf8ea2)) (q (w 0x4a65bb809b0fc6 0x216a096c2eb0fc5 0x4be3f38781167e 0x88c3f98067105d) (w 0x20941fc80ae80cf 0x2be40e85250fe6 0x1f8a0aec2790fc5 0x8c43f140ad815a)))))))) (q (q (q (q (q (q (q (w 0x2a605487e282c7 0x2122059c2a30165 0xbb43f141658546 0x5be151828282cf) (w 0x1f8a0c6c2a305fd 0xb943f1419584ee 0x27604e87e28337 0x1f8a05cc2a30171)) (q (w 0xb9c3f1419d856e 0x6c615a87e2835f 0x8d20dbc2a30601 0x22a43f141bb8546) (w 0x7064d887e2837b 0x1f8a0ebc5990fc5 0x2eac3f141d9966a 0x78643987e283bb))) (q (q (w 0x1f8a0fbc8f90fc5 0x2bdc3f141fb976e 0x84e4c987e2840b 0x1f8a113c24b0fc5) (w 0x31043f1423198fa 0x8d664d87e28467 0x1dca11bc2a31a95 0xa8c319423b8546)) (q (w 0x9061518296847f 0x1f8a123c8d50fc5 0x24c3f14249990a 0x92e47a87e28127) (w 0x1f8a12fc6870fc5 0x2aa43f1426795d2 0x9ce1518c0684d7 0x1f8a13bce030fc5)))) (q (q (q (w 0x7943f1427991ba 0xa0e72e87e283cb 0x30a2143ce5b0fc5 0x3afc3f1428b8546) (w 0xa6e73487e2852f 0x1f8a06ac0d50fc5 0x3a5c3f1429d8dfa 0xa8673c87e2853f)) (q (w 0x1f8a152cecd0fc5 0x2e3c3f142b5956e 0xaee53787e2856f 0x1f8a15ecc7b0fc5) (w 0x32443f142bf982e 0xb265c387e28583 0x1daa116c22d0fc5 0x3c043f142d38546))) (q (q (w 0xb7656d87e285b3 0x1f8a170cdaf0fc5 0xa8c17842e599d6 0xbae151832285cf) (w 0x1f8a176cc350fc5 0x74c3f1401d803a 0xbbe2cd87e283a7 0x1f8a178c7370fc5)) (q (w 0x106c3f142f99bd6 0xbfe3ba87e285fb 0x1f8a171c2e30fc5 0x28c3f14197832e) (w 0x5e00b87e28147 0x1f8a014c0290fc5 0x2bcc3f141938326 0x49e09387e28603))))) (q (q (q (q (w 0x1f8a183c4cd0fc5 0xd8c3f141018202 0x41e08387e2862b 0x1f8a18ec4450fc5) (w 0x3c343f140318062 0xa8e15184d28647 0x1f8a047c08f0fc5 0x13243f140b5816a)) (q (w 0xcbe60687e2865b 0x1f8a02ac0550fc5 0x1743f1407380e6 0xb7e16f87e280bb) (w 0x1f8a075c0eb0fc5 0xf43f141a5834a 0x1b603687e2807b 0x3c8a199c01f1039))) (q (q (w 0x8c5ac433b803e 0x3c8c27d402381a2 0x7c0e889371822 0x25ec234803d0b96) (w 0x1b94015802d1c6a 0x3e40838073039a 0x20400881d10cda 0x1b9463581c28057)) (q (w 0x307c4cd81cc807b 0xca4162861d00ee 0x34600f81d10dca 0x1e546cb80e90141) (w 0xb9a07cc0491516 0x7c07c81d101a2 0x1ac43f982230c76 0x744040802b040e)))) (q (q (q (w 0x29460f402b8022 0xf40f487ba81a3 0x3e401ec1ed0f16 0x7c0e8802b1e46) (w 0x2f42015c0110102 0x3e600486dd023a 0x3e2083c06d03d9 0x72c0e680ff01d2)) (q (w 0xccc0e8855b00ee 0x35c5ca810701f3 0x440e8852b0dde 0x151452141078102) (w 0x7b60e887a10387 0x20405181071021 0x2c146d141078056 0x20421a1cd6705cf))) (q (q (w 0x31b41a18bd3017e 0x1ac439287f30c76 0x7c0e882070a26 0x88c04080110666) (w 0x1ac431d801a817f 0x6e1118207025e 0x240f48c690f69 0x2f2a097c1d10f0a)) (q (w 0x7341948077058a 0xccc0978009023a 0x1ed2097c1d116ee 0xb145e58efd03d2) (w 0x2d3c0e5832900ee 0x7440978427030a 0x2fc5ca81ed0666 0xac2dc80810022)))))) (q (q (q (q (q (w 0x70c3dd40bf820e 0x4be0e887a503ce 0x24a42a2813f0351 0x7a43dd8173139e) (w 0x2fc0978ed30f16 0x2fe040801103a2 0x359c00881d105cd 0x1bbc203413f8102)) (q (w 0x144c29587111196 0x6a0c2cbd30a1e 0x7c0e88185027e 0x2fc41580110666) (w 0x4cc01585b9020e 0x2834609895e8037 0x1e6a015c01f03a2 0x2c440e581cd1232))) (q (q (w 0x1f9c6c883c900ee 0x10c02a40bf8fe2 0x15d405e405580ba 0x4a409787f301f6) (w 0x1760e885131246 0x37da05fc0bf0fd9 0x86207dc12d013a 0x182c07d81ed03ca)) (q (w 0x91c0a3828500ba 0x204075801b105e 0xcca02ec01103a2 0x51c02e805507fa) (w 0x20400d801103a2 0x384769812e80bb 0x2040e8805d105e 0x3ee3f980110036)))) (q (q (q (w 0x10c0f68b7700bd 0x3ec040801103a2 0x38454f8052820f 0x7b450480bf04c6) (w 0x144c29588cb0dde 0x4419981d1020e 0x6c417805d0102 0x3843c040bf81f6)) (q (w 0x38629586ef1772 0x1e540748cfd0141 0x74403340a19516 0x26c05081d1007a) (w 0x20400d805d017e 0xf600881d1003e 0x74404d860b1cbd 0x359c00d801100ba))) (q (q (w 0x440e88a450102 0x104c03e868280cf 0x19c070881f0f16 0x1bbc0e8803d02be) (w 0x4419980bf0a56 0x6e00d882f00ba 0x74426d806d1a01 0xb7c1a983110666)) (q (w 0x125400880010f8a 0x5cc2b340018036 0x1b42b287a0807b 0x40e880d7092a) (w 0x2ca000c0110036 0x1d2c634803d0182 0x72404b8a30807b 0xd4c62280ff039a))))) (q (q (q (q (w 0x7c3f981570762 0x6c24a82070d62 0x17600881d10102 0x2ddc0db8e610011) (w 0xf402e87a10652 0x12400085cd02aa 0x6c24a815703a2 0xf6008801f0102)) (q (w 0x6dc0e689ff0391 0x311412680ff0056 0x74460883531562 0x17340aa87f3015e) (w 0x81c35881d10002 0x20400d8495003e 0x18a015c011007a 0x43c0e4865d02a2))) (q (q (w 0x1ac4089403d81fe 0x20bc04081d1040e 0x125400880010056 0x34b41c840018036) (w 0x2c3eb40118ae6 0xb14676401b8002 0x1ac45a4869b0436 0x7cc18e402b840e)) (q (w 0x19b4015896b0093 0x2342ea879880bb 0x11c12c86710b9e 0x21d41a88cd7001e) (w 0xb4443c82230c3a 0x1b24188844d00ba 0x1ac4350850f0e8a 0x11c08d4063840e)))) (q (q (q (w 0x187443a835118da 0x16ec02482d10446 0x1ac4031833303e2 0x11e410387c10d42) (w 0x2094419882b0622 0x113403487f31006 0x131400d80010016 0xb6c04e879280c7)) (q (w 0x21c2033c69b0056 0x754251838b0b52 0x12ec0338149194e 0x16e41c78eeb0bea) (w 0x20cc40884711056 0x81c335850f0e8a 0x1b440878a5480d3 0x20942038269081e))) (q (q (w 0x282c1e4840d169e 0x1bfc034833310ba 0x11c429587110dde 0x2044419882b0a1e) (w 0x403187f31006 0x6740e740638036 0x24fc3528151172e 0x28c12c8f230fe6)) (q (w 0x1314031823f130a 0x440140638036 0x1cc0fd81cc80d3 0x1aa416282db1972) (w 0x143c364866d0d36 0x20940fc803080db 0x1f041c684790db6 0xc6036896b0092))))))) (q (q (q (q (q (q (w 0x7bc0398b850f55 0x401881d110c2 0x20cc03487f30036 0x176c3cc808c8063) (w 0xd44338873f001e 0xdb41308cd70cca 0x11dc35086b10716 0x18541ac83550e8a)) (q (w 0x143c103835f0c3a 0x400582d11caa 0x17a036c833089a 0x34404f87ab0232) (w 0x7c430885d03de 0xc462f806d03a2 0x43f980691056 0x1bbc07c40318036))) (q (q (w 0x474459405f8a56 0xec13581cd17a6 0x1f043c98cb9013a 0x16a414a887080db) (w 0xb6c2f9873d0db6 0x56425d806d0176 0x143c77585f50e8a 0x11c400088030b72)) (q (w 0x6c03188331022 0x11c402f80311056 0x28c40888331056 0x200a02fc0310036) (w 0x1ce000806d871e 0x1c94636849b19e1 0x20c10385130d62 0x1cc1998bcb0112)))) (q (q (q (w 0x20ac62f847105a2 0x1fcc40188111066 0x16e4000803100be 0x50c102403180c6) (w 0x218c4de8d2280bf 0x7440f787ab05ba 0x964162827880e7 0x11ac1bc89d70ca2)) (q (w 0x69402f88250f82 0x440187f3047a 0x17d417987d880bf 0x3dc3c984730b02) (w 0x1bbc1e485070ad6 0x219c4c7407d8a56 0x10a40a2807108d6 0x16e4289872500fa))) (q (q (w 0x17c40883c90bbe 0x2074401882b00e6 0x6c00080a30bba 0x17e018828900c6) (w 0x169c44984811be9 0x20ac28987250b1e 0x1c94678895c80e7 0x317c03988110a26)) (q (w 0x9042b980631056 0x119a018c03100be 0x17e242809f0286 0x402031c16d0f65) (w 0x71a039c8631336 0x3645b7407d8292 0x11c007828d04da 0x21d45a4834b069e))))) (q (q (q (q (w 0x3342023c2230c3a 0xe2c5a48389043a 0x68402387ed0622 0x3c329404785a2) (w 0x88c30e8c6d06a2 0xdd412d8cd10cb6 0xe7c1ac8355051e 0xc4419982d1008e)) (q (w 0x2062498522808f 0x218c3c088b3060d 0x1f946ca81eb03e2 0xbfa041c1d10002) (w 0x3fc4f3408d82a2 0x23e078808e8137 0x1f02050c1f905b9 0x174015814915fa))) (q (q (w 0x16e4103866b1006 0x1fcc3eb866d0002 0xae0008031009e 0x17617e81f300e5) (w 0x2044419807d00cd 0x200c3eb85850b72 0x1fcc103866b0a1e 0x4018804f0056)) (q (w 0xe2411c82288057 0x1cec34d8b490716 0x19e18882070d62 0x4018804f0fad) (w 0x274046826a80e7 0x200c03ec1d110c2 0xac03980010106 0x11ac22180108057)))) (q (q (q (w 0xaec2b788251452 0x130429785450a92 0xc8c10c895914b6 0xc7a008c5850512) (w 0x43c35b876d051e 0xe9411586c9022e 0x25f2046c38d0622 0x2c42a08811031e)) (q (w 0x3912057c7930bbe 0x2bc41283f91156 0x14bc046896b0142 0x8644ac832514b6) (w 0x16142dc82890646 0x1a400887c1071a 0x1cc01580310fe6 0x17471c8dca8023))) (q (q (w 0x28409b408d8666 0x20c188808d0f66 0x1cc01580010022 0xd541c580e68023) (w 0x3954682851306b2 0x16142dc80691066 0x1fcc18880110062 0xe8415583a28057)) (q (w 0x279c0a885fb0d4a 0x1ac407f810f1692 0xc44199820709b6 0x197424c861280e7) (w 0xd4434482210aee 0x96c04d82110cb6 0x17ec1ba828f02a2 0xd54358866b1246)))))) (q (q (q (q (q (w 0x81c289839f06b2 0x1a43f9831100e6 0x16e43eb802b0666 0x4018804f0b0a) (w 0x8841a8402b8022 0x189c5e0404f822e 0xc4428989230c1e 0x1fcc00882410ae6)) (q (w 0x7e44af40118056 0x4424a80308057 0xc60c081f68023 0x20e0008083076d) (w 0xe3428f82d51129 0xbc31781bd121a 0x7dc004815102e6 0x86c1a880ff0062))) (q (q (w 0x141c401804300ae 0x248c10386b10002 0x113418880110a26 0x13a4779402f8cda) (w 0x1a940a881f7005a 0xbc16c82591cfe 0x2f2016c0110cda 0x1892017c5131246)) (q (w 0x20ac2ba802f0a5e 0xb42878711105e 0xb6008801b0fe6 0x3c943a58731026d) (w 0x744075899d0426 0x3fc0a8805a805f 0xc60e881cd0396 0x1dc04e8b950aa9)))) (q (q (q (w 0x1bbc38b871b0062 0x7c28989230a56 0x20c02a802f0622 0x400d802d03a2) (w 0x12b4414402d8022 0x19ac013862e805f 0x9e1888011040e 0x99433783130ccd)) (q (w 0x3aac14680130063 0x16ac32783550952 0x1f943f888810446 0x1fb478c84a70fde) (w 0x1a8428786c90002 0x144c4918725040e 0x2f2202bc02d0022 0x21dc3878f1b0bde))) (q (q (w 0x16e3fd87ff0ffa 0x2d22046c011105d 0x17f41118f1b073a 0x34a449a40af8622) (w 0x84411085d51a5e 0x39541498eab07e6 0x2bc414890d05a2 0x202c2fe83890716)) (q (w 0xc4402d808d04c6 0x1d14364800100ae 0x81c35886a10a1e 0x149443485130e4a) (w 0x1f9202bc02d0022 0x81c350800100b6 0x149443485130e4a 0x179202dc02d0022))))) (q (q (q (q (w 0x135413286130656 0x16ac08b810f1d56 0x1fc40198223116a 0x1fb478c84a70fde) (w 0x248c39282070d42 0x16c01680110a26 0x1b24023882c8067 0x19ac35886a10a1e)) (q (w 0x442898923040e 0xccc019805b005a 0x26c77a404780ae 0x202c057848902a2) (w 0xccc019804704c6 0x81c35886a100ae 0x1f02016c05b005a 0x25ac3eb838d00ba))) (q (q (w 0x19c0008177004e 0x1a43f980338b0a 0x46f84047805a 0x18c6cc4057808e) (w 0x16e04e81d10426 0x4041807d00ad 0x1f5a023c04700d2 0xb6016800102ee)) (q (w 0x1f0403b81f30395 0x1b2416888890c96 0xe3410386a10a1e 0x202c0a8883306be) (w 0x440238069105e 0x10d2016c7f3005a 0x36740d484c301ea 0x8744a940578a8a)))) (q (q (q (w 0x3aac1c4838b021e 0x202c2fe80450912 0x1a8441782e904c6 0x81c3588311009e) (w 0x11616883330022 0xe841a6809b0fa5 0x202c2fe848902a2 0xc44022882d1a92)) (q (w 0x81c35080690fe6 0xb60168011008e 0xb6c325404592ba 0x11e0cc80491972) (w 0xe3436d81f91481 0x1b2402a80470f82 0x2c00887d70a1e 0x2212023c0010fe6))) (q (q (w 0x14bc100840d0102 0x189423883c91416 0x20ac77588110772 0x1c440348045008e) (w 0x4429586ef0a1e 0xb4443f40459066 0x1a84401882f008f 0x40228011040e)) (q (w 0x1d2c1fe40459066 0x37c402d805510ba 0xccc0e880010022 0x11c4014045808a) (w 0x11400082070d42 0x12544198011105e 0x8c745402d805a 0x412011cc61090a))))))))) (q (q (q (q (q (q (q (q (w 0x20bc41585750616 0x2c2f580270716 0x21a439280690002 0x1fcc28989230a4a) (w 0x1f4019802d0022 0x6c3f980690002 0x4ec36b856a8067 0x38d416c8b0d040a)) (q (w 0x19b47168df70382 0x177424a82890022 0x1743d54045805a 0x20ac40883c91622) (w 0x207424a852b0dfe 0xcc00d80450bba 0x14dc29c8c50808f 0x11cc2c885f50b02))) (q (q (w 0xc0405087930436 0x1c941628a410e76 0xf2457e838d0d92 0x20443e0850f0a26) (w 0x43f980471056 0x1a414485eb0022 0xb42ee881d092a 0x116019801b008a)) (q (w 0x7340e58b9d1365 0x7443eb849500b6 0x2c1448011008a 0xce019802d0002) (w 0x32a011c09f0045 0x1d440448ae30712 0x8c6368811072a 0x317c01d81f5103a)))) (q (q (q (w 0xb2c16382c51056 0x204201dc2cf0f26 0xc3c2ee83950046 0x29042fe8cd703f2) (w 0xec3e0838d0d52 0xb3c3ef80af0f26 0x21fc62f882b058a 0x1fcc00d80690002)) (q (w 0x1b240198d41105e 0x19ac35886a10a1e 0x8e0168011040e 0x311465c803d0e09) (w 0x207402786310d36 0xf618882070d62 0x15c1088d2f1049 0xf44b5835903e6))) (q (q (w 0x54431c881d009e 0xc44405838b0712 0x1a4000800b004e 0xcc41787f30036) (w 0x8c00882070d62 0xf601184950332 0x1f041c680270929 0x2c3f98023007a)) (q (w 0x1f7a005c0690002 0x1a8443f8c5f0076 0xb4103866b0d62 0x8e0088d410fe6) (w 0x1cc188839f0bf9 0x1fcc42e8023092a 0x4008800b105e 0x600d803300d2))))) (q (q (q (q (w 0x2bea005ca5f0b5d 0xdac0004011980a 0x131412482808037 0xdfa011c00102ba) (w 0xe0c28f8027849e 0x5742e98023000a 0x2011c001098a 0x8c401802d8816)) (q (w 0x90c1e384f88047 0x14e429b84a307de 0x20dc6ad8ac10262 0x33fc3e0847113c6) (w 0x228c13f88331022 0x157436487110e8a 0x34cc000839b0a1e 0x1754573840d0842))) (q (q (w 0x57426282970ba6 0xce00080230736 0xee000815d03a5 0xec40880c91ab5) (w 0x141c5738d331066 0x1c441cd815d0b72 0x42ae88a30a1e 0x8e01980231056)) (q (w 0x152c4068a0f0f1d 0x6c41528127172a 0xebc0a8819d025a 0x53414e81390702) (w 0xce0008041003e 0x2c4c01ec69f1745 0x40198ea706fe 0x217c304878c8067)))) (q (q (q (w 0x11ac230832f081a 0x191429785f51ce2 0x22ec56b871307a6 0x4791850f0e22) (w 0x11a43898250808b 0x241ef80ad056a 0x11e00081950312 0x3c8c02380451065)) (q (w 0x191a022c02304b2 0x367445d86c70e26 0x40be8a690a8a 0x19142978858808f) (w 0x20ac12c83030baa 0x295c54e4049905e 0x30c453485451b3a 0x122027c00102fa))) (q (q (w 0x13a022c023008a 0xcc0228d33008e 0x116011820710de 0x9a023c1d30001) (w 0x20440c48ac10a5e 0x143c38880010706 0x45738d331066 0x21bc0198045008e)) (q (w 0x2013c023040e 0xe0c000404595ce 0x20f403b8aa68093 0x16e18b800080ab) (w 0x202ec3190001 0x9f4000406384ea 0x1a60ae800080cf 0x2039c3970001)))))) (q (q (q (q (q (w 0x624000407d8316 0x20e0be80008103 0x2044c1870001 0xdf4000408d8306) (w 0x2760bc80008137 0x2050c1710001 0x5d400040af82fe 0x2f61bf80008177)) (q (w 0x205fc3850001 0x6c13640c18702 0x32e0a680008193 0x2068c1950001) (w 0x23ac00040d791e2 0x3864d2800081b3 0x2073cb130001 0x22f400040e983b2))) (q (q (w 0x3e6593800081eb 0x207dcb810001 0x77400041018b8e 0x41e0f08000820b) (w 0x2087c17b0001 0x251c00041139676 0x4664258000822f 0x208dcc2d0001)) (q (w 0x6c6414127952e 0x4b611880008253 0x2097c2330001 0x92c000413191ca) (w 0x4e66d080008267 0x209dc25f0001 0x1a64000413f8d1a 0x51631680008287)))) (q (q (q (w 0x20a4c2770001 0x3a04000414d84de 0x55e143800082ab 0x20acc28b0001) (w 0x354000415d8d86 0x57e370800081ab 0x20b6c1a70001 0x29a400041719d3a)) (q (w 0x5d65c6800082e7 0x20bbc01b0e31 0x272400041799c12 0x5f6391800082f7) (w 0x20bfcea70001 0x1d6400041819a2e 0x61617080008307 0x2020c0410001))) (q (q (w 0xbb4000418785d6 0x7600e80008313 0x20c5cc810001 0xbc4000418f8a32) (w 0x66617c8000832b 0x2072c0e50001 0x65c00041a185c6 0x5e00b8000832f)) (q (w 0x2014c0290001 0x64c00041a591b6 0x69e0df80008327 0x9ea0d4cc870001) (w 0x215400041b18036 0x6f610f8000836f 0x2053c01b014d 0x4f400041bf862a))))) (q (q (q (q (w 0x12e00d804a8003 0x86200dc01b00c9 0x11d432340658382 0x151445d8d9d16d6) (w 0x5da09ec08302e6 0x1f0436882931a4e 0x81c08a81211006 0x175c2ec850f0d92)) (q (w 0x207402a840d0b82 0xb445d85830bba 0x15743a4820710de 0x1540a883dc80ab) (w 0x21bc09e8259105e 0x9c3eb8833040e 0x11740be40558046 0x66c15e819900e6))) (q (q (w 0x34406581830432 0x1f5c08a845682e7 0xb220bbc81d0a0e 0x17740bb4183835e) (w 0x11c013805502ef 0x154013817680ab 0x34cc09e804480ab 0x9c011801f0082)) (q (w 0x13c699402380aa 0x8c02a801f0082 0x9e00f80408047 0x8c01380451a65) (w 0x389c15e402380aa 0x20ac6ff8810808b 0x86202ac81d0fae 0x1141eb813d97d2)))) (q (q (q (w 0x5de01181a1015a 0x7ec4898597196d 0x1ae1ec816700d6 0x283c2ea80f70f05) (w 0x1ff43e387f50b7e 0x3de034825910ee 0x1ec3c9848718b1 0x6e440882c500ee)) (q (w 0x81c43787d7194e 0x68c16b879280f7 0xa443e086230a6e 0x52c104864b088e) (w 0xcf43218cb7067e 0x33b42ea85970042 0x96465e81fb1226 0xfa428787110d92))) (q (q (w 0x1d2407b807b07b2 0x1ac103886f0aba 0x1d45f483bf1e46 0x1a40bb81a10a82) (w 0x20c06880810012 0x3c22010c02302a2 0x82c4d3803909fa 0x34416280f104aa)) (q (w 0x1f3c30687d08073 0x190c24981b90c4e 0x842cb84eb00ee 0x3dc01c81fb1226) (w 0x2fa41df83d900d6 0x15743a4820710de 0x240bb85131246 0x54404180d10102))))))) (q (q (q (q (q (q (w 0x860118f2300d2 0x6e43e783030fa1 0x71414f85d500ee 0x8c0d080210432) (w 0x24103886f04b2 0x1a40a880d10102 0x1d9c1e140218182 0x1ae056897107ae)) (q (w 0x24035881b00a9 0x5f4249845d0822 0x842ee80d10046 0xe1a03dc0690afe) (w 0x1ac10c84110682 0x2942035c5dd008a 0x8647138cbd0c7a 0x154249838704ae))) (q (q (w 0x1ac29586ff0bba 0x34403d80810012 0x8c0d0857f0042 0x1164177402180d2) (w 0x3c8c22484eb08be 0x49c070892d0582 0x66459680f300b6 0x8404d80d10046)) (q (w 0xf5c5f4405580d2 0x15405680050642 0x33a035c0230042 0x824311846b0132) (w 0x14bc01c8eb30bea 0x2fa426f84e700ea 0x40402788130a82 0xc8419b8235042a)))) (q (q (q (w 0x344002842d125a 0x1a428787110136 0x1d6712882a8073 0x248c309803910ed) (w 0x1ac49684930a26 0x1540028321046a 0x34403480230342 0xe6010809b060a)) (q (w 0x4ec02284631259 0x8404d803900e6 0x86011806901a2 0x14bc28787110c45) (w 0x240bb81a11026 0x4bc0788e27017a 0x8c024807d0102 0x4b469940218042))) (q (q (w 0x221201cc02302ae 0x366c49683c90926 0x24c3eb8115011e 0x34cc49c8d9f0106) (w 0xccc01c81471aa2 0x86011802103a2 0x304011c05b0bed 0xe60cc814d0196)) (q (w 0x1560568ec705c9 0x840a680e90072 0x32c01181988073 0x23dc2768a9480d7) (w 0xf7c190881d066e 0xd4c060806b000a 0x1b3440182550752 0x21bc019852b0dfe))))) (q (q (q (q (w 0xf145ef82c5040e 0x53401c819d15f6 0x39203dc0e90042 0x1ec0e88d331476) (w 0x3a401c819d17be 0x534103886f0066 0x30201cc0490042 0x3a4262810500d6)) (q (w 0xf2035c0210072 0x304065806b000a 0xe407484c5020a 0x137201cc0490042) (w 0x39c408a86d90a16 0x60c1ef8793103a 0x1bfc1e281970276 0x14ac57d886f0e22))) (q (q (w 0x7441282070a1e 0x1a40c288330fae 0x6540c1813a80d7 0x1ee0168d331272) (w 0xe403d802100d5 0x11442b6406b8092 0x2094026810d1582 0x20cc3eb8eeb1022)) (q (w 0x20bc43787110dde 0x84103850f0a56 0x11ba03dc06900d6 0x366c6cf8dbb07d6) (w 0xb403d8333105e 0x1a403580390042 0xf142d940398092 0x20bc2b68afb0002)))) (q (q (q (w 0x200c3eb801d1056 0x6140a880210066 0xe404d820710de 0xf743eb400180d2) (w 0xe4103886f02a2 0xf743e940018002 0xcec0168df08067 0x2092000c0470002)) (q (w 0x20bc41588111b4a 0x15743a4825900d2 0x412035c0010042 0xf405e407b92f2) (w 0x1ac049c17f01ce 0xe400084c500f6 0x6f44ae406b8042 0x1ac103886f0fae))) (q (q (w 0x2b0402684508133 0x3bac40888250ada 0x1c4437780330fae 0x143c295882f10de) (w 0x2640358001040e 0x6010803902a2 0x400f80411be1 0xce18280c08003)) (q (w 0x3ad201cc0db014d 0x55410c806508b6 0x68403485df01aa 0x1192026c0210002) (w 0xc0c20685d5150a 0x1d44178bdf0662 0x61412c801d1056 0x760268021008e)))))) (q (q (q (q (q (w 0x54400880450275 0x1774259856d00ee 0x177440e87d7022a 0x1340c28021003a) (w 0x51c49c401d8002 0x4047801d03a2 0x21c03a8038803b 0x20444178413029e)) (q (w 0x15743a4820710de 0x13400e8021104a 0x54401940398fae 0x21bc08a86d9016a) (w 0x3c43cb4045840e 0x81c4378aa7008a 0xe43eb85dd103a 0x65201cc01d0002))) (q (q (w 0x45437f82831c8e 0x3c43eb852b08d6 0x34cc49c8d9b0e02 0x51c6cf8dbb1aa2) (w 0xe40e88333105e 0x84000804d003a 0x400b8f228003 0xadc0d7820c803b)) (q (w 0x174039821903f6 0x43c0b980b702fa 0x10c02482c303ee 0x74044814d0afe) (w 0xadc0df40218002 0xe6044801717a6 0x4cc022c0a90011 0xe438380ff01b2)))) (q (q (q (w 0x207401080890d96 0x4044814d002e 0x26740224021803a 0x74407582c30396) (w 0x4044814d0042 0x1a1421586468043 0x1741f282190bc6 0x24054816d017a)) (q (w 0x2bc719803b00f6 0x403480a3029a 0x25201cc021003a 0x2f7c00b8169143a) (w 0x1545ef8e2f0cda 0x61400b866d0022 0x4600080210072 0x73c67f803303bd))) (q (q (w 0x740cb80a9056e 0x155a00bc0010326 0x20bc40887c10a6a 0x5c0a880a1104a) (w 0x44010852b0e12 0x1ff2000c0010072 0xcd41d74011900a 0x96402440178642)) (q (w 0x6e4007856c803b 0x22007c52b0cd2 0x16da010c08100fa 0x119c2d28401044e) (w 0xce0b183e1015a 0x8c03480cb0079 0x125406080690196 0x119a011c0490002))))) (q (q (q (q (w 0xf8405685a503ae 0x16c060403982c6 0x8b410c80390332 0xeac06580230002) (w 0x16c41ed403b80d2 0x1f5c196849e807b 0x86402d819902c6 0x431c881d0536)) (q (w 0x1a41d580cb0046 0x86201dc0c10076 0x99c14d81990352 0x34cc49c80f1011e) (w 0xec0e8801f028e 0x403480cb0756 0x424a80490046 0xee0cf881c8047))) (q (q (w 0x5443eb80458c72 0x34ca023c0010046 0x66405d8001034e 0x1a41d580010066) (w 0x1360418d328067 0x13437881e30321 0xccc00f8151034e 0xcc026c52b0e12)) (q (w 0x1a40118001008e 0xf414d813c8067 0x6640b186390072 0x8c06580010102) (w 0xf601980690756 0x107c24b8e4b0a29 0x6b4481815b104a 0x1b6408a867b0cfa)))) (q (q (q (w 0x69c3eb881d0b0a 0x8b410c808f02a2 0xf431c88d10196 0xe40cc80e30176) (w 0x401980690756 0x54401d40398046 0xee01180010c72 0x207401d82250de1)) (q (w 0x8c0a880010c72 0xe601c803d00d2 0x2ec07882670331 0x7440a38d331272) (w 0x8c00080330072 0x22019c001092a 0x11a201cc0bb013a 0x60408d82bf1302))) (q (q (w 0x8401c814901ce 0xcc01180010542 0xf601080228077 0x1560d388310289) (w 0xcc0c48023025e 0x41a01ec03d0002 0xf403d81810b3e 0x8c019803b0072)) (q (w 0x15471940398002 0x401c80050312 0x4e201cc0330046 0x41508001034e) (w 0x13401180470066 0x40118039008e 0x3c405d8e328073 0xe40a389391a66)))))))) (q (q (q (q (q (w 0xcc011804703a2 0x1252011c001092a 0x601180010052 0x119403b8c5f0565) (w 0x7c10182f508d6 0x42ae88bf0082 0x8c0b289828047 0x1402082590002)) (q (w 0x94c6744023824e 0xbdc22583af05ea 0xa6020801f0406 0x30f46f7883f1bbd) (w 0x22fc5ae80530566 0x8c05c80290aba 0x5bc2e485e1024e 0x40e28b630532))) (q (q (w 0xc84003800504b2 0x8e02480c11d7a 0xe3c3b8853f0029 0x17542e4880305a2) (w 0x143c3a28207038a 0x5601180010fae 0x157445f8c5f1d55 0x5600a88328053)) (q (w 0x5600a80231be1 0x8e0e282990bed 0x12c0dc4015802a 0x20cc01488028067) (w 0xce01984b28053 0x2fa00ac0150091 0x1a440944039860a 0xd541a5403b851a)))) (q (q (q (w 0x6cc31f403d8612 0xd4418280bf04b2 0x398c37f8333022a 0x367c1118513114e) (w 0x7c69980571b76 0x3aaa023c1d11aa2 0x11bc02387c7003a 0x11e111855d117e)) (q (w 0xc845cb800702dd 0x1240608ea313ee 0x1362ef81c48097 0x317c0004053802a) (w 0x19618685b280ab 0xb2c1324069905e 0x1874019810b0222 0xf429586690966))) (q (q (w 0xc2a035c513114e 0x1a6c653828d00ea 0x17ac034806b054e 0x144c491855d0e4e) (w 0x402a882b00d3 0xe612c803880ab 0x14c40180550fad 0x5600080150096)) (q (w 0xce29586690065 0x18fc121825d0015 0xcec00a400b8c3a 0x14e0208d9e802b) (w 0xabc0638b1f0635 0xebc16282370762 0x16c00482590082 0x12408b80c100ce))))) (q (q (q (q (w 0x42ae88bf002a 0x4153802880ab 0xa400e86148053 0x16e4019822300aa) (w 0x1ffa014c82b0002 0x87430a82cd0596 0xd6401d8eaa8067 0xee1688d0510f2)) (q (w 0x1f3c3e987c70446 0x5419280550052 0x157445f850f0d92 0x3512014c5b90002) (w 0x15610b81590672 0x152033c3ef0031 0xa600a80010052 0xaba035c2230c29))) (q (q (w 0x2f0203ac55d117e 0xa400a80c10672 0x1f608584a080f7 0x1aa040c117075d) (w 0x1a43eb401d803a 0x7416280811006 0xa400a882b0446 0x179c00ac00100f6)) (q (w 0xa600f8052803b 0x10400e80470001 0x5600a8029003e 0x119c00ec07700e9) (w 0xb141e189711492 0x147c21f842b0996 0x9643228641172e 0x26142ef81b7112e)))) (q (q (q (w 0x1e2a014c4c50002 0x46a023c7a51546 0x14e0a185d31556 0xb141d788b90f55) (w 0x1e4c029825900d6 0x1dc40e81db008e 0x390c26281750372 0x454081852b0cd2)) (q (w 0x400a81510ada 0xd541a38c64808f 0x21e432782d10526 0x3192029c8290ff6) (w 0xd7c01e82d10526 0x14c11188031066 0x143c364800f008e 0x144c453855d117e))) (w 0x4014856d0216 0x23c01502a2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(5,277330911439880038734360862734),(6,71288207844619912197656454469051924490),(7,17594266632199),(8,7342811701981568587541956738416682),(9,517972787932028935),(10,126454441656435),(11,869293146185547891),(12,2878016373706604077066),(13,130870426294829016229863446),(14,78618302996522),(15,1761313),(16,14698111110),(17,1080992565510365299),(19,1581089),(20,1085496718248861811),(21,7895931630509003776139),(22,1581170),(23,8855491124144945102947),(24,61479127547105568072224844755478315014),(25,1080969466839646249),(27,1035933477075992609),(28,10335182891),(29,6491118823108328311968626328780832),(30,1396179110765961254),(31,4381532852081048213366829793575056),(32,1753281),(33,14698537099),(34,126995740745754),(35,71032878336965362409799711),(36,1392794),(37,8892199937222468591663),(38,132506923204723),(39,120410349068445),(40,1396151621163098134),(41,435611612883989929133996481882996149993478),(42,131957100290095),(43,66196584551026757381333107),(45,12148170899),(46,12148170866),(47,8892389115898165977233),(49,15772000427),(50,4243233078741328805926),(51,3874167575284684087306),(52,40047740026355023651017277391136620575),(54,1080977173151866912),(55,774704908217745549),(56,16443531378),(57,98415552807026),(62,1396179108953841683),(68,14698143899),(70,10671579275),(73,131957100200051),(77,12013887643),(80,10671595675),(87,10671579283),(88,132506923524303),(89,7600707155339020124207),(93,10537361555),(94,1458346),(96,1458330),(100,1342130966025822218),(105,355810211233259546),(107,10671579270),(115,1392787),(118,16107307089),(122,14698234015),(124,10738720922),(125,87421443268750),(126,11142189240628413808657),(128,101715161530483),(137,118208238706835),(140,1237139),(144,8080070268882895757334),(152,87421443268753),(154,8486430112746075185194),(155,105563586494497),(159,84671657459826),(160,1085496717443973234),(161,12416532595),(162,12080988275),(170,15839174826),(172,128654807236655),(174,16442933362),(175,936862533356142706),(181,747788327763976664990756495388),(183,1053936882281431087),(184,15771844747),(188,87421510377614),(189,14698299551),(195,1085496165003059247),(197,10738720925),(198,7084346956007787855919),(199,105563519238177),(210,113810192195723),(211,1892545),(213,968361341395017863),(216,34457595885250522200145951),(220,1288047087694594062),(221,313095504809186271120345104322707059695663),(226,15839166579),(259,432),(263,13578424996245335941165),(264,222104838832168),(283,1080963428250681391),(285,1053936882281472047),(295,120958292738163),(298,83567246180384),(306,32340684347767820887670790),(312,1085485721588998279),(313,70730646913613844368941103),(324,1974445),(329,1441214007527940128),(337,72846451641933128841191471),(348,3357663241522982887446),(361,72846451538350336539254831),(378,119857237065760),(397,927847636915314703),(400,98968060182643),(409,704545),(430,12953264273),(455,1080977164629041184),(467,35364179619045444489150503),(480,122414291183444772564230166),(488,12027736552154121953286),(493,8560329705973458714759),(532,1085496717980942542),(542,113813212414094),(566,1085494517749325969),(575,3209985691297463394318),(586,1892466),(599,16443138162),(601,17594266599438),(607,15502401559),(610,15436898419),(611,6174736416),(620,1540279456911474710),(621,3758506006),(639,8855473044871289626646),(642,8892393622248183521425),(647,413),(649,420),(651,1558296054712582170),(656,70730204160229230425260170),(658,416),(661,428),(679,12987588742385466867729),(683,12765628834750780792858),(686,424),(687,481935743771099215),(694,17594266632214),(704,5906235424),(729,517972787932479526),(730,1085497268005109960),(733,10201079841),(750,1761394),(764,116010490486899),(769,50033148035101),(770,8855473062463005909031),(783,355810211233259542),(789,50033617788953),(799,56628003291150),(807,11806425149670160719904),(820,3514655),(831,8633787858466026315806),(841,517964540790104090),(845,35737886392352),(847,134702188085363),(848,3547439),(851,3383607),(856,3547447),(873,3318087),(875,130307833077937),(876,1288077324331507738),(878,463919145969901590),(882,932333094467477639),(885,132506587627693),(895,3514711),(898,1819489987075645487),(899,8080367507011749019670),(900,3514715),(912,63779392602162),(914,3449191),(915,3481959),(916,8080637785666051260531),(917,8043708243432174190624),(921,1080969473349263407),(939,83568722640946),(963,515045622238861879591110434838),(977,119860794458144),(980,1080947480969535511),(985,105563586428961),(997,117658348617751),(1033,120958292951208),(1041,517963990832963606),(1043,1657439569421631536),(1067,114363102224523),(1076,3416427),(1079,3547423),(1084,11806425149669892284448),(1094,8043712770668483002454),(1103,3514721),(1107,3449143),(1114,1612345298024710191),(1119,3481903),(1123,2398292923257224110102),(1127,9664602193),(1165,1040445877024571527),(1169,3449203),(1178,1035947767102824487),(1181,968387732895285383),(1188,968380033428299918),(1193,1918659564040838266886),(1199,117657945956491),(1202,114363102060679),(1204,1035911480333361176),(1205,10201079865),(1223,134156593750236),(1227,8080642289266014240910),(1259,14630494237),(1260,114363102093451),(1270,114363102478471),(1302,968361891486376071),(1325,16175161564),(1333,132506990739537),(1338,87971601793039),(1340,12618090908207934595091),(1346,15839404232),(1360,121510666248348),(1430,98416425255046),(1451,1053963823470960778),(1458,1540279456911474719),(1462,7600923336362504347663),(1474,87421443252359),(1482,131955220938833),(1483,16175161520),(1504,16376537323),(1509,31133049948876930831212558),(1512,10201276503),(1513,14362542169),(1514,963883580156223566),(1527,128657693171867),(1537,132506923434160),(1546,1085481323139948679),(1557,16175038637),(1571,1035941169227751463),(1575,7637861857213501554830),(1583,15435423783),(1589,87421711753363),(1619,35738154827808),(1642,1823983689688825871),(1663,12886147129),(1666,508942496047685664),(1673,747778050492341194612722188326),(1674,995410430440046736),(1695,13208386729564038815791),(1704,105563720712225),(1713,13825605713),(1728,14905478146905801613352),(1734,932332544376094859),(1740,105563317993505),(1746,109412029908202684592807978),(1753,932332544376094855),(1754,968387730009702535),(1758,927847086018904097),(1761,716152614832693382),(1784,12886196257),(1786,132506923614408),(1808,846816881224440323224990384150),(1819,864774697177841687),(1824,85768014127131),(1825,10551749296938616569873),(1828,132506923442376),(1834,508942495779250208),(1873,16174653555),(1910,8855364983772758269967),(1911,70730204196259672953536647),(1925,981890282084319289),(1937,15436791923),(1947,968380033428308121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568399 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x344c327828d0191 0x335434a835d16da 0x311c77687850f3e 0x390c0dc807f008e) (w 0x1b2445f81030216 0x143c2ae856d0cd2 0x406980290a56 0x11e2dc801502a2)) (q (w 0xb1412c80170179 0x39a035c2b10566 0x88c31f806b04b2 0x11e02387d680eb) (w 0x34fc2d985a90031 0x1ee111878d0033 0xbc45a80670b1d 0xbe111855d0e4e))) (q (q (w 0x19e69f80670b65 0x145c29a80bb0f75 0x84206888d0012 0x9c4232846713b2) (w 0x1e941ae8053090a 0x54400088090f16 0x1b5c232831a8043 0x5c0aa83b117de)) (q (w 0x26c1908335049e 0x14e03b818701de 0xd7412c80650f4d 0xbc02a807b028a) (w 0x40c2ae872700a6 0x1ff203dc22300fe 0x1c9c033822300d2 0x62033c2230aba)))) (q (q (q (w 0xf401d40198446 0x19c01780190ffa 0x1fc010822300f6 0x2074085810300ee) (w 0x390c069800f0372 0x1b240a886d90ada 0x1ac443786a10a1e 0x1c942958709040e)) (q (w 0xc2007c0010a26 0x4c153869b048a 0x144c3928d3f1246 0x88c01e806504ba) (w 0x2a009c2070d62 0xf400982b105a2 0xfbc10386b10d42 0x16cc28987251a7e))) (q (q (w 0x14c049400b8446 0x96400587c700ea 0x1f4433f822300ca 0x1a8400a800f0f9e) (w 0x2e0238001040e 0x3e02a80230289 0x81c358803906a1 0xcc6c082ac8027)) (q (w 0xd3c66a83270026 0x1a84358807d06a2 0x209c3c34013840e 0x200a00ac50f0e8a) (w 0x254c18484db06aa 0x8740da808500fe 0xfb41d340198002 0x136c26c8721097a))))) (q (q (q (q (w 0x6406e80df14f2 0xaac00a85d90bae 0x14ac37f80130552 0x20cc0da81510002) (w 0x2c0228639103a 0x1cbc10782108027 0x12402787b4802b 0x33541e08153100e)) (q (w 0x34141498355002a 0x22c3fa880d10f2 0x21bc28787450d92 0x860da8151040e) (w 0x1140108013105d 0x4e000800b0b0a 0xd6413287050559 0x1e1a010c34f007a))) (q (q (w 0x1e4c00c8485052a 0x8415482ab194e 0x1a8403c808519aa 0x6d400082070d62) (w 0x15c41240199006 0x25ac3c981ff0c72 0x5840a984db0f82 0x6d4401801901ba)) (q (w 0x114000807902a2 0x8604588108033 0x4c0108019105d 0x2c0d3800b0002) (w 0x6625f84b28027 0x4e3eb800b0026 0x663eb80190015 0x62011c6390015)))) (q (q (q (w 0x8600087d70042 0x126453c83d116c9 0x1d1400a86d319aa 0x143c1ac83550dfe) (w 0x21472a8d050a56 0x2c0d38802802b 0x6400a8832805f 0x1f5c00585850002)) (q (w 0x8c40e8021089a 0xa8c7204015805e 0x2c40d3856d104a 0x8c40e8115002a) (w 0x4c00087d70042 0x104401400b8016 0x2c0f1800b003e 0x370c0e5400b8fae))) (q (q (w 0x5619080c08027 0x40598b2d039d 0x5e412c801c8033 0x86168801d8092) (w 0x2440e7802b0395 0xc8410b816e8047 0x73a015c0c10092 0x405980090246)) (q (w 0x302017c00b02e2 0x4c400440198032 0x62c3d981370046 0x7240e58025003e) (w 0x35a018c00b03a2 0x2843d98137170a 0xe603680008067 0x1c09880b301f5)))))) (q (q (q (q (q (w 0x18e472a84fe8077 0x363407f811f19fe 0x240108832807b 0x2c000803d0043) (w 0x8201ec8030072 0x11600580010086 0x1f043c989d70a9d 0x694011895f03e6)) (q (w 0x14ac44f881d1b1a 0x200c01e80450042 0x8601c800b0002 0x14ac37f87071c41) (w 0x2084182817a807b 0x208c01e8e550eae 0x47440e8bd119fe 0x846d98db501fe))) (q (q (w 0x8600580010072 0xb4412a8b85119d 0x35c40182f51066 0x401080890142) (w 0xcc01840218016 0x8600580210063 0x18402c89970e51 0xce00580490012)) (q (w 0xf640f82b90f49 0x11662380510f3d 0x3c2c1ad8da50f4d 0x11401e8223069e) (w 0x149443482070d62 0x11e59680c0807b 0xf2027c1710011 0x440e780ff023e)))) (q (q (q (w 0x124004825900b2 0x21a4027800b0002 0x4631c80330a4a 0x4ac0f98d6305e9) (w 0x16401181cf0396 0xcc00580490012 0x5bc07340118022 0x30c31c8c030dd6)) (q (w 0x1c0598113018a 0x204a019c123039e 0x11ac2978c2b08da 0x160426380c10032) (w 0x840198bd3000e 0x400580110076 0x4401080331e46 0x632008c0010016))) (q (q (w 0x45cb804d042a 0x2c02480630356 0x122c11783da8033 0x1414169818d0bfe) (w 0x840008b971e46 0x17242e5841d00c6 0x6400280490e52 0xbd200cc0210022)) (q (w 0x177c151859514d6 0xce01080010852 0x8400c8429098a 0x1400180010056) (w 0x120472440118022 0x4640e7809f05a6 0x84008804f0002 0x39244b240198016))))) (q (q (q (q (w 0x2c00c8c151b66 0x11a200cc0210022 0x8ec6c6806109d2 0x4751804902de) (w 0x6401080110016 0x7cc3d188568077 0x694021895f0092 0xec008800b008e)) (q (w 0x3a8c0b780488077 0x2c000803b1b1a 0x4600c80210022 0x4400180050055) (w 0xca008c0010032 0xa400580110112 0x209200cc0110042 0x564127852f0d26))) (q (q (w 0x18e4019c81d0512 0x22405781510002 0x6400580210022 0xc1462f834a8077) (w 0x81c3588cff02b2 0x85419b803e807b 0x5640a281430bf2 0xf45c2872b09da)) (q (w 0x5bc09280890142 0xcc06b8289011a 0x8400080190076 0x4404480af02a2) (w 0xbec06640198016 0x15843958097006a 0x42019c2f508d6 0x10ba01ac00b01ae)))) (q (q (q (w 0xf7c21e84690052 0x23401a80ab0c72 0x6400580110112 0x2a1448d40358042) (w 0x2ac60a80290bbe 0x11f429040298016 0xa4791891b07c2 0x2c0558089011a)) (q (w 0x2c008802101ae 0x2a008c0350032 0x22008c0110062 0x27c3d98d9918d6) (w 0x6940e481cb004a 0x7f4089401983a2 0x104027800b005e 0x15400a40218022))) (q (q (w 0x4200ac0210002 0x7f409a4025834e 0x12407c801704b2 0x540058001030e) (w 0x560088021004a 0x44c0e781fd0165 0x400a80070246 0x4402080110016)) (q (w 0xebc11b8320800f 0x140d580c10202 0x4400580070002 0x30434f8640802b) (w 0x401580150bbe 0x10400380050006 0x2c06b80058022 0x560fe8a2c800f))))))) (q (q (q (q (q (w 0x2e540b586031049 0x1a8426280a10852 0x18e40448001040e 0x440038015000a) (w 0x14bc2ab40078016 0x1ac1278935188e 0x5440078053030e 0x81c350852b0e12)) (q (w 0x431c8007105e 0x1404480af0022 0x1600880410016 0x36340528061189d) (w 0xaca003c0490012 0x16c03b804b0c0a 0x7f40038179003a 0x12406080f904b2))) (q (q (w 0x81c35080050016 0x36d431c80110002 0x14008800b1e6e 0x3e06b800a800f) (w 0xc8405e85c90389 0x24ec23381bb042a 0x4941ef80151292 0x400780ab0c72)) (q (w 0x1c05780050022 0x2ac777400f8016 0x234044800f01ae 0x104002800b000e) (w 0x1600880270022 0xd6c3cf40078bba 0x3e30f80008017 0x1e743fa87c70206)))) (q (q (q (w 0x1424a40119aa2 0x5e00d8206802b 0x32007c7cb001d 0x11fc35786a700fe) (w 0x311c0058bd5008a 0x20743e5800f0f3e 0x35440008015000e 0x4da005c7d70022)) (q (w 0x1b743fd400d8316 0x38dc3fa8005092a 0x1e74003881d09e6 0x16ec1c78000801f) (w 0x5745e0400f801e 0x2c044800f000a 0x3c00281408017 0xc143ab400b8016))) (q (q (w 0x2c000828902b2 0x3c67f8007103a 0x39543d484fe8017 0xd2c0848968801f) (w 0xa240ac830509b6 0x4610386b10002 0x6e67f800f1005 0x1f1c3ce862b0ff1)) (q (w 0x400a801a803b 0x200dc007103a 0x1f5a010c0050362 0x2f4c3e5881d0242) (w 0x843eb4025800e 0x1c40e8025003a 0x231a00ecd5119fe 0x42462f8793059e))))) (q (q (q (q (w 0x177402f87ab103a 0x1400a801d0002 0x2062005c00b1006 0x2c72a800f0bba) (w 0x1400a8cff0002 0x4440e400b9006 0x1467f801b0bba 0x72005c0150016)) (q (w 0x2e00581d1001a 0x2c006c0050059 0x1400b80008017 0x1c40e81151056) (w 0x3e6f887d7002a 0x144c4538c5f06a1 0x4fc08e8db28023 0x8c00440178086))) (q (q (w 0x1404480168013 0x1b940c740178016 0x2200cc1d10032 0x260058131170a) (w 0x6e00581f30315 0x2e1409880d70025 0x4e007800b03f2 0xe400b80ed05e9)) (q (w 0x76007801b0026 0x7c5c2818f0011 0x26007800b003a 0x2e545e580a114e9) (w 0xdc39987b31b7a 0x74419980190012 0x3c0058001003a 0x5743204009802a)))) (q (q (q (w 0x177c00780050112 0x2a8468a85b48017 0x2c2148071131e 0x3c002801b0bbe) (w 0x2e00a80130012 0x157445f80fd0f25 0x13442af40198002 0x20bc39588250066)) (q (w 0xa24008821900de 0x234182805d00e6 0x96407a8049017a 0x207440188110032) (w 0x3c002801b000e 0x2c00080130012 0x2a846fa4007802a 0x5400d80b114b6))) (q (q (w 0x2e0078009000e 0xc4f68b570c85 0x9cc0ac815f095e 0x177417a828908d6) (w 0x2c00b8001000a 0x1c00a800f0036 0x7440c540018012 0x3c00980010f66)) (w 0x1a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h48 h55 h59 h60 h61 h91 h94 h95 h97 h112 h123 h124 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u27 := (R (R (R Z4048 u60 60) u91 91) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2568399 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4076,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z815,(R u98 Z1837 98),(R (R Z2906 u119 119) u128 128)⟩,⟨Z315,(R Z1071 u81 81),Z2043,Z3465⟩,⟨Z513,Z1231,(R (R Z2272 u112 112) u124 124),Z3724⟩,⟨Z657,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3902⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4129,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u27 Z934 27),Z1892,(R u123 Z2953 123)⟩,⟨Z336,(R Z1126 u94 94),Z2091,Z3543⟩,⟨Z547,(R (R Z1285 u81 81) u91 91),Z2320,Z3784⟩,⟨Z706,Z1620,Z2636,Z3929⟩⟩,⟨⟨(R Z193 u66 66),(R u18 Z982 18),(R u98 Z1937 98),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨Z382,(R (R Z1180 u95 95) u119 119),(R u98 Z2151 98),Z3598⟩,⟨Z595,(R Z1337 u94 94),(R u126 Z2363 126),Z3817⟩,⟨Z752,(R u98 Z1739 98),(R (R Z2724 u55 55) u61 61),(R (R Z3959 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z1037,(R (R Z2005 u111 111) u119 119),Z3328⟩,⟨(R u1 Z426 1),Z1211,Z2205,Z3649⟩,⟨Z631,(R Z1420 u60 60),(R u48 Z2446 48),Z3854⟩,⟨(R u48 Z786 48),Z1791,(R u126 Z2787 126),Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4108,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z826 u112 112),(R u98 Z1841 98),(R Z2911 u128 128)⟩,⟨Z319,Z1076,Z2056,Z3493⟩,⟨(R u27 Z522 27),(R u27 Z1239 27),Z2281,Z3739⟩,⟨Z663,Z1501,Z2604,Z3908⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4154,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z940 u17 17),(R Z1899 u97 97),(R (R (R Z2991 u50 50) u60 60) u62 62)⟩,⟨Z343,Z1135,Z2103,Z3574⟩,⟨(R Z561 u91 91),(R u18 Z1293 18),(R (R Z2326 u111 111) u125 125),Z3791⟩,⟨(R Z720 u94 94),(R Z1631 u31 31),Z2653,Z3936⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z998 82),(R u98 Z1948 98),(R u63 Z3235 63)⟩,⟨Z400,Z1186,(R u98 Z2158 98),Z3614⟩,⟨Z614,(R u27 Z1355 27),(R u126 Z2375 126),Z3830⟩,⟨(R (R Z773 u95 95) u111 111),Z1763,Z2736,Z3969⟩⟩,⟨⟨Z282,(R Z1044 u17 17),(R (R Z2010 u111 111) u119 119),Z3337⟩,⟨(R u65 Z443 65),Z1215,(R u123 Z2216 123),Z3680⟩,⟨Z637,(R (R Z1444 u91 91) u124 124),(R u48 Z2457 48),Z3875⟩,⟨(R u48 Z792 48),Z1799,(R Z2802 u114 114),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4112 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1860,(R (R Z2935 u59 59) u61 61)⟩,⟨Z328,(R u18 Z1087 18),(R Z2063 u112 112),Z3517⟩,⟨(R u27 Z529 27),(R u27 Z1248 27),(R Z2297 u61 61),Z3758⟩,⟨Z667,Z1508,(R (R Z2619 u55 55) u59 59),Z3915⟩⟩,⟨⟨⟨Z139,Z4162,Z139,Z139⟩,Z962,(R u34 Z1906 34),(R u126 Z3010 126)⟩,⟨Z347,(R (R Z1154 u31 31) u55 55),(R Z2115 u97 97),Z3579⟩,⟨Z565,(R u18 Z1305 18),(R u48 Z2330 48),Z3800⟩,⟨Z726,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2679,Z3945⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1009 82),(R Z1979 u55 55),(R u63 (R u48 Z3274 48) 63)⟩,⟨Z404,Z1191,Z2174,Z3632⟩,⟨Z618,(R (R (R u27 Z1367 27) u31 31) u59 59),(R u63 (R u48 Z2390 48) 63),Z3835⟩,⟨Z777,(R Z1769 u33 33),(R (R Z2750 u119 119) u125 125),Z3976⟩⟩,⟨⟨(R Z295 u66 66),Z1052,(R u48 Z2019 48),Z3382⟩,⟨(R u65 Z450 65),Z1222,(R u48 Z2228 48),Z3688⟩,⟨Z647,Z1464,(R u48 Z2461 48),Z3883⟩,⟨(R u48 Z797 48),(R u34 Z1810 34),Z2875,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4120,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1877 u33 33),(R u123 Z2942 123)⟩,⟨Z332,(R u82 Z1109 82),Z2080,Z3538⟩,⟨Z539,Z1268,(R Z2302 u61 61),Z3764⟩,⟨Z671,(R Z1526 u62 62),(R u123 Z2629 123),Z3922⟩⟩,⟨⟨Z176,(R u18 Z971 18),(R u34 Z1917 34),(R u127 (R u123 Z3061 123) 127)⟩,⟨Z352,Z1161,(R u34 Z2125 34),Z3591⟩,⟨Z588,(R u82 Z1323 82),(R u48 Z2344 48),Z3808⟩,⟨(R Z748 u31 31),(R u34 Z1719 34),Z2700,Z3951⟩⟩,⟨⟨(R u65 Z232 65),Z1023,Z1985,Z3321⟩,⟨(R u1 Z420 1),Z1200,(R Z2193 u59 59),Z3639⟩,⟨Z624,(R u27 Z1399 27),(R u63 Z2398 63),Z3841⟩,⟨(R u48 Z781 48),Z1781,Z2757,Z4019⟩⟩,⟨⟨Z308,Z1064,(R u48 Z2028 48),Z3460⟩,⟨Z498,Z1226,(R Z2247 u60 60),Z3716⟩,⟨Z652,(R (R Z1471 u31 31) u61 61),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3895⟩,⟨Z808,(R u98 Z1827 98),(R Z2884 u55 55),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4077 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,Z817,(R u98 Z1838 98),(R (R Z2907 u119 119) u128 128)⟩,⟨Z316,(R Z1072 u81 81),Z2044,Z3467⟩,⟨(R u27 Z518 27),Z1234,(R (R Z2274 u112 112) u124 124),Z3726⟩,⟨Z658,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3903⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4130,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u27 Z935 27),Z1893,(R u123 Z2954 123)⟩,⟨Z340,Z1129,Z2096,Z3550⟩,⟨Z551,(R (R Z1287 u81 81) u91 91),(R (R Z2323 u111 111) u125 125),Z3786⟩,⟨Z715,(R Z1628 u31 31),(R u123 Z2640 123),Z3930⟩⟩,⟨⟨Z194,(R u18 Z983 18),(R u98 Z1942 98),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨Z387,(R (R Z1181 u95 95) u119 119),(R u98 Z2152 98),Z3602⟩,⟨Z599,(R u27 Z1343 27),Z2364,Z3823⟩,⟨Z761,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2726 u55 55) u61 61),Z3963⟩⟩,⟨⟨Z244,Z1038,(R Z2006 u111 111),Z3331⟩,⟨(R u65 Z437 65),Z1212,(R u123 Z2210 123),Z3651⟩,⟨Z632,Z1432,(R u48 Z2448 48),Z3861⟩,⟨(R u48 Z787 48),(R Z1794 u97 97),(R u126 Z2788 126),(R (R Z4032 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4109,Z88,Z88⟩,(R Z827 u112 112),Z1850,Z2912⟩,⟨Z320,(R u18 Z1077 18),(R Z2059 u112 112),Z3495⟩,⟨(R u27 Z524 27),Z1242,Z2283,Z3745⟩,⟨Z664,Z1502,Z2610,Z3912⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4156 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,Z949,(R Z1900 u97 97),(R u126 Z2997 126)⟩,⟨Z344,Z1141,Z2109,Z3575⟩,⟨(R Z562 u91 91),(R u18 Z1297 18),(R Z2327 u125 125),Z3792⟩,⟨(R Z721 u94 94),Z1649,Z2654,(R (R Z3938 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1000 82),(R u98 Z1950 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z401,Z1187,(R u98 Z2160 98),Z3618⟩,⟨Z615,(R (R (R u27 Z1363 27) u31 31) u59 59),(R Z2377 u112 112),Z3831⟩,⟨(R (R Z774 u95 95) u111 111),Z1765,Z2745,Z3970⟩⟩,⟨⟨Z287,(R Z1046 u17 17),Z2011,Z3339⟩,⟨(R u65 Z446 65),Z1216,(R Z2218 u111 111),Z3683⟩,⟨Z638,Z1447,(R u48 Z2458 48),Z3880⟩,⟨(R u48 Z793 48),(R u34 Z1800 34),Z2859,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4114,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z906 82),Z1866,(R (R Z2938 u59 59) u61 61)⟩,⟨Z329,(R u18 Z1089 18),Z2064,Z3521⟩,⟨Z530,(R u27 Z1251 27),Z2298,Z3760⟩,⟨Z668,Z1512,(R (R Z2620 u55 55) u59 59),(R (R Z3916 u60 60) u124 124)⟩⟩,⟨⟨⟨Z172,(R (R Z4163 u60 60) u124 124),Z172,Z172⟩,(R (R Z964 u81 81) u91 91),(R u34 Z1910 34),(R (R Z3015 u114 114) u124 124)⟩,⟨Z349,(R (R Z1155 u31 31) u55 55),(R Z2116 u97 97),Z3581⟩,⟨Z572,(R u18 Z1306 18),(R u48 Z2331 48),Z3803⟩,⟨Z729,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2680,Z3946⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1010 82),(R Z1982 u55 55),Z3317⟩,⟨Z406,Z1192,Z2179,Z3633⟩,⟨Z619,Z1394,(R u63 (R u48 Z2392 48) 63),Z3837⟩,⟨Z778,Z1777,(R (R Z2752 u119 119) u125 125),Z3977⟩⟩,⟨⟨(R Z296 u66 66),Z1053,(R u48 Z2020 48),Z3384⟩,⟨(R u65 Z452 65),Z1223,(R u48 Z2230 48),Z3697⟩,⟨Z648,(R Z1468 u31 31),Z2488,Z3884⟩,⟨Z804,(R u34 Z1811 34),(R Z2880 u55 55),(R (R Z4063 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z113,Z4121,Z113,Z113⟩,Z917,Z1880,Z2947⟩,⟨Z333,(R u82 Z1114 82),Z2083,Z3539⟩,⟨Z542,Z1280,Z2307,Z3765⟩,⟨Z681,Z1606,Z2630,Z3924⟩⟩,⟨⟨Z185,(R u18 Z972 18),(R u34 Z1922 34),(R (R u123 (R Z3068 u91 91) 123) u124 124)⟩,⟨Z353,Z1167,(R u34 Z2128 34),Z3594⟩,⟨Z590,(R u82 Z1328 82),(R Z2354 u62 62),Z3809⟩,⟨(R Z749 u31 31),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2706,Z3955⟩⟩,⟨⟨(R u65 Z233 65),Z1025,Z1988,Z3323⟩,⟨(R u1 Z421 1),Z1202,(R Z2195 u59 59),Z3641⟩,⟨Z626,(R u27 Z1400 27),(R u63 Z2399 63),Z3842⟩,⟨Z782,Z1782,(R (R Z2778 u50 50) u62 62),Z4022⟩⟩,⟨⟨Z309,Z1065,(R u48 Z2031 48),Z3462⟩,⟨(R Z509 u66 66),Z1227,Z2253,Z3718⟩,⟨Z653,(R (R Z1473 u31 31) u61 61),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3896⟩,⟨Z809,(R u98 Z1828 98),Z2898,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4103,(R u65 Z25 65),(R u65 Z25 65)⟩,Z820,(R u98 Z1839 98),(R (R Z2909 u119 119) u128 128)⟩,⟨Z317,(R Z1074 u81 81),Z2047,Z3488⟩,⟨Z519,Z1235,(R (R Z2275 u112 112) u124 124),Z3733⟩,⟨Z659,(R (R Z1498 u94 94) u125 125),Z2594,Z3906⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4131 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,Z936,Z1894,(R Z2963 u125 125)⟩,⟨Z341,Z1130,Z2097,Z3560⟩,⟨Z556,Z1288,(R Z2324 u111 111),Z3787⟩,⟨(R Z718 u94 94),(R Z1629 u31 31),(R Z2643 u119 119),Z3934⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z985 18),(R u98 Z1943 98),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨Z388,Z1182,(R u98 Z2154 98),Z3603⟩,⟨Z612,(R u27 Z1344 27),(R u126 Z2365 126),Z3826⟩,⟨(R Z771 u95 95),Z1746,Z2732,Z3965⟩⟩,⟨⟨Z275,Z1039,(R (R Z2008 u111 111) u119 119),Z3333⟩,⟨(R u65 Z440 65),Z1213,Z2211,Z3661⟩,⟨Z633,Z1437,(R u48 Z2449 48),Z3866⟩,⟨Z788,(R Z1795 u97 97),(R u126 Z2793 126),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4110,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z829 u112 112),Z1852,(R (R Z2933 u59 59) u61 61)⟩,⟨Z322,(R u18 Z1081 18),(R Z2061 u112 112),Z3496⟩,⟨Z525,Z1245,Z2285,Z3749⟩,⟨Z665,Z1503,(R (R Z2615 u55 55) u59 59),Z3913⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4158,(R u65 Z129 65),(R u65 Z129 65)⟩,Z950,(R Z1901 u97 97),(R u126 Z2998 126)⟩,⟨Z345,(R (R Z1151 u31 31) u55 55),(R Z2112 u97 97),Z3577⟩,⟨(R Z563 u91 91),(R u18 Z1299 18),(R (R Z2328 u111 111) u125 125),Z3793⟩,⟨(R Z723 u94 94),(R (R Z1653 u94 94) u95 95),(R (R Z2671 u50 50) u60 60),Z3940⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1007 82),Z1958,(R u63 (R u48 Z3272 48) 63)⟩,⟨Z402,Z1189,(R u98 Z2161 98),Z3619⟩,⟨Z616,(R (R (R u27 Z1364 27) u31 31) u59 59),(R u63 (R u48 Z2385 48) 63),Z3832⟩,⟨(R (R Z775 u95 95) u111 111),Z1766,(R (R Z2747 u119 119) u125 125),Z3971⟩⟩,⟨⟨Z293,(R Z1048 u17 17),(R u48 Z2013 48),Z3341⟩,⟨(R u65 Z447 65),Z1217,Z2223,Z3684⟩,⟨Z645,Z1452,(R u48 Z2459 48),Z3881⟩,⟨(R u48 Z795 48),(R u34 Z1801 34),Z2871,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4118,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z907 82),Z1872,(R u123 Z2940 123)⟩,⟨Z330,(R u18 Z1094 18),Z2074,Z3524⟩,⟨(R u27 Z531 27),(R Z1260 u17 17),(R Z2299 u61 61),Z3762⟩,⟨Z669,Z1514,(R u123 Z2622 123),Z3918⟩⟩,⟨⟨⟨Z173,(R (R Z4165 u60 60) u124 124),Z173,Z173⟩,(R (R Z965 u81 81) u91 91),(R u34 Z1911 34),(R u127 (R u123 Z3055 123) 127)⟩,⟨Z350,Z1156,Z2117,Z3586⟩,⟨Z575,(R u82 Z1316 82),(R u48 Z2333 48),Z3805⟩,⟨Z735,(R (R Z1657 u95 95) u128 128),(R (R Z2697 u114 114) u124 124),Z3949⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1011 82),(R Z1983 u55 55),Z3318⟩,⟨(R u1 Z411 1),Z1197,Z2185,Z3635⟩,⟨Z621,(R u27 Z1395 27),(R u63 Z2394 63),Z3839⟩,⟨Z779,Z1778,Z2753,Z3978⟩⟩,⟨⟨(R Z298 u66 66),Z1058,Z2021,Z3385⟩,⟨Z486,Z1224,(R u48 Z2236 48),Z3703⟩,⟨Z650,(R (R Z1469 u31 31) u61 61),Z2499,Z3885⟩,⟨Z805,(R u34 Z1813 34),(R Z2881 u55 55),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z4122 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u27 Z922 27),Z1886,Z2948⟩,⟨Z334,(R u82 Z1115 82),(R Z2086 u33 33),Z3540⟩,⟨Z543,(R (R Z1282 u81 81) u91 91),Z2309,Z3773⟩,⟨Z701,Z1617,(R u123 Z2634 123),Z3925⟩⟩,⟨⟨(R Z188 u66 66),(R u18 Z974 18),(R u98 Z1932 98),(R u126 Z3220 126)⟩,⟨Z363,(R (R Z1177 u95 95) u119 119),(R u34 Z2131 34),Z3595⟩,⟨Z593,(R u82 Z1329 82),(R u126 Z2361 126),Z3810⟩,⟨(R Z750 u31 31),(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),Z3956⟩⟩,⟨⟨(R u65 Z237 65),Z1027,Z1991,Z3325⟩,⟨(R u1 Z423 1),Z1208,(R Z2196 u59 59),Z3642⟩,⟨Z628,(R u27 Z1402 27),(R u63 Z2401 63),Z3847⟩,⟨(R u48 Z784 48),Z1789,(R (R Z2779 u50 50) u62 62),Z4023⟩⟩,⟨⟨Z310,Z1069,Z2040,Z3463⟩,⟨(R Z510 u66 66),Z1228,Z2258,Z3719⟩,⟨Z654,Z1490,Z2525,Z3897⟩,⟨Z811,(R u98 Z1829 98),Z2901,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4104,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z825 u112 112),(R u98 Z1840 98),(R (R Z2910 u119 119) u128 128)⟩,⟨Z318,(R Z1075 u81 81),Z2053,Z3491⟩,⟨(R u27 Z520 27),(R u27 Z1236 27),Z2276,Z3735⟩,⟨Z660,(R (R Z1499 u95 95) u125 125),Z2597,Z3907⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4153,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u27 Z937 27),Z1898,Z2965⟩,⟨Z342,Z1132,Z2102,Z3572⟩,⟨(R Z559 u91 91),(R u18 Z1290 18),(R (R Z2325 u111 111) u125 125),Z3789⟩,⟨Z719,(R Z1630 u31 31),Z2647,Z3935⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z997 82),(R u98 Z1944 98),(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨Z399,Z1184,(R u98 Z2157 98),Z3613⟩,⟨Z613,(R u27 Z1349 27),(R u126 Z2374 126),Z3829⟩,⟨(R Z772 u111 111),Z1751,Z2733,Z3966⟩⟩,⟨⟨Z281,Z1043,(R (R Z2009 u111 111) u119 119),Z3335⟩,⟨(R u65 Z441 65),Z1214,(R u123 Z2212 123),Z3665⟩,⟨Z634,(R (R Z1443 u91 91) u124 124),(R u48 Z2456 48),Z3868⟩,⟨(R u48 Z790 48),(R Z1796 u97 97),(R u126 Z2794 126),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4111,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z890 18),Z1854,(R (R Z2934 u59 59) u61 61)⟩,⟨Z323,(R u18 Z1083 18),(R Z2062 u112 112),Z3498⟩,⟨(R u27 Z528 27),(R u27 Z1247 27),Z2294,Z3756⟩,⟨Z666,Z1506,(R (R Z2616 u55 55) u59 59),Z3914⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4160 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,Z953,(R Z1903 u97 97),Z3001⟩,⟨Z346,(R (R Z1153 u31 31) u55 55),(R Z2114 u97 97),Z3578⟩,⟨(R Z564 u91 91),(R u18 Z1303 18),Z2329,Z3799⟩,⟨Z724,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2673 u50 50) u60 60),Z3943⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1008 82),Z1962,(R u63 Z3273 63)⟩,⟨Z403,Z1190,Z2170,Z3620⟩,⟨Z617,(R (R (R u27 Z1366 27) u31 31) u59 59),(R u63 (R u48 Z2388 48) 63),Z3833⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1768 u33 33),(R (R Z2748 u119 119) u125 125),Z3975⟩⟩,⟨⟨(R Z294 u66 66),Z1051,(R u48 Z2016 48),Z3349⟩,⟨(R u65 Z449 65),Z1218,(R u48 Z2224 48),Z3686⟩,⟨Z646,Z1455,(R u48 Z2460 48),Z3882⟩,⟨(R u48 Z796 48),(R u34 Z1802 34),Z2872,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4119,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z910 82),(R Z1874 u33 33),(R u123 Z2941 123)⟩,⟨Z331,(R u82 Z1103 82),Z2076,Z3536⟩,⟨(R u27 Z532 27),Z1267,(R Z2300 u61 61),Z3763⟩,⟨Z670,(R Z1525 u62 62),(R u123 Z2628 123),Z3919⟩⟩,⟨⟨Z175,(R (R Z967 u81 81) u91 91),(R u34 Z1916 34),(R u127 (R u123 Z3056 123) 127)⟩,⟨Z351,Z1158,(R u34 Z2119 34),Z3589⟩,⟨Z584,(R u82 Z1322 82),(R u48 Z2342 48),Z3806⟩,⟨(R Z747 u31 31),(R (R Z1658 u94 94) u128 128),(R (R Z2699 u114 114) u124 124),Z3950⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1012 82),(R Z1984 u55 55),Z3319⟩,⟨(R u1 Z417 1),Z1199,(R Z2191 u59 59),Z3637⟩,⟨Z622,(R u27 Z1397 27),(R u63 Z2396 63),Z3840⟩,⟨Z780,Z1779,Z2756,(R (R Z3979 u60 60) u124 124)⟩⟩,⟨⟨Z300,Z1063,(R u48 Z2025 48),Z3437⟩,⟨Z497,Z1225,(R u48 Z2241 48),Z3706⟩,⟨Z651,(R (R Z1470 u31 31) u61 61),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3886⟩,⟨Z806,(R u98 Z1826 98),(R Z2883 u55 55),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4127,(R u65 Z116 65),(R u65 Z116 65)⟩,Z924,Z1887,(R u123 Z2952 123)⟩,⟨Z335,(R u82 Z1121 82),(R Z2089 u33 33),Z3542⟩,⟨Z545,(R (R Z1283 u81 81) u91 91),Z2311,Z3774⟩,⟨Z704,Z1618,(R u123 Z2635 123),Z3928⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z981 18),(R u98 Z1936 98),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z372,(R (R Z1179 u95 95) u119 119),(R u98 Z2148 98),Z3596⟩,⟨Z594,(R u82 Z1334 82),Z2362,Z3813⟩,⟨Z751,(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),Z3957⟩⟩,⟨⟨(R u65 Z238 65),Z1032,Z1997,Z3327⟩,⟨(R u1 Z424 1),Z1210,(R u123 Z2199 123),Z3644⟩,⟨Z630,Z1411,(R u63 Z2402 63),Z3849⟩,⟨Z785,Z1790,(R u126 Z2781 126),Z4024⟩⟩,⟨⟨Z314,(R Z1070 u81 81),Z2041,Z3464⟩,⟨Z512,Z1229,(R (R Z2270 u112 112) u124 124),Z3722⟩,⟨Z656,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3900⟩,⟨Z814,(R u98 Z1836 98),Z2904,Z4075⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
