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
private def s2524997 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 933990) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8560118009301034123400) (lf 7583965257) (lf 3522875)) (node (lf 11879456909) (lf 132503030849705) (lf 121510733373595) (lf 3457393)) (node (lf 1269787) (lf 1531963) (lf 13282160193960214593576) (lf 10469531676)) (node (lf 4362346527) (lf 5973352521) (lf 16443449529) (lf 548918))) (node (node (lf 1630343) (lf 129205167055019) (lf 63227757748243) (lf 3162443)) (node (lf 14161191059) (lf 63225878454323) (lf 14832853149) (lf 3219847)) (node (lf 87421711769739) (lf 35738222026797) (lf 1941613) (lf 10603749406)) (node (lf 106113677893777) (lf 58829979639883) (lf 3326211) (lf 12483084346))) (node (node (lf 11476885643) (lf 15906218155) (lf 14564368533) (lf 3391835)) (node (lf 30238650343447) (lf 12416622771) (lf 8657772625) (lf 105562780467216)) (node (lf 1286173) (lf 11806492703664302850080) (lf 62129722695761) (lf 12885426211)) (node (lf 1482915) (lf 5436448843) (lf 3408159) (lf 933955))) (node (node (lf 13892968593) (lf 62125695688745) (lf 5973385241) (lf 3457383)) (node (lf 86871553228934) (lf 35737953558581) (lf 958565) (lf 113259898847256)) (node (lf 10551960966121102983190) (lf 1745101) (lf 64329148424243) (lf 1335410)) (node (lf 88859811084653856798556166) (lf 12322848423588720623686) (lf 3408175) (lf 14630559834)))) (node (node (node (lf 1204363) (lf 58827831877675) (lf 132505178595533) (lf 3350935)) (node (lf 11879587985) (lf 106114751766673) (lf 120960977551514) (lf 3391859)) (node (lf 32437539397651) (lf 1414163272303001642) (lf 15638012073) (lf 10469810204)) (node (lf 4362346525) (lf 7047028745) (lf 1999084) (lf 827446))) (node (node (lf 92919001325703) (lf 8633913991695816810658) (lf 119860996235410) (lf 3457359)) (node (lf 12013756563) (lf 63225878437907) (lf 778331) (lf 3408255)) (node (lf 120407060603027) (lf 35738221977629) (lf 13429734148748914294828) (lf 10604027934)) (node (lf 864779649745649808) (lf 99740291179273090748661770) (lf 3482023) (lf 12885450816))) (node (node (lf 95118293082253) (lf 1433647) (lf 48934106587207) (lf 3342685)) (node (lf 30238650327059) (lf 16443154581) (lf 12987084340327049003040) (lf 9664512016)) (node (lf 121506840682651) (lf 12953518240) (lf 13577380161132188991568) (lf 704547)) (node (lf 1482925) (lf 7315529805) (lf 3522847) (lf 15369617486))) (node (node (lf 11745353863) (lf 35737416605713) (lf 14564270233) (lf 3309929)) (node (lf 48932092911641) (lf 31339772715033) (lf 2007269) (lf 15369175064)) (node (lf 10805829787) (lf 56630687899719) (lf 1666395090623021106) (lf 11677491246)) (node (lf 3288670247) (lf 14027448523) (lf 3522863) (lf 131956025983066)))) (node (node (node (lf 1105927) (lf 58827831861259) (lf 132505178595473) (lf 3522881)) (node (lf 1812127763) (lf 132504104607913) (lf 6241869909) (lf 3178869)) (node (lf 50029859659795) (lf 102816351084699) (lf 1630362445917470762) (lf 131951865233436)) (node (lf 88521357631641) (lf 14564335817) (lf 1056863) (lf 16107044918))) (node (node (lf 900812294115631238) (lf 3288703019) (lf 6241853525) (lf 3359063)) (node (lf 117108525670547) (lf 102266595197074) (lf 6376087639) (lf 3539327)) (node (lf 120407194820755) (lf 1581121) (lf 15906726093) (lf 131951999451166)) (node (lf 417827) (lf 129207314800843) (lf 3326217) (lf 12885729344))) (node (node (lf 10671497355) (lf 166029477404710) (lf 12617996333166656897094) (lf 3473761)) (node (lf 47830836371463) (lf 31339772698647) (lf 63229100089443) (lf 85772107743256)) (node (lf 720662262378037388) (lf 581699) (lf 132507057856721) (lf 1335397)) (node (lf 1368103) (lf 15906480331) (lf 3260709) (lf 13825359950))) (node (node (lf 783713206245867654) (lf 62125695639569) (lf 51133398212635) (lf 3457387)) (node (lf 119307280490633) (lf 11511056563710483300376) (lf 1612345848116297798) (lf 10201481240)) (node (lf 18144022470681) (lf 56630687883271) (lf 2007221) (lf 11677769774)) (node (lf 7046832169) (lf 1712209) (lf 3473719) (lf 15704342629)))) (node (node (node (lf 4764917767) (lf 129204361732267) (lf 1728595) (lf 3227973)) (node (lf 5570453523) (lf 8855234388183685070992) (lf 6241755165) (lf 3342709)) (node (lf 50031738707987) (lf 12550750362) (lf 129758144512202) (lf 95668115193886)) (node (lf 106113677910169) (lf 8560262142083443769480) (lf 1056833) (lf 12482953274))) (node (node (lf 5033517067) (lf 7315267629) (lf 16443416787) (lf 3490135)) (node (lf 954862087250813074) (lf 7852171315) (lf 6376054815) (lf 10939924496)) (node (lf 120409073868947) (lf 35737953509409) (lf 132507057627309) (lf 442403)) (node (lf 1466531) (lf 981897982156300426) (lf 3162391) (lf 131954281152576))) (node (node (lf 11745239175) (lf 1450033) (lf 1777753) (lf 3162467)) (node (lf 84023517438318590189256710) (lf 1396146674501828630) (lf 15302680738) (lf 95667712540696)) (node (lf 990878240020267148) (lf 11953940565911115726914) (lf 132506990739632) (lf 15704809578)) (node (lf 30239724199943) (lf 14832738445) (lf 3162411) (lf 835670))) (node (node (lf 10035389090458612408328) (lf 97318524526737) (lf 12765570287955624935450) (lf 3244397)) (node (lf 7969822190145161576596) (lf 106115288604825) (lf 1908841) (lf 95667980976156)) (node (lf 18144022437905) (lf 1646665) (lf 1908953) (lf 131953073193006)) (node (lf 15637749927) (lf 5436465169) (lf 3277113) (lf 933989))))) (node (node (node (node (node (lf 1138823) (lf 131957099724906) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 5436416017) (lf 3244349)) (node (lf 14026940557) (lf 106114751783057) (lf 120410684874907) (lf 3482023)) (node (lf 17044376608779) (lf 33539064487979) (lf 16175145161) (lf 113260167282716)) (node (lf 2214830105) (lf 7047094345) (lf 134155989614776) (lf 13825065014))) (node (node (lf 11208417415) (lf 129204361715851) (lf 102157552558725185994768402) (lf 3359055)) (node (lf 10403111059) (lf 32439284424723) (lf 14832803997) (lf 3416479)) (node (lf 102815008792731) (lf 35738222026781) (lf 62129722712141) (lf 113260301500446)) (node (lf 106113677861009) (lf 50033081278475) (lf 3350935) (lf 128655343566906))) (node (node (lf 13624369291) (lf 15906250925) (lf 16443482325) (lf 3440987)) (node (lf 47830836387863) (lf 12148170901) (lf 5973352481) (lf 113259361976336)) (node (lf 33537051025429) (lf 106115288670369) (lf 62129722695729) (lf 12886237248)) (node (lf 1417385) (lf 6241755211) (lf 3440927) (lf 13825130574))) (node (node (lf 11745353867) (lf 35737416622097) (lf 5973286937) (lf 3178857)) (node (lf 1253401) (lf 31339772813337) (lf 1876195) (lf 10201251864)) (node (lf 1288081172622204954) (lf 1876181) (lf 1666395641519816786) (lf 11677384750)) (node (lf 92370185240710) (lf 1504253957957607498) (lf 3440943) (lf 15369715802)))) (node (node (node (lf 1335435) (lf 32438747488267) (lf 114912858316945) (lf 3375425)) (node (lf 97316510998665) (lf 132504104607917) (lf 990912328639266970) (lf 3424627)) (node (lf 32437539397643) (lf 1414163272303001626) (lf 1080992018976014504) (lf 15369207836)) (node (lf 2214797329) (lf 14027399367) (lf 1999068) (lf 1876022))) (node (node (lf 92919001391241) (lf 8633859947400709554314) (lf 14631461010) (lf 3490127)) (node (lf 14161240211) (lf 102816485367955) (lf 778327) (lf 3441023)) (node (lf 102814874558603) (lf 35738221912093) (lf 16175177963) (lf 15369224222)) (node (lf 864779649611399312) (lf 120410416455883) (lf 3514795) (lf 113262583201856))) (node (node (lf 112710479126669) (lf 26941189349415) (lf 48934106587159) (lf 3318163)) (node (lf 47830836371475) (lf 1098979476296319124) (lf 12987084340327048937504) (lf 128652524994576)) (node (lf 86322065875085) (lf 12953452704) (lf 13577380161132188991536) (lf 1335382)) (node (lf 1876141) (lf 7315628109) (lf 3178789) (lf 13825261646))) (node (node (lf 13892837511) (lf 62126769446957) (lf 119311240331416) (lf 3342697)) (node (lf 84628054252200188107210772) (lf 35737953542169) (lf 57731273482311) (lf 10201382936)) (node (lf 10671579287) (lf 56630687948871) (lf 2007157) (lf 113261375242286)) (node (lf 3825541159) (lf 14027448519) (lf 3244337) (lf 14630666330)))) (node (node (node (lf 1543577607) (lf 90068884478223274941366282) (lf 132505178579089) (lf 3547567)) (node (lf 3422740499) (lf 132503030800529) (lf 6241869901) (lf 3195253)) (node (lf 32437673615371) (lf 102816283967642) (lf 1630362445917274154) (lf 10469916700)) (node (lf 88521357631633) (lf 15638077641) (lf 25636634718) (lf 933942))) (node (node (lf 1138699) (lf 4094009387) (lf 7852499029) (lf 3408215)) (node (lf 99516339658901) (lf 1482805) (lf 6376087631) (lf 83572547584016)) (node (lf 102815008776331) (lf 35738222010417) (lf 15906726061) (lf 10604134430)) (node (lf 811043) (lf 120410416439435) (lf 3375377) (lf 15369502784))) (node (node (lf 11745239179) (lf 166029410254886) (lf 12617996333166656897046) (lf 3490145)) (node (lf 47832447049751) (lf 30239992635415) (lf 106993846205060452603936802) (lf 86871619387416)) (node (lf 8117288054694580748428) (lf 614467) (lf 132507057856689) (lf 835619)) (node (lf 30239724216359) (lf 14832771277) (lf 3309861) (lf 14630469718))) (node (node (lf 927837190414745734) (lf 62126769446929) (lf 50033349713947) (lf 3506539)) (node (lf 119309428007049) (lf 106115288703129) (lf 1612345848116297766) (lf 86871887822876)) (node (lf 18144022470673) (lf 113263121064070) (lf 2007273) (lf 15369355310)) (node (lf 7046897705) (lf 5436465229) (lf 3506487) (lf 15705350250)))) (node (node (node (lf 1122439) (lf 102815948431499) (lf 63227757764691) (lf 3260741)) (node (lf 10134659219) (lf 1466419) (lf 12839352759550854397980) (lf 3252619)) (node (lf 50031738707979) (lf 102816283967642) (lf 129758144512170) (lf 10603642910)) (node (lf 106113677910161) (lf 1663051) (lf 3162371) (lf 119859250413626))) (node (node (lf 1269899) (lf 7315365933) (lf 14295916693) (lf 3211609)) (node (lf 954862087519248530) (lf 4094107701) (lf 6375989279) (lf 95667175669776)) (node (lf 120409073868939) (lf 11806492703664571351088) (lf 15906480301) (lf 1335350)) (node (lf 1859747) (lf 1053955576194228362) (lf 3490073) (lf 12885835840))) (node (node (lf 13892722823) (lf 35737416622125) (lf 5973401685) (lf 3309923)) (node (lf 87421443301523) (lf 1396146674501730326) (lf 827491) (lf 10200989720)) (node (lf 990879889489035404) (lf 1679561) (lf 132506990543024) (lf 16107044899)) (node (lf 56628540203047) (lf 15906480269) (lf 3244331) (lf 15704342614))) (node (node (lf 82209907429036952849055752) (lf 132503030849709) (lf 12765570287405265141786) (lf 3342701)) (node (lf 7969822186296669536392) (lf 12953526441) (lf 62129454243913) (lf 10469425180)) (node (lf 35736342749209) (lf 5436416071) (lf 1908921) (lf 11677876270)) (node (lf 12416589993) (lf 62127843434513) (lf 3359035) (lf 1876082))))) (node (node (node (node (node (lf 1204359) (lf 15704408170) (lf 1204359) (lf 1204359)) (lf 32438747504683) (lf 7583965201) (lf 3277117)) (node (lf 10805715081) (lf 132504104607919) (lf 120960977617098) (lf 3506545)) (node (lf 32437673631771) (lf 33539064422427) (lf 16175145129) (lf 10469687324)) (node (lf 35736342732817) (lf 7047159881) (lf 16443613405) (lf 704566))) (node (node (lf 9740205152083657170950) (lf 129205167022219) (lf 120410819158163) (lf 3408207)) (node (lf 12013723795) (lf 63225878470707) (lf 14832738461) (lf 3359103)) (node (lf 120407194837147) (lf 33539064504349) (lf 62129722712109) (lf 10603905054)) (node (lf 725166411895472272) (lf 58829174300683) (lf 3416479) (lf 131953878499386))) (node (node (lf 13624500363) (lf 15906218125) (lf 14832803989) (lf 3490139)) (node (lf 30238247673863) (lf 16443154611) (lf 12987084340327049003088) (lf 9664380944)) (node (lf 51129237069837) (lf 106115221553312) (lf 62129722499121) (lf 13825064995)) (node (lf 1482921) (lf 7315497035) (lf 3473695) (lf 119860592590926))) (node (node (lf 13892837515) (lf 62126769446959) (lf 12691760790363645214744) (lf 3211625)) (node (lf 31338296188951) (lf 35737953558569) (lf 1908965) (lf 119856968712216)) (node (lf 1288081172622204950) (lf 125358554317000) (lf 1666395641519816754) (lf 102266258800686)) (node (lf 95668720124038) (lf 1504253957957607494) (lf 3457327) (lf 14630568026)))) (node (node (node (lf 1335443) (lf 58827831894059) (lf 132505178595529) (lf 3473729)) (node (lf 7674638256168252833928) (lf 132503030833297) (lf 120410617757850) (lf 3506547)) (node (lf 50031738724379) (lf 1414163272302936090) (lf 1925227) (lf 10469818396)) (node (lf 4362346521) (lf 14564270279) (lf 1933532) (lf 835638))) (node (node (lf 110511187435657) (lf 8633913990596238000266) (lf 5973385299) (lf 3211601)) (node (lf 14161436819) (lf 102266662445218) (lf 778319) (lf 3473791)) (node (lf 120409073885339) (lf 11658617006051033448476) (lf 132507057873101) (lf 10604036126)) (node (lf 319523) (lf 129206509478091) (lf 3547567) (lf 12885606464))) (node (node (lf 918820095555379338) (lf 1360113478899417126) (lf 48934106488855) (lf 3375457)) (node (lf 47832446984211) (lf 31339772796967) (lf 12987084340326780502048) (lf 131951059927056)) (node (lf 121506572230805) (lf 106115221553312) (lf 13577380161132188794928) (lf 14630469667)) (node (lf 1876149) (lf 14027432139) (lf 3195173) (lf 128656685744206))) (node (node (lf 13892968583) (lf 35737416572945) (lf 1794139) (lf 3391851)) (node (lf 101715094462613) (lf 35737953443865) (lf 57731273482279) (lf 128653061865496)) (node (lf 87971601793174) (lf 47834057990151) (lf 1675403389523623988) (lf 11677646894)) (node (lf 7046766631) (lf 13893198023) (lf 3408183) (lf 835685)))) (node (node (node (lf 4764803079) (lf 90068884532266470469812234) (lf 132505178546321) (lf 3178821)) (node (lf 5570224147) (lf 132504104607889) (lf 6241869853) (lf 3277173)) (node (lf 50029859659787) (lf 12550815914) (lf 1630361895557480490) (lf 10603487262)) (node (lf 106113677910173) (lf 15638143177) (lf 1056881) (lf 105565599039546))) (node (node (lf 2885902347) (lf 7315234859) (lf 14564368595) (lf 3424599)) (node (lf 117108525703317) (lf 3825639475) (lf 6376087583) (lf 85771570872336)) (node (lf 120407194820747) (lf 35738222010401) (lf 16175177933) (lf 11677319203)) (node (lf 1368227) (lf 129206509461643) (lf 3457297) (lf 12885737536))) (node (node (lf 13892722827) (lf 11879702699) (lf 12617996333166656798742) (lf 3514795)) (node (lf 47832446984199) (lf 11437233557518980268054) (lf 106994141352965631956762658) (lf 10200834072)) (node (lf 990879889489084564) (lf 680003) (lf 132507057660081) (lf 1335398)) (node (lf 56628003282983) (lf 15906513101) (lf 3326245) (lf 827478))) (node (node (lf 1187857) (lf 91882494649641645356941328) (lf 12765570287955625001034) (lf 3539307)) (node (lf 6789122479188201341064) (lf 12953526453) (lf 1612345848116068390) (lf 10469269532)) (node (lf 35736342749213) (lf 13423403142) (lf 2007257) (lf 11677777966)) (node (lf 7046766601) (lf 5436465225) (lf 3522871) (lf 16107044965)))) (node (node (node (lf 1237127) (lf 129205167038635) (lf 63228026200147) (lf 3293509)) (node (lf 10403094675) (lf 32439284441139) (lf 14832853205) (lf 3449251)) (node (lf 85232590831888008332066826) (lf 102816283967642) (lf 129758144315562) (lf 102265185058846)) (node (lf 88521223381137) (lf 50033081294923) (lf 3187075) (lf 12483076154))) (node (node (lf 1400971) (lf 7315234829) (lf 14832836821) (lf 3293529)) (node (lf 1237015) (lf 7852204085) (lf 6241853521) (lf 9664118800)) (node (lf 6862900449933387776138) (lf 11806492703664571351072) (lf 8855504637150434525356) (lf 12482723875)) (node (lf 10773348927599370633250) (lf 1053962173263995018) (lf 3162395) (lf 704579))) (node (node (lf 11745353873) (lf 26941189365777) (lf 5973401673) (lf 3342691)) (node (lf 87421443301511) (lf 1396146124410372118) (lf 860261) (lf 102264782405656)) (node (lf 1302559) (lf 1745097) (lf 132506722107568) (lf 16107462768)) (node (lf 56628003266567) (lf 1695823) (lf 3309867) (lf 16107044950))) (node (node (lf 9731940489) (lf 106114751783081) (lf 121510733439179) (lf 3285391)) (node (lf 7969822190145161576584) (lf 12953526425) (lf 62129454243881) (lf 102265050841116)) (node (lf 2214846489) (lf 5973286983) (lf 16443580633) (lf 12482723894)) (node (lf 11879653513) (lf 7583965261) (lf 3391803) (lf 15704342630))))) (node (node (node (node (node (lf 1335431) (lf 16107061360) (lf 1335431) (lf 1335431)) (lf 58827026571307) (lf 101553901283135817486237712) (lf 3309885)) (node (lf 11879456905) (lf 132503030849681) (lf 120960977617050) (lf 3539313)) (node (lf 50029859676187) (lf 32439015923739) (lf 132506789159081) (lf 119857237147676)) (node (lf 2214830097) (lf 5973286921) (lf 16376496348) (lf 14630469686))) (node (node (lf 84122371432583) (lf 6862972516324592599178) (lf 14228807826) (lf 3440975)) (node (lf 14161207443) (lf 63225610002451) (lf 995415378645057692) (lf 3383707)) (node (lf 102814874558611) (lf 33539064438813) (lf 13429720636300764741676) (lf 119857371365406)) (node (lf 864779649745649816) (lf 58829979607051) (lf 3449251) (lf 12483182650))) (node (node (lf 86321394720907) (lf 1062946280693907596) (lf 16443416725) (lf 3244381)) (node (lf 47832447000599) (lf 16443187381) (lf 12986931216839938277408) (lf 119856431841296)) (node (lf 51131384569869) (lf 12953518256) (lf 62129454063665) (lf 13825761358)) (node (lf 1876137) (lf 6241787981) (lf 3490079) (lf 13825253454))) (node (node (lf 13892968587) (lf 62125695688721) (lf 14564368537) (lf 3260777)) (node (lf 48929945346057) (lf 35737953558553) (lf 1941733) (lf 10201374744)) (node (lf 1288081172555055126) (lf 1630279) (lf 1666395641519685682) (lf 105564793733166)) (node (lf 1384489) (lf 1504253957890457670) (lf 3506479) (lf 128657491050586)))) (node (node (node (lf 89070240874630) (lf 58827026554891) (lf 114912858284177) (lf 3506497)) (node (lf 1204243) (lf 106114751733905) (lf 1810525) (lf 3539315)) (node (lf 32437673615379) (lf 1414162721943142426) (lf 1630362445917470794) (lf 128653330300956)) (node (lf 4362346513) (lf 15638012103) (lf 16376496348) (lf 15704342582))) (node (node (lf 756688309946753158) (lf 1417261) (lf 7852433491) (lf 3162451)) (node (lf 86321931657363) (lf 98968060313746) (lf 778271) (lf 3506559)) (node (lf 102815008776339) (lf 11658630518499183001628) (lf 132507057873069) (lf 128653464518686)) (node (lf 352291) (lf 129207314784459) (lf 3383707) (lf 119859653066816))) (node (node (lf 918828891648401546) (lf 166029477404714) (lf 47834326425623) (lf 3440993)) (node (lf 30238650327047) (lf 31339772796951) (lf 1859683) (lf 9664610320)) (node (lf 121506840682637) (lf 106115221553312) (lf 13577380161131920359472) (lf 14631067738)) (node (lf 1026919682631073954) (lf 14832738507) (lf 3227941) (lf 131955220676686))) (node (node (lf 13892968607) (lf 62126769446953) (lf 51133398278171) (lf 3441003)) (node (lf 119307817394327) (lf 11511025036863824265240) (lf 57731273252903) (lf 131951596797976)) (node (lf 1318945) (lf 56630151012359) (lf 2007253) (lf 119858445107246)) (node (lf 3825606697) (lf 114363102478534) (lf 3424567) (lf 1876070)))) (node (node (node (lf 2617434119) (lf 102816082665643) (lf 941365585509941392) (lf 3195205)) (node (lf 5570256915) (lf 7084346957107568115856) (lf 6241820701) (lf 3309941)) (node (lf 50031738740763) (lf 12550815898) (lf 130307900137643) (lf 10940039198)) (node (lf 88521357598865) (lf 14564270217) (lf 8657969217) (lf 113262180548666))) (node (node (lf 5033385995) (lf 4094042157) (lf 14832804051) (lf 3473751)) (node (lf 954848893111279762) (lf 4094074931) (lf 6376054863) (lf 86871082516496)) (node (lf 120409073901723) (lf 35738221944865) (lf 16175177901) (lf 11678277678)) (node (lf 1400995) (lf 129207314768011) (lf 3490065) (lf 128655746220096))) (node (node (lf 10671497351) (lf 96768768688294) (lf 12617996332616565440534) (lf 3539297)) (node (lf 84022336846697872777953286) (lf 1396146674501828646) (lf 106994141370980030466244642) (lf 10939990040)) (node (lf 990879889489084556) (lf 811075) (lf 132506990739664) (lf 15704342563)) (node (lf 56628540153895) (lf 15906611405) (lf 3162407) (lf 1876054))) (node (node (lf 10035389090458612408332) (lf 106114751783085) (lf 12765570287955625000986) (lf 3178861)) (node (lf 7969714099905612644488) (lf 12416622745) (lf 1612345298024710182) (lf 10940022812)) (node (lf 2214846493) (lf 13826056326) (lf 2007225) (lf 128654538260526)) (node (lf 12416524455) (lf 7583965263) (lf 3211577) (lf 16108003440)))) (node (node (node (lf 1368199) (lf 102816082649227) (lf 63228026216531) (lf 3342661)) (node (lf 12013707411) (lf 63225610018867) (lf 14832853197) (lf 3187075)) (node (lf 87421711769747) (lf 35738222026805) (lf 129207784521898) (lf 105563719991326)) (node (lf 106113677893785) (lf 58829979623499) (lf 3293443) (lf 15369453626))) (node (node (lf 1663115) (lf 11879686315) (lf 16443449557) (lf 3359067)) (node (lf 30238247673875) (lf 7852236853) (lf 6241853473) (lf 102264245534736)) (node (lf 8043492070650799079562) (lf 11806492703664571285536) (lf 1974385) (lf 12483584058)) (node (lf 1384611) (lf 1679437) (lf 3359007) (lf 835651))) (node (node (lf 13892837521) (lf 35737416622121) (lf 5973401625) (lf 3424615)) (node (lf 83573018345606) (lf 1515577) (lf 893029) (lf 105563317338136)) (node (lf 18144022454295) (lf 1876169) (lf 1085497268139327664) (lf 933923)) (node (lf 56628540137479) (lf 44535523139655) (lf 3359023) (lf 933974))) (node (node (lf 10805715085) (lf 97318524493969) (lf 121510733439131) (lf 3375473)) (node (lf 7969822190145161560200) (lf 12416524441) (lf 13282128667113555558440) (lf 105563585773596)) (node (lf 2214846481) (lf 7047028807) (lf 16443580601) (lf 12885426230)) (node (lf 15637815465) (lf 5436448785) (lf 3506491) (lf 16107044966))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d9a404c4df0a4d 0x1b02405c26704e6 0x202e40586bb04ca 0x20361fb84ad07c1) (w 0x16fa407c39106c9 0x204630585bf8d4e 0x182a409c69d0bc5 0x45c0b048158d4e)) (q (w 0x206601e8070902f 0x184240dc0a3062d 0x16ac30746118b5a 0xc5a40ec5c70682) (w 0x1a9c2ef481f8202 0x208e34e864e9043 0x20960c084af0999 0x164a413c5bf0c99))) (q (q (w 0x1932414c5af0d4a 0x1a9c352482b8d4e 0x1334416c5930c9a 0x17ee35385fa905f) (w 0x20c63ff84050d91 0x20ce39884050d6d 0x6f430e864b0ba5 0x16a4330483586b2)) (q (w 0x121241bc4f70cc3 0x1a9c33f48398762 0x103c1b2483b8d4a 0x16b42e4483d8816) (w 0x186434d8678907f 0x16da293c3590a4e 0x76c12645b78caa 0x210613283408cf3)))) (q (q (q (w 0x210e3f484950e21 0x1ac2422c6af0b25 0x1724423c5930b5a 0x179434185c48b93) (w 0x212e19187109093 0x213638c82210e39 0x213e202818b0999 0x214625484ab0fa5)) (q (w 0x93a429c11702c5 0x10241b24855841a 0x14721b9c38b06e6 0x21240b14857807e) (w 0x5f4060816490b3 0x2176120858890b7 0x155a2fdc5fb0c15 0x14ac28c485f8a56))) (q (q (w 0x218e17981ce90c3 0x18c432c74b001d 0x1cec031800e90cf 0x195432948698ec6) (w 0x183e265860f10d7 0x1c7a314c6830c51 0x1954315486d8b32 0x17ba437c5e70c57)) (q (w 0x209c26548718b4e 0x18fe353863e904f 0x1e522fec6a30bf9 0x16643d748738b32) (w 0x1d3e3a7800e90eb 0x3a307c60f067d 0x1cfc00747438e86 0x1aae35585928e7f))))) (q (q (q (q (w 0xd2a423c8470be9 0x218a43bc58d0486 0xeac244486385f2 0x1bc3e24879893e) (w 0x16a42f2487b8ede 0x1836306825110fb 0x1d2c3e18065001d 0x36c43fc4ad0956)) (q (w 0x1eb2440c19902da 0x1bc3b648838956 0x18d2442c4ab0f86 0x22262e188878d3a) (w 0x170a318c6a70c61 0x16b4343488b90e2 0x28c07046878a9e 0x1cee39d800e911b))) (q (q (w 0x164c2f286830d59 0x16b42f445e584a2 0x189a448c251111f 0x9dc1a54893910e) (w 0x225e24f8364912b 0x115444cc6310c99 0x16ae2d585c69137 0x6f42fb86a10b99)) (q (w 0x1f5c3a581ce8b8f 0x227630a83588bef 0x227e0db81b90629 0x228627384e90b11) (w 0x1752431c89f10c6 0x5b22d1c1bd0b46 0x227e09785d581b6 0x1d3a451c4ab0f31)))) (q (q (q (w 0x229609b8133025e 0x229e099812f001d 0xcfa454c285068d 0x1a9c31148ab8c1a) (w 0x1a8c32046238c9a 0x1712456c6330d4f 0x204c2f748af8c52 0xd2a458c2511027)) (q (w 0x107c3f248b38516 0x1a9245bc801116b 0x20562c9833f102a 0x22e63d083230e19) (w 0x22ee38983230f4d 0x3a40ec81d02c9 0x1d1c00747378e6e 0x12ac25787248e8f))) (q (q (w 0x22fe268872e917b 0x21240b248c18e66 0xdcc2ae48c384a2 0x1cb4082870c86e7) (w 0x195435748c58f42 0x231e2e481648d5f 0x23261c883950ab9 0xc322d4c5a90d01)) (q (w 0x98c1a0430d841a 0x98c30683408d03 0x2a415748cb8b22 0x1a2a466c3150632) (w 0x4b40d248cf8d3a 0x234e290855891a3 0xeea46ac19102d9 0x235e243848d079e)))))) (q (q (q (q (q (w 0x1a3e2b285ad0d1d 0x1f9246cc1fb052d 0x1ada46dc78703b6 0x1a8c2f648dd831e) (w 0xb0418b48df8d12 0xcf42fd830a91c3 0x232e0c788ca8bf7 0x238e129881305ad)) (q (w 0x233418b82030536 0x23964098252919b 0x228c152820d11c5 0x232c44182f5119a) (w 0x17c00786c50262 0x1e140ed806500d6 0x1f7c3a587db0f86 0x221442882df0fb2))) (q (q (w 0xc5a465c8bd095a 0x166a453c06b114e 0x42e588cd8d3e 0x81c10788e3837a) (w 0x23a602f86be91cf 0x1e62475c6a30d11 0x22f43a587c3114e 0x94a453c4ab095a)) (q (w 0x237c16e48ed841a 0x110405d48df8aca 0x237c15288a68883 0x1ac43280bd014a) (w 0x12ac25687c300ca 0x166c00048df917a 0x76c3ec459b8b3a 0x2406f459d8f0a)))) (q (q (q (w 0x8fc1a348ef8006 0xa943ef48f18456 0x23d611f822c91e7 0x121a47bc6a30bc1) (w 0x10341b248f9826e 0x23f60ed825291f7 0x13da2d6c5ad0c01 0x138c26c460183b6)) (q (w 0x146a480c1bb11ff 0xe4c20b49038a42 0x147a482c5590ab6 0x1f0a483c03d007e) (w 0x21441d889098956 0x14ac28d490b895a 0x243e2b58586921b 0x17ee2c883230bf5))) (q (q (w 0x161a488c56b0b15 0xa942fd49138a56 0x245625587848bf7 0x245e48589010a3d) (w 0x14642998317044d 0x34056891711fe 0x1ac037848d10fe 0x2144485816900ca)) (q (w 0x225e24e889691ff 0x12b44844917890a 0x23fe45e88ff1213 0x123448cc0a702d9) (w 0x2424035887f0262 0x22f447f88511216 0x23fe162858a90ff 0x243a485c8f70d11))))) (q (q (q (q (w 0x2442487c5630a42 0x4e4243491b891e 0x19c63418670923b 0x162a48fc2a50615) (w 0x1a8c3364921887e 0x1f7a492c5ed1247 0x10e4213492789a2 0x24ae2aa853c9253)) (q (w 0x1632493c9270fb1 0x1a74337492d8a42 0x1a2e2b1850f0d16 0x16341cd84190a42) (w 0x17a2497c489090e 0x228c12882a50d1e 0x23c41a3831904b2 0x21fc49784a10356))) (q (q (w 0x12b4442824910a2 0x22f4484805f00ca 0x76c46588df02da 0x24543ec87df124e) (w 0x12b4442887f0fb6 0x1d2c035800f0262 0x22f4428890900ca 0x228e2d683088d1f)) (q (w 0x13da347c0e30d1d 0x178c2d3865f0b3a 0x73a2cec267049e 0x14dc1a182910596) (w 0x16743ee85570aba 0x1b141b383eb071e 0x225c050868f0ad6 0x1f643ef84d10fae)))) (q (q (q (w 0x1284053816d0356 0x834071805f0912 0x4c424680ad114e 0x1d2c035800f10a2) (w 0x21fc3ed890900ca 0xd0e45e84ad110a 0x1a242b482a51229 0x99c12785e10b4a)) (q (w 0xd0c1f7840d0fba 0x1f7c45384d1041a 0x122420c80ad112e 0x1f6c2568885091a) (w 0x3c09887d710fe 0x2144032874b00d6 0x22f4484805f0d8a 0x23dc33643438fb2))) (q (q (w 0x167628a824f07d7 0x80c10683190f31 0x1f6c25688850d13 0x1ac007813110fe) (w 0x214448480650e96 0x17bc16b468f917a 0x249c3ed45a78b4e 0x23f43c245ef90fe)) (q (w 0x145433685a50bc2 0xd0c1cd868f0bde 0x221443f87db0fb2 0x16721a1c8bd095a) (w 0x2b4246839b124e 0x182c19f8323114e 0x164412785df0b5e 0x98c0c7887f0fb6))))))) (q (q (q (q (q (q (w 0x12b444288811106 0x644382805f0d8a 0x3c09880db02da 0x2424032874b00d6) (w 0xd0c37188bd10a2 0x1ac00781310d12 0x24243ed874b00ca 0x21fc2568851110a)) (q (w 0x4dc18c4343917a 0x1676290850e8b23 0x18ba2d2c2590ab9 0x18822d7c6150d3e) (w 0x12ac1a145df8d3e 0x1ac03787368687 0x1dac03487468bdf 0xec43d81310bde))) (q (q (w 0xec4246462182da 0x19b62b7858a8c5f 0x1b32344c2590a99 0x994347c77904c6) (w 0x202c347474b8492 0x197e34e865e8d1f 0x93234ec43d06c9 0xa6c18e48139026)) (q (w 0x1ed426887b690a3 0x21fe487850e90f7 0x3a2f4c6870bd1 0x233430a46878dae) (w 0x238a30ac3590002 0x3a36bc29d0546 0x10fc2c341bf837e 0x1f4c08687049103)))) (q (q (q (w 0x204e40982dc9107 0x133206fc0a701bd 0x19543424885880a 0x127c1d784888d0b) (w 0x22f61d883ee914f 0x170211ec23d1069 0x20b426446a38d46 0x233635386a89197)) (q (w 0x185246fc59308ea 0xeea1cec39d0746 0xe8e24384850086 0x23c616c888b02c9) (w 0x15a247bc137062d 0x156247ec515060e 0x67c1a449098522 0x205c3518640921f))) (q (q (w 0xc52320c11708f2 0x4140b046a3858a 0x194e3428652922b 0x13ee27d84010a91) (w 0x582342c84705b1 0x222c16c48478b92 0x1322497c1611117 0x59231ac6351046)) (q (w 0x1522411c4531112 0xa3c1a6493187ee 0x164c35786389267 0x24d62e488168d5f) (w 0x162a354c6a90b25 0x187c1ac4937891e 0x24e60b7816c8c3f 0x1a96352882b0989))))) (q (q (q (q (w 0x1ac231cc6550c71 0x164c187882b8b5a 0x24f60b687189277 0x232a2fac6130be9) (w 0x841f74613831a 0x250616f834c927f 0xd1a31ac63508a9 0x17c38c49438522)) (q (w 0x24fc1ba49458d76 0x34c0b0494787de 0x20ee41d85929293 0x193e327888708a5) (w 0xc3a30cc61906b1 0x45c23c494b822e 0x187630e8358929b 0x14024a7c2390a4d))) (q (q (w 0x254627884f703da 0x254e0c0818f1289 0xd62352c6a50b25 0xa5435d45af8b5e) (w 0x25560c0817f0ece 0x1232322c6550c89 0x20ac2c949578276 0x256606982d89057)) (q (w 0x146c28c80450771 0x20ae415830a92b7 0x132a4aec39b0a31 0x233423b482d905a) (w 0x48c18b48cd8b26 0x25861b583e092bf 0x5b2406c36b1019 0x6d40f249638076)))) (q (q (q (w 0xabe0dc82ae83cb 0x8a2113c1b7044d 0x6dc1164229836e 0x8ae0db822a845b) (w 0xac20f1c1b503c5 0x6e415642b18372 0x14f6273853c855b 0x1a3a285c4e50a15)) (q (w 0x1942f7468f8662 0x13660dd84d88bdf 0x84a47ac1b711e9 0x16644124213835e) (w 0xea61a983a8904b 0x13fa10ac1af0429 0x137428044ff89ba 0x15b6270856c8a03))) (q (q (w 0x108a294c4df0a51 0x6b40f0442386aa 0x13560d984d483c3 0x135a269c1b309a5) (w 0x12bc42d44d78366 0x24ae273892a90b7 0x213a40bc4b5102d 0x1654442484f8b2a)) (q (w 0x239e0d788e6910b 0x205a1a9c3530739 0x167c000417982f2 0x62d08000873b) (w 0x6f22cfc5cb0379 0x173c0de45a18b9a 0x17362e881bc8b97 0xd620dec5d30379)))))) (q (q (q (q (q (w 0x186c1ac45cf8c2e 0x1746358859286b3 0x16d22c9c6ad0b25 0x19542dd45b58d06) (w 0x174e34f86588b77 0x16f22dcc69f0b71 0x1a7c2eb45bd8d3e 0x176634f85d88baf)) (q (w 0x168230bc6a10d25 0x1a842e745a18d42 0x172e34d85ca8b9f 0x199a30cc69b0c31) (w 0x19f42e6461b8cfa 0xd6633e83588b9b 0xe7231ec64b0c79 0x192c30e439d8c96))) (q (q (w 0x16c630485b08c3b 0x3a000c6090001 0x70400741b5836a 0x6ee0dd800e8383) (w 0x3a0dbc1b7001d 0x1d4400741b98372 0x192e38b800e8c13 0x3a32ac755001d)) (q (w 0x1d7400746598ec2 0x19f637b800e8ccf 0x3a341c759001d 0x1c0e7400f8d72) (w 0x2e00581ce800f 0x1352006c00d039d 0xd5c26941cf86ae 0x13561ab84d689a7)))) (q (q (q (w 0x134a0e7c4db039d 0x136c26a44d389b6 0x135e1ea892a89ab 0x1902349c4b91291) (w 0xe844b04641896a 0x189635386248d37 0x6e234fc5fd0615 0xcf2350c00b000e)) (q (w 0xf5c2ad46ad8646 0x106020822a8d63 0x182a35cc0ab062d 0x20ec2a646f79052) (w 0x1d461d589468e2f 0x58a34fc69f0b81 0x58c38c4755915e 0x1d7601f83bc8eb3))) (q (q (w 0xf4115476187de 0x24ae37b83409077 0x2c00680070e6d 0xbe4179828b1293) (w 0x25863b983490696 0x1d561fd875507c5 0xd2a4b2c2df068d 0x233c313496784b2)) (q (w 0x189631284748c4f 0x25224b4c2df0691 0x25ae3b982f505f6 0x251a4b6c6f70679) (w 0x1484344496f8eba 0x10e621c858a8d13 0x114a497c2a5125d 0x7c0da4971818e))))) (q (q (q (q (w 0x25d62b5856292e7 0x256a4bbc61d0cd1 0x19c431b49798a56 0xdac26884510a1e) (w 0x1d8a4bdc41f0742 0x4c439b497d854a 0x15bc2c3497f826a 0x10641cd84849303)) (q (w 0x261608086929307 0x261e080829b062d 0x14624c4c4f90aad 0x8d4294498b879e) (w 0x1dcc4a442358a1e 0x2636247858c9293 0x131246fc3a111bd 0x21ac228847507be))) (q (q (w 0x1aa442288870d4e 0xfdc35243df8d56 0xf7e20f83de8d4b 0x263e25184a506c9) (w 0x22024c8c5a30cf5 0x63419e4881887a 0x25864b087669327 0x1aec4cac2950695)) (q (w 0x5bc0c6818b0ece 0xbe41798948932f 0xe3c1c585569333 0x156c1c985588717) (w 0x26761a087669337 0xd3a4cfc2950ab9 0x14d41d149a1852a 0xf0c1f049a38a56)))) (q (q (q (w 0x6244b049a5878e 0x25864cb86d902de 0x1cda4d3c3d10775 0x5b401f8057014e) (w 0x1d9a4d4c4870912 0x26ae0b781890692 0x191e30c86470935 0x15942b180990845)) (q (w 0x14b41d785188133 0x1d9c4cc86d8875f 0x108e0c481831356 0x15242a783cb129d) (w 0x26ae295858c929f 0x26b61e583c30a1d 0x16224d7c5a30cd5 0x16bc04c49b18a6e))) (q (q (w 0x16be1db84888133 0x25724d9c863121d 0x193c264495d8a56 0x26264c484f08c9f) (w 0x5824dac3f10aad 0xe5442f4827904e 0x4ac18c49b78722 0x122405584269373)) (q (w 0x26f61b584509377 0x109c35cc0ad0d71 0xc5c11f8040937f 0x270e20c85669383) (w 0x12224e2c39b0911 0x2405589c78776 0x2ea4e4c3a3084e 0x2ee07e80ff0136)))))))) (q (q (q (q (q (q (q (w 0x84a4e5c2df0679 0xf922edc5cb0bb6 0x1db41fb89cd86d6 0x164c31489ab0ef2) (w 0x140c42f49cf8eea 0x27461f883f70ef2 0x1b644e9c2fd0691 0x6240c1876713ab)) (q (w 0x274426589d782de 0x128437c884510d6 0x1dcc4e7848f112e 0x64c4d449cf8ede) (w 0x14d42c349a9824a 0x10641cd887e93a3 0x159243fc4870912 0x1d944be89d99222))) (q (q (w 0x233c491887f026e 0x1dd426886ab0d52 0x25f63b787770ef6 0x108c0c488770ecd) (w 0x273c4be87188847 0x1d9c17e86d892fb 0x160c16f834093b7 0x15743b3858504b2)) (q (w 0x1aec281899f0aae 0xfdc1fc84590ef2 0x123c26588cb07e2 0x1744308884510d6) (w 0x128437c89d713bb 0x1dbc3b9897d112e 0x275e296851892fb 0xd924efc50306c9)))) (q (q (q (w 0xd324f0c46908ce 0x25ac4ce49e385fa 0xf4c407499d85be 0x26ec24249e5887a) (w 0x279e299858c9377 0x128437c817713b9 0x9641a649dd912e 0x1d8c4c2876c93d3)) (q (w 0x233c42285ab10fe 0x134435489230d56 0x1b644f1876693d7 0x5bc0be818112aa) (w 0xd3a4aac77513d6 0xbf42c6834f8d12 0x5f40c086d90ece 0xfdc3ba89eb02de))) (q (q (w 0x20a433f89550ef2 0x273c3bb897d0ef6 0x1dbc3b989dd0ede 0x15c42c5495592fa) (w 0xc6405482ae92fb 0x233c2b149cf862a 0x12f41f249dd8d56 0x1db420f836b08a2)) (q (w 0x255442286390c56 0x217a4f5c7750ef6 0xfdc27a877909f2 0xd4c1f2801707e2) (w 0x115c22e845b0122 0xdac1ef847708ea 0x18ac39a8771083e 0x197c42286450c72))))) (q (q (q (q (w 0xf7e3bd89550d56 0x1db24f6c5711291 0xf7e3ba89eb07be 0x143c4f7c5211319) (w 0x237c20f876c93e3 0xf7c3bb877b13d6 0x123c4f343df92aa 0x26f620f89bc92ab)) (q (w 0xa342af46af8d5e 0x279e32984ca8abf 0x5824f5c5210b11 0xf4c1b249f38182) (w 0x27de1e6855693eb 0x25160be818b1289 0x27e61f7838d128d 0x24f24fdc4351071))) (q (q (w 0x2f4080893d82be 0x19140b7845308ee 0x107c42288cb0c72 0x11643bd876d13fb) (w 0x28062f7875893ff 0xd94501c3ab1375 0x119e2348467112e 0xf7c3b589451195)) (q (w 0x1dbc23386d908b2 0xf7c3b5877313fe 0x4044bf875888cf 0xd9c2288419091a) (w 0x89a3acc3ef127e 0x7a441a49ff8482 0x16c02a8736940b 0x22742ef83a8940f)))) (q (q (q (w 0x115c05e893c8753 0x5bc08083ef06ce 0x15a415c856c8bbf 0x15bc1b2493d8ac6) (w 0x282e29985889413 0xd924b8c45f12e1 0xd845014a0d8cda 0x225c4c083649407)) (q (w 0x117c1a089da9303 0x182c26588cb0a8e 0x276e16f88290c9a 0xdc26583fd0751) (w 0xea61cd84770bbe 0x20a432689530995 0x1c622efc3df0ed6 0x112c246816512fe))) (q (q (w 0xea423a497f8832 0x1a9c22e845b0c9a 0x1aa44fe8829110e 0x1da43b887790d56) (w 0xea620f83df0ed6 0x1622507c56b0b05 0x2846295885f0ae6 0xea6286876d0752)) (q (w 0xbf40b7834f0a31 0x11d436c84cb0736 0x16a422f864d0ece 0x27f441485df0d4e) (w 0x107c3bc86a90b26 0x18fc4ae8474869f 0xc22efc4cb0c9a 0xbf407f834d03fa)))))) (q (q (q (q (q (w 0x1c6436c80b500d6 0x25840bf818b0df2 0x1dcc26c85df02de 0x63c2ef463f8d76) (w 0x1aec1b2863f0ece 0xd3c2088409081a 0xf7c3b583a907e2 0x1db420f877309b2)) (q (w 0xdc406a8456869f 0xe7c1d3889d0b36 0x116c2b48475054e 0x221c46786a708ba) (w 0x134435586a913fa 0x1dc420f834f0eee 0x1d8c3ba87350ed2 0x2b418b434f8eda))) (q (q (w 0x89c1cfc139091a 0x90449f803d0e6e 0xea61d8851f0a32 0x1b644f189530ecd) (w 0x132c12c845f02de 0x16a4326854d098a 0xf7c3b585931052 0x177e3bc83f10eda)) (q (w 0x177a31fc6530a99 0x1dac1d885190a42 0x14ac3b984d907be 0x1dac1d885190752) (w 0x1dbc3b984d907be 0xea63bd8467069e 0x276c4bf89750b05 0x1aac46788870eb2)))) (q (q (q (w 0x1dac49f85d1107e 0x25144ea44d987be 0x13c426c865382de 0x251c1f7838f06ce) (w 0x1dd43bd83df0ed6 0x1d66355865f0eda 0xd6422486951279 0x13242a0845b09e2)) (q (w 0xde432985418996 0x143c29085231302 0x1dcc3ac839b0756 0xf7c3b587690ee2) (w 0x233c32f84d10eda 0x193435489230d56 0x1dec3bb87751052 0x136427846538ef2))) (q (q (w 0xfbc1b3838f12a6 0x1dd41ef876b128e 0x1366355865f0eda 0x1be438c84a11351) (w 0x63c0c481810d76 0x148c4c083790a82 0xe6c1d5850f0a42 0x1de4329876709b2)) (q (w 0x1dac3b487710ee6 0x197c268876d07be 0x1aa449186ab119e 0x1ddc3ba88290c9a) (w 0x25844ce44d98ef6 0x96412186f90b06 0x26ec1b984a10b0a 0x24fc1ae85030716))))) (q (q (q (q (w 0xdce3b9894707de 0x14842ab85031301 0xdcc1cd83ab0a1e 0xf7c3b5877309b2) (w 0x1844354892309a2 0x1dec3bb87750ba2 0x1be40c386ba86e7 0x121444b84a1081e)) (q (w 0x187434b893d0832 0x1dc43b985df0a46 0x13441ef876b0ed2 0x117426586ab119e) (w 0x19341f884c508b6 0x1de43b687751052 0x1ddc1ef876b07d2 0x136606d85ee87d3))) (q (q (w 0x1aec0bf87190c42 0x5bc36c83e90822 0xfc426284cb08be 0xea4414864d06e6) (w 0x119c3b6834f0ede 0xd3e3bd83df0ed6 0x275a1b9c43d13f5 0xd7425343a9875a)) (q (w 0x119e0d1834887d3 0x1316135826f0b45 0x58a2a0c2030629 0x5922efc7190202) (w 0x266423345ef81a6 0x1d660d083488ca7 0x1a724a9c2fd121d 0xa24431495d879e)))) (q (q (q (w 0x23ea4bac3490696 0xeb44a348fb8812 0x22041b2497f86b6 0x205a4ccc52b136e) (w 0x6541a5499d81a6 0x275e30e869693ab 0x1452212c425090d 0x216c3b149db8422)) (q (w 0x2bc0ce815493f7 0x17c38c89fb0db2 0x2636295898c93f7 0x281c02f85df13f5) (w 0x19342d588850d76 0x26343bc8829108a 0x1be424783df0ed6 0x177e3b7834f092a))) (q (q (w 0x24fdc5350b19 0x24c30f89f1074e 0x11442b4801906d2 0x18e449188eb08a6) (w 0x1dd426888450d52 0x1da43b885df0eee 0xd3c24884930e6a 0x1dbc3bd876d083e)) (q (w 0x25544f689368bbf 0x1ac057873692ab 0x40c8803301f2 0x34c05e80d50e32) (w 0x13ac3b18457019a 0x18e4475894f127a 0x20a442286a90cfe 0x25544c682ff0ef2))))))) (q (q (q (q (q (q (w 0xf7c3b587350a1a 0x187c20f84950df2 0x1da43b8861d0d2e 0x1dd41a784930922) (w 0x1aa4475893c89d7 0x1dd4275877709a2 0x117c30e86d90d2e 0x177c22c84bd08ba)) (q (w 0x124c248876d083e 0xd3c3b487710ede 0x4c438c44bd8ef6 0x13ae0808a0102c6) (w 0x122405589290b15 0x1dac24788390762 0x177e1a784bd07be 0x248c47584eb10fd))) (q (q (w 0x134442286a90b56 0x1dac24785df0eee 0x1dec3ba84bd07be 0x13640b644bd869e) (w 0x5bc0bf8719024a 0x114a26cc9450db2 0x21dc32944eb883e 0x1c640af847a8bbf)) (q (w 0xd9c1f7805f0736 0x1db420f845108a6 0x1cd620f84508ca7 0x12f41a784bf0ca5) (w 0x191431c83df0ed6 0x2c40ad4653908a 0x103c1b28a070106 0x5bc3b986530816)))) (q (q (q (w 0x125437c877b097a 0x1dac1a7848f0ede 0x254c3b3408387be 0x1aec0c5818f0db2) (w 0x125437c84bd0106 0x1d9a041c34f0ede 0x26a438c81810bbe 0x5bc21140b182de)) (q (w 0x251405886d88817 0x102c37c83df0ed6 0xd3c24784bd0106 0x2c426c86ba8163) (w 0x1dac041840b0df2 0x12f41a7848f07be 0x30c20f88228107 0xd3e06382da8163))) (q (q (w 0x1d821efc38d0ec1 0x102e1ad838d136e 0xf7e1ad899907bd 0x217c295857d0b11) (w 0x108e2be858a881f 0x14dc148897d1291 0x108e21185570aba 0x15f41b283d70b11)) (q (w 0x12f621e8773072a 0x14843b6897b0ee9 0x1ddc21184bd0aae 0x16643b38459081e) (w 0x282226cc5950ef2 0x140c2c6858b0a6a 0x15c42c145df8ee6 0x14dc148896b1292))))) (q (q (q (q (w 0x27b2329c5570aba 0x156c39bc5890516 0x25164b583469047 0x141441185370aa6) (w 0x13643bd46538ca6 0x1de42cc87670ca6 0x110c1b244d98b2a 0x15442ef83d30b12)) (q (w 0x16222efc7730726 0x242439b48238ae2 0x14dc4a247378ab2 0x13642ef87370aaa) (w 0x1de42cc87670ed6 0x23c226cc76f0b2a 0x189434d476f8182 0x25ac2c146258742))) (q (q (w 0x136404149098b0a 0xd941eb855689b3 0x1dcc1ef84bd128b 0x16643b38423087a) (w 0x28324a7c5950ef2 0x2556204840d13ca 0x16543bc8773129e 0x160c29b896a929f)) (q (w 0xd942b785df0e6e 0x253c3298409081a 0x16642ca87670ef2 0x136626c80830ee6) (w 0x131c1b580c71135 0x1aec1fc87750ec6 0x16643b38459133e 0x11a436c89970eda)))) (q (q (q (w 0x225c25e85950ef2 0x1d9c3b98423091e 0x226e2ca87790b32 0x253e1b284350745) (w 0x177c39b85350a56 0x1de444d839113ca 0x1dcc2cc85950ece 0x1dae3b584d90106)) (q (w 0x275a44dc0ad084d 0x131c20d856d07fe 0x233c43584530aca 0x143c3378673110e) (w 0x1d9426880c7054a 0x1dec3ba87630566 0x120411589490632 0x148435d803f0736))) (q (q (w 0x1db4121829112c2 0x155c4cf83ef0db2 0xe3423488c90df2 0x225c25084bd06f2) (w 0x103c2118777091e 0x16642ca87670ef2 0x11643b487710ee6 0x108e3b584d90106)) (q (w 0x102425ec92106c9 0xe444f285950ef2 0x1dac04187730846 0x1d9c32987788847) (w 0x20c329c5990b2a 0x14ac4e446bb8846 0x162c2b7858d0a6a 0x1cdc29b89088db3)))))) (q (q (q (q (q (w 0x1d9c3bc85df0db2 0x108c04185990b2a 0x28322efc4d90d76 0x102420686bb912e) (w 0x1dcc2ca86530ef2 0x20c26c84230bbe 0x161c2be85568107 0x90c2c444238a6a)) (q (w 0x177e163858889b3 0x2212329c259068d 0x203231fc4050c7e 0x43423b46d98736) (w 0x48408f873a8df3 0x1d8e22f87848e6f 0x1d9608781130001 0x1d9e12d825f0b3d))) (q (q (w 0xbae18f82eb0679 0x1da612d825f0379 0x1cea3b5c1370919 0x1dc63c5800d0016) (w 0x95a3b9c12d0631 0x1c3b84775850a 0x1de611083188ee3 0x242624480ab0909)) (q (w 0x121a490c22d04ad 0x1cea4b0c43d086a 0xee24c6c133025e 0x265e28f851b07a2) (w 0xf8a4d4c64d0991 0xa1c46449b78c46 0x1dc63c5877093af 0x27b614782f90699)))) (q (q (q (w 0xd2a4f8c2f30691 0x49c0aa49fd8512 0x281e2cc88449403 0x28260ab809d02b5) (w 0x78a509c2430b19 0x2a418a41f983f2 0xbe43b84a158632 0x61c3794a1785e6)) (q (w 0x262633089889433 0xb6a50dc897090d 0xb141574a1d924a 0x29400e81b8943f) (w 0x288e447824e9443 0x6e22f4c5e904a1 0x8cc4714a25814a 0x28a610f8318944f))) (q (q (w 0x27fe28f89ff0a31 0xb72515c3eb0a25 0xd9c27b48b19162 0x28be1d8851e945b) (w 0x238e0ee81d511c5 0x162c2c483d7094d 0x28ce13386be9463 0x214251ac2a50acd)) (q (w 0x214612682dd0406 0x93251bc8eb0acd 0xa9416b4a39911e 0x28f60ed84d29477) (w 0x123251fc1fd01f5 0x12842444a41884e 0x10dc2444a43824a 0x93a4abc957084e))))) (q (q (q (q (w 0x10dc2134a458406 0x127421c8a1a948f 0x1344288443986ba 0xdd61c683749493) (w 0x155a525c4d10ac9 0xf4428f4a4d8a06 0x26dc2664a4f8a36 0x114a4dbc59507ee)) (q (w 0x5fc3604a5181a6 0x14bc28d4a538e3e 0x2340c08a528a5f 0x34c4784a5582de) (w 0x29661fb83e294af 0x1742498c5951261 0x1c32c48a39146 0x1cfa52dc7fb0016))) (q (q (w 0x29763cf800b000e 0x95a52fc1310ba9 0x2c00381b7036a 0x95c01d897294c3) (w 0x85c50a821712e7 0x2972531c2170632 0x28544b94a5d801a 0x29860068a6094cb)) (q (w 0x10a2532ca650631 0x192a214c47f086e 0x3439580070016 0x343a1447f8e56) (w 0x299e3d980070016 0x702534c0690e85 0x29a2535c06300d2 0x4cc3a14a6980c6)))) (q (q (q (w 0xdac3d64a6d825e 0x7dc12b4a6f8f6a 0x9c40de4a7183f6 0xb0418a42718c3a) (w 0xfe420287ce94e7 0x29de24a86fc94eb 0xf8253cc52b0ab1 0x18c00743e18742)) (q (w 0x1a53dc06900ba 0xc6253ec2f505f6 0x2a060998a7f807a 0xc5a541c2af0639) (w 0x15dc42e4a219442 0x2a1e268878c950b 0x3d2510ca811441 0x37401480fd0882))) (q (q (w 0x2a061eb853c8883 0x29cc2c585890442 0xaac1894a89858e 0x2a2e11089968627) (w 0x235a546c2210a3d 0xd3248cc0091232 0x2a042c54a8f85f6 0x2a241a44a818b12)) (q (w 0x87c02c81b69513 0x16402981b49523 0x11fa029ca9104ae 0x27d2548c28104f6) (w 0xd8420b49f58886 0x2a561b589509527 0x2a5e02a805b0c95 0x8b254cc3f70995))))))))) (q (q (q (q (q (q (q (q (w 0x2a6e0e18a71007a 0x2a76146829308fd 0x9254fc02d01ed 0x13341f28387002a) (w 0x163200ac3f900f2 0x15a21c3c58913ea 0xa6c2cc86ab119e 0xd1c165841f0e3e)) (q (w 0x15ec39287331182 0x129c222872d0aba 0x263c393834308da 0x1cac2ae8503112e) (w 0x14ac4be83d70ae2 0x117c417457b9046 0x1c7c3698599031a 0xd0c17a82f70e4a))) (q (q (w 0xfc42a889e50b06 0x117c4d449f58e56 0x1b4c2cc8829031a 0xd0c17a82f70e3e) (w 0xd0c2cc86129353 0xf7c4bd87228c27 0x267c0d284a10e4e 0x1b4c309871f0692)) (q (w 0x116421e89e106ca 0x1ccc39689a90b06 0x123c2b8872b0e4a 0x27d42bd85530686) (w 0xf5c290852b0e5e 0xf7e2b8897d1046 0x15742c281fb0b05 0x20b22bdc5050aae)))) (q (q (q (w 0x184c36949a987e2 0x14d414889e10e3e 0x11644f285570aba 0x27d624785050e56) (w 0x166426588910cad 0x1c6438f818f03b6 0x2a7454882910d6e 0x22461f8871b04b2)) (q (w 0x1c7c369845f0c25 0x16142c182fb05fe 0x27d42bd88910ab2 0x123c1a187250e5a) (w 0x111c2c5457b8a0a 0xac17f80ff06ca 0x63435b86d3082a 0x111e395816f031e))) (q (q (w 0x19a449e844912a1 0x11741ac861d0d2a 0x132c41783c30862 0x23ac326850f088e) (w 0x1aa441486610ce2 0x1c8438f85990b26 0x14841f8853f0e52 0x23042ae855907aa)) (q (w 0x141453c872f0e66 0xd6639284ab0e5a 0xd64223c2fb068d 0xe643308a2c86b3) (w 0x230429a83650b26 0x1c86395885f0aae 0x166439085550b19 0x160c0ed856f0686))))) (q (q (q (q (w 0x7ec0fe87190e3e 0x14141ac8a910522 0xd66396871b0af6 0xd642aac5750b15) (w 0xd0c37b43598af6 0xf7c1ac847e8af7 0xf7e295858886b3 0x11e2390c5710b0d)) (q (w 0x10541b248918742 0x27d609684869183 0x942516c20d0a21 0xb9c4954a9190de) (w 0x164a495c18d0b32 0x1f0a41bc4d1106e 0x1bb254ec6e108be 0x117c3784aa188be))) (q (q (w 0x2a9613b83469547 0x215a553c03d04ad 0xbd423f48578446 0x31c31a4aa985f6) (w 0x18d61a186ed1542 0x1c5e2cb82730e2d 0x1a0a4f9c17113e5 0x1fcc53e800b001a)) (q (w 0xfba555c2fb05ea 0x1d82556c9e512ba 0x592557c35b0942 0x5bc376872f0186) (w 0x13bc1284ab18686 0x99c2a786350ffa 0x1b2c3bb878f080a 0x16a4558819b00de)))) (q (q (q (w 0x195c328888f107e 0x5bc40185950992 0xa9445846358686 0x20143d181db018e) (w 0x1ddc18c87fd0f1e 0x96414582850456 0x1bb424786350aba 0x12041d9839508b2)) (q (w 0xfbc556835b0ec2 0x18d63ed87f313ca 0x12840d5805f034d 0x2ab41ad87610c6a) (w 0x1b2a0d3c7f313ca 0x19344cf84c707f2 0x26f430986310f6e 0x11a437687fd100a))) (q (q (w 0x2372309c39508b2 0x24b42a646318302 0x194633f8635891e 0x1dde3c883f70f05) (w 0x22c6144828f0ee1 0x1b6a46ec0b301fd 0x624307499f8186 0xbdc46e460f8646)) (q (w 0x37439d48dd93c2 0x90c26b4aad81b6 0x2ae055842889af 0x27c2214c63114a5) (w 0x68c4f64a53833e 0x2a5e02f8a9693db 0x1a824a6c4b51299 0x103452646a1801a)))))) (q (q (q (q (q (w 0x294625c8a509563 0x1a6a275c4b109d5 0x12ec0b1469b8966 0x2ad625a88529567) (w 0x102a4dec4b31379 0x12e42f7440b8722 0x17be2578a068973 0x264a503c5951531)) (q (w 0x12cc35749938b32 0x29560ae8a548d5f 0x2a2221cc3630871 0x7142204a898392) (w 0x246609889188883 0x1d4246ec1cd11b9 0x1654352475186b6 0x1d5625d87548d4b))) (q (q (w 0x2c231fc5950c7d 0x6b447140b1896a 0x2a6625d89cc91c7 0x13ea00ac4ad0029) (w 0x12ac4b844fb8b2a 0x1cd6258873492e3 0x281a52cc4ad14b1 0x12b44db4a07895a)) (q (w 0x11060028440936f 0x237a256c4ad0d49 0x12dc31246a58966 0x237e25b897a8c4b) (w 0x14f24bdc3231029 0xfe41f24ab78482 0x2972255c4ab06d6 0xa0c1a5479f8f3e)))) (q (q (q (w 0x2ae6247848694bb 0x1c0a55dc4d109e5 0x8b255ec6b507f2 0x2afe12b8aa70482) (w 0x156a560c36b09e9 0x139c2ac4ac38a56 0x60c37f4ac589ca 0x14640228226958f)) (q (w 0x6541a44ac98a36 0x13fe4d784fe9597 0x1532566c16f0691 0x246453549eb93d6) (w 0x2b461d08514959f 0xc5a569c22114c9 0x14dc2c640418082 0x158e20f856295ab))) (q (q (w 0x1c005800d0375 0x173430244e389c6 0xbec13e83468c0b 0xc64021813e95af) (w 0x131430f4043942a 0x10e240804295b3 0x2ae256dc2670d6d 0x4e44b94ab98832)) (q (w 0x2b7e1b5872295bb 0x1642570c2a505b1 0x343434ae38406 0x1ba400386e90016) (w 0x2c003868295cb 0x28523f9c7f3001a 0x1c0db4ae7842e 0x1c3a34ae9801a))))) (q (q (q (q (w 0x2bae3e4800d0016 0x2bb63e581db0f05 0x28b2383c1050e0d 0x76c268824d07d6) (w 0x1dc452d8655041a 0x2c003879f0fe6 0xac615880b70596 0x28ae1068a2b10a9)) (q (w 0x76c28783eb04a1 0x1e9c3be87a109a2 0x69c1cd83eb9456 0x28446b81a7891a) (w 0x2bbe09880090596 0x2bbc05681a700e5 0x14004800d0262 0x69e21e80830562))) (q (q (w 0x8ac00480451481 0x6940d38591026e 0xd941c68343094e 0x34c4cf41a7887a) (w 0x16ac0b28511124e 0x93c2f085e71246 0x184c3ed42b18686 0x184e1a187e70f9a)) (q (w 0x1e6c3cc80b10db9 0x80c10683190f4e 0xd6404186130562 0x2b2c2508149155e) (w 0x10f41b2838d034e 0x27842c58343091e 0x135c2a9858308b2 0x139c290852b0a6a)))) (q (q (q (w 0x22a41a4816f0b12 0xa2c14a82591286 0x242c12641a7868e 0xa9426881db0aca) (w 0x8343b88655052b 0x24343f983150e7e 0x1c4a48a5b036e 0x138c350800d0016)) (q (w 0x69c2b584e90ae2 0xa2c12c89431152 0x27842c141a7868e 0x138e08b87068563) (w 0x1e7c51681db1439 0x1dd4268831512d6 0x6d432a81b7018e 0x1dc45728a5b0bee))) (q (q (w 0x1a8400680070fe6 0x148429585370016 0xbf417a82df09ce 0x15dc2c481a705f6) (w 0x249416b41a7834e 0xa9426881db145a 0xf142178976836b 0x15941bf81f10a02)) (q (w 0x13cc27b85150ad2 0x134410681b5049a 0x17c4338866110fa 0xa9416b85ed11d6) (w 0x117c05841b583b6 0xd0c52b87870db6 0x34c06086e28163 0x1df4106878e8be3))))))) (q (q (q (q (q (q (w 0x19f424a874e8c27 0x61c0c186b28e0f 0x43408b86f28eeb 0x242e00f81e29153) (w 0x30c3c241f783ee 0x19522f8c5f10db6 0x1fbc005800d000e 0x24960068a5a8fdf)) (q (w 0x1c7406081db1185 0xf8a4a1c6dd0f42 0x144a437c24f10de 0x1742289c5210736) (w 0x4144f949499472 0x25de0cd834a92d7 0x5b20bac1750d25 0x5ec19e499f803a))) (q (q (w 0xa8c16e417b85ce 0x84a51cc091143b 0x2906184830b006a 0x13840f582bd0379) (w 0x296e1a1884494af 0x28d2557c4a102a9 0x12842c54a35883e 0x1ff2577c7d30e0a)) (q (w 0xf941f1836b0742 0x1d2c40587b895e3 0x1e3c0ed87fc8e97 0x24ba579c25110aa) (w 0x20a2497c7850be2 0x28840b64af58686 0x147a57bc1231443 0x9943b643b7876e)))) (q (q (q (w 0x78600b81e095f3 0x1752093c12710c9 0xf2c2934afb823e 0x2bf633885108a4f) (w 0x24fa57fc3b11211 0x1a44324b018762 0x2c16089859a9607 0x2c1e140827b0bed)) (q (w 0x25b6257818112d9 0x1472469c4f911a5 0x17da584c52d075a 0xb3c4234b0b8092) (w 0x67c1a542cf9056 0x9f413b85f6961b 0x1b8c586cb0d14a6 0x2c3e0bb817d0e0a))) (q (q (w 0x17da588c0cf0b35 0xd2413e82770582 0x10142a64b138696 0x2c5e05780e0962b) (w 0x7e60fc89a90ab9 0x26a61a1859912f5 0x205258cc4950df1 0x15b258dc3430b32)) (q (w 0x175c2cf4b1d885e 0x1b1420287168baf 0x17dc140827f0fba 0x15c42c685210486) (w 0x17bc2d58ab515de 0x1c943d681410686 0xbfc28285828e2f 0x2c7e2d58ab495df))))) (q (q (q (q (w 0x4a44b94b21908a 0x1f4c24284870a2e 0x106449387db1642 0x1aa447585650ace) (w 0xa942c5856b0b1a 0x1eb42cc87850fbe 0x1e641a187170f32 0xd0c35447178e4a)) (q (w 0x2c8618585fd12e7 0x1f7c1528725020a 0x16643d683230f0a 0x1e643d687170e0a) (w 0x1e1447987988e2f 0x121c2b589c291e7 0xc2c58f85fe9387 0x1c9425087d3022e))) (q (q (w 0x2c8e0828162963f 0x41418585ff0b56 0xd0c3928b1f0e0a 0x182c2df81628bff) (w 0x10742324b1f822e 0x1a9c32684770992 0x1f7c42985c10b7e 0x1f5417281bd0c7a)) (q (w 0xde407187850e92 0x18f63d68599022e 0x84c13683a1080d 0x17740de84c50c5a) (w 0xf0430e861f0b9e 0x13242658039085a 0x1934187894d08ee 0x17042df85fd0d4e)))) (q (q (q (w 0x2c7c31e834110a6 0x1f4c1bc81170b32 0xc7c38284a1131e 0x1ef42ff83210646) (w 0x9243a487d70faa 0xd0c24787250f5a 0xc842168a048073 0xf0423b82d50992)) (q (w 0x19340bd82eb0682 0x2c7c41386a710e2 0x16642e085c30b7e 0xde408b88170c82) (w 0x1ef4250898f0fa6 0x123c3a487d70faa 0x1a7c4b5417b85ce 0x5ec3828323020a))) (q (q (w 0xd0c01c86e30be2 0x1e143cc88f30e2e 0x1c940c087250f5a 0xfc43240398f5a) (w 0x6445218a5f00d2 0x84e1a185d082f7 0xb9c16ac57b0679 0x36c43344078dc6)) (q (w 0x166c00885ff82da 0xb9417082310b3e 0x46c08c833d0612 0x20ac30885ad0202) (w 0x1f4c1a185d1102a 0x1f543de819102f6 0x1eb43c287990e92 0x1e1420388f30072)))))) (q (q (q (q (q (w 0x174362417b8f5a 0x5ec31ec18f0c5b 0x5ee01c87ad0b32 0x17fc031811f10c9) (w 0xe4320c19100d2 0x15ee2bd83408d3f 0xb9c2cc871784b2 0xdc1f148178dc6)) (q (w 0x80c3e1893b07f2 0x7442cd825700de 0x3141368a3b0b3e 0x24ac2fa862b017e) (w 0x1b142e888450d0a 0x1f543de81930686 0x214e15282e70e92 0xcc0b6811f1605))) (q (q (w 0x28ec0f4859f0b36 0x17d405e80bf018a 0xd0c2e886851256 0xb9c3a487d50f7a) (w 0xce3ef8853054a 0x1e1434f86e3102e 0xc7c19080390b32 0x18f43cc87ad02f6)) (q (w 0x37a05fc0390f5a 0x220c0b68487003a 0x249c52040c58202 0x10642cf85690bb2) (w 0x220c19e848705c2 0x18442d688eb0202 0x1aa4415826d04d2 0x1f7c15288150ba2)))) (q (q (q (w 0x1f540cb83430d8a 0xe412487850e92 0x1e6405f87050646 0xc8c3c284070f5a) (w 0x1eb43cc80bf0e0a 0x17fc0808b2081bf 0x17ec415417b80d2 0x5ec37180c505ce)) (q (w 0x1e1406f87df054a 0x2fc38283230072 0x162a062c7ad0f32 0x40444188cf1386) (w 0x1eb206fc82b0d56 0x624062417b8b32 0x2fc38287ad02f6 0x316152882a817f))) (q (q (w 0x195c2d6891f0fbd 0xd0c44181890996 0x156c4cd83f1112e 0x101e382848f0fae) (w 0x176640a82730c59 0x1904371818d0e2d 0x140c0fb85828bf7 0x266c2c2852b157e)) (q (w 0x17ec3eb898f1192 0x1e1432086e305ce 0x7de3d68039017e 0xca2ffc18d0bb1) (w 0xd0c2ff831f0642 0x7dc3ee86410dc6 0x190437182e70bf6 0xe43d687850f32))))) (q (q (q (q (w 0xfe403787c28067 0x183c01c82870d8a 0x1c1405f848f0686 0x9643d687990066) (w 0x1f74202862c83ef 0xe41a1860f03ee 0xcc38280bf091e 0x7de12c87ad0f32)) (q (w 0x14ac55f801f03f1 0x1e142ec87dd080e 0xc8c05f848f0072 0x6241a181f70f32) (w 0x166401987050f5a 0xc9c2cf40338f5a 0x17c40bc87d28073 0x2fe58684a10dc6))) (q (q (w 0x2aca0bcc2c70b15 0x25f42fb41f78b92 0x20b20fcc27d04ee 0xa943424407880a) (w 0xb7c17e87df0be2 0x7e43c28725068e 0x1f742ca83430f32 0x20b22e4c033034e)) (q (w 0x9c403d45d9892a 0x118424c8147064a 0x37c07385b508c6 0x1a142c9882f105a) (w 0x16543a487d50f7a 0x69c3ee84050e0a 0x1b8c11787df054a 0xb7c17a86c50bee)))) (q (q (q (w 0x2b5c0b781950332 0x17241a5834712ee 0xcc0fc87850686 0x2c8c382407b8f32) (w 0x132c32b883f017e 0x123c14186c5080a 0x69c3ee85950686 0x209a05fc725161e)) (q (w 0x1f4c3628117080a 0x1c9424784a10342 0x1f7a06fc5950686 0x37c3828105125e) (w 0xd1c16f82fd0be2 0x1e6458780bf0696 0x1c9401981a70fba 0x279a05fc07b0686))) (q (q (w 0xbd41a489eb02de 0x1b142fb84050ae2 0x165412c828304ee 0x37e56b81a70fba) (w 0x25dc0b784070d89 0xd0c2ca80df0696 0x123c05f81a70fba 0x592019c03300f6)) (q (w 0x43c089859b019e 0x17bc16787670b56 0x1ee0c0896d102a 0x1ee03d82e112d9) (w 0x94c27b820d09a9 0x174c2dc80d90032 0x28ec14e82a30ece 0x2fe0ed82d705b6)))))))) (q (q (q (q (q (q (q (w 0x13cc27b837f0a01 0xa8c51c882a81b3 0xd9206fc5d10bea 0x51e2ad88c907ae) (w 0x167c0fcc10f1609 0x9c60648b10845f 0x82c0ec81d30dad 0xbd41a4429d840a)) (q (w 0xb3e10688a28547 0x166419d8993017d 0x13e453c87dc817f 0x94427a825904ca) (w 0x8140de839d0032 0xc2416e87db0416 0xb843ef82a5059e 0x17d432f80bf05ca))) (q (q (w 0x37c2fe8611111e 0x1aa403d85d10d56 0xd0c3a487d50f7a 0x1e643c281db0b32) (w 0x1ee3d680330eda 0x23ea05fc24b0675 0x2c742b440df8ade 0x1a6426984078aca)) (q (w 0x13562cf85a30ba6 0xb5a27ac2e505c2 0xc2410284f5017e 0x17f447586110bea) (w 0xa9416786a90ba2 0x1e643a487d50fbe 0xd0c019876d0f0a 0x1ee3d6807b0b32)))) (q (q (q (w 0x1f7c51d833304a1 0x76c2e8888f0bea 0x1ec3ec85990686 0x1db43c287990f5a) (w 0x814126407b8066 0x13d64478252817f 0x76c12845b58ba2 0x28ec16f86530b93)) (q (w 0x16542e8888f0bea 0x76c3ef81a70fba 0xcc3b687850f32 0xce3ec807b0686) (w 0x51a03dc5f10e49 0x21241274147887a 0x174e28285f68ba3 0x11962e7863b08c9))) (q (q (w 0x173e11f82430a39 0x156c2ae853913bd 0x17ee20988c08a73 0x83418445398a72) (w 0xa4c14685f68bff 0x18b626885688c1f 0x14a231dcaa71241 0xf14294463d9322)) (q (w 0x1a7e4c7866c8c83 0x145236bc5711501 0x1c5e26886a91246 0x168c40bc66b01b1) (w 0x212620f8566904f 0x115a429c21f1371 0x187a433c35106aa 0xffe22e845b07fe))))) (q (q (q (q (w 0x9b6172826d0681 0x220e069888b0d25 0xadc196c6050659 0x222e1b586008c0b) (w 0x29d436183f70d99 0x23061fc87c49147 0x104428282930ab9 0x17c406386d291e7)) (q (w 0x14be10e852e9243 0x2ba2497c2651029 0x23ac424494d8016 0x263c4fd83649093) (w 0x17960ed85e492d7 0x211c31c846f08a5 0x20da4b6c8451196 0xc524c8c1db06d6))) (q (q (w 0x1fec49240418082 0x116c24c8834924b 0x141c2ae499388ba 0x11428b89a68a0f) (w 0x26e62e78ac2934f 0x270e0ed8a911399 0x277e3e980d30f0d 0x11e21ffc5a307fd)) (q (w 0x1aa441686a70782 0x125438946a98926 0x49e095812693cf 0x4fa502c04902ad) (w 0x280209fc003000a 0x45c3be4a39815e 0x239647282dc9483 0x3d2497c597125d)))) (q (q (q (w 0x63c35a4a758056 0x76c5604a918312 0x2b061b584f6954f 0x2b0c2958393070d) (w 0x3433e4a7994f2 0x25ea574c00b000e 0x12842c6497b8312 0x1c0068666960b)) (q (w 0x6243814b0f8016 0xa9420f85689623 0x25ee2cc897a963b 0x2c7e08c811b0739) (w 0x1852178c5c705e1 0x5dc37f45c78836 0x252e106894a8c2b 0x11ea591c4950dfd))) (q (q (w 0xd22592c115074e 0x8fc4a64b278332 0x1bf2595c1ff1653 0x76c55d4b2d82ee) (w 0x2cc60d38802965f 0x1ad2599c863068d 0x1cc259ac17702fe 0x8344014adb95b6)) (q (w 0x72414c4b378f4a 0x68c4d04b39838a 0x2cd450c86b69343 0x28ce51987a49433) (w 0x28b259ac1771229 0x5f436f4b3b89a2 0x6343694b3d8302 0x48c4704b3f8302)))))) (q (q (q (q (q (w 0x117c061896c9683 0x2c003874e92db 0x5dc368474f801a 0x60c3794b4382fa) (w 0x2c3a5a2cb430da6 0xdac3ff47f78fee 0x2d1e1fb882e961f 0x25da3a7c7e30e9d)) (q (w 0x253418a47e38512 0x1b8c0c586c49693 0x1b440c586b49697 0x68454747758eea) (w 0x62c3694b4d851e 0x5f43594b4f82fe 0x1baa5a7cb4f0d6e 0x60c3814b5188be))) (q (q (w 0x60c3884b538dc2 0xa241a24b558dde 0x27fa5acc1a116af 0x14ac5644b5b8762) (w 0xc5c21c889a96bb 0x226e09684a113ea 0x27f25afc5050401 0xfe43674b618342)) (q (w 0x13645404b638fa2 0x2d9653b879a89b3 0x1e6a5b3c2430531 0x134443f4b69820e) (w 0x231408287130e1e 0x68c49948c58202 0x216642c824e96d7 0x1f72385c70b15d1)))) (q (q (q (w 0x1f6a574c6ef08be 0x117c3cc4b6d9542 0x9243a547998dba 0x295e0d68a568e97) (w 0xf824e6c4b71399 0x12a458c43e18966 0x12be2578b348953 0x206a25ac4b51649)) (q (w 0x165c420481b814a 0x13fe26e84fe9083 0xa72293c4df0a4d 0x137c31e429d8362) (w 0x12c62588af08c7b 0x231a29cc1cb0a71 0x12dc4c84af18976 0x10e0218318896f))) (q (q (w 0x22420fbc4bb03ed 0x2b140a344b38966 0x12ee1468538828f 0x271a29cc35d1525) (w 0x235c213843706c2 0x1b1c24a86b4886f 0x26463508b489123 0x1cb24e3c23f0455)) (q (w 0x30c48a4a9395be 0x2cdc13386ca8187 0xdac3f24adf841a 0x2c9622a84eb1633) (w 0x1ef259ac3fb1399 0x4343f2486790ce 0x242432c4b498e1a 0x2dc612a851c96df))))) (q (q (q (q (w 0x1c9a5b9c27d0699 0x25325bac8a909c6 0xfdc4e64b77842e 0x2cf459f871e96f3) (w 0x2df60c586c096f7 0x2dfe534818f14f5 0x2e063ca818d0db9 0x6aa5c1c197113d)) (q (w 0x48c33e4b8580ba 0x123c327467d825e 0x193e24684890832 0x1c7a5becb7d0dbd) (w 0x88c1db46158c2a 0xede0ce81508447 0x6e60dc81b70639 0x1bca591cb230f5d))) (q (q (w 0x185630a81890302 0x2e1e3d581810e45 0x1cb25c4c4a1090d 0x192a5c5c7b50302) (w 0x2b625c6c7430302 0x20ac200842d056a 0x12a419e88cb0d52 0x12544bd810d0bb2)) (q (w 0x1914414860b0646 0x1bdc3404829908a 0x6c40d985688def 0x18b620f862c9057) (w 0xfba422ca6f0f55 0x230436343ef91f6 0x1e5459d87ba9183 0x1aca56cc7b70f6a)))) (q (q (q (w 0x2b4259dc18f031a 0x61c3604b8f89a2 0x1eca360ca910dfe 0x171a5c8c72b0302) (w 0x4ec4ab45c78842 0xbc1cc413b8012 0x1096098842492af 0xf461b083d11375)) (q (w 0x139627284e70aad 0x139e1d9803b0911 0x183642082650c19 0x210605e82df15c1) (w 0x1ea285c50b0b05 0x149441a407b9242 0x2e4e145894c906b 0x16ba5cac0030779))) (q (q (w 0x7f401745af826a 0x199a017c55d0732 0x1cba5cbc12f0266 0x2e6639387230d4a) (w 0x2e6e1a1811708ed 0x1eba5cec1810f6d 0x63c3654b9f8302 0x2e7e5cf87269743)) (q (w 0x1eba5cecb9d0e5d 0x6343764ba38966 0xbd45654ba58f6e 0xd0c0ed85b4974f) (w 0x173c1e986b08b6b 0xbf45a743d3879e 0x2ea602886828d63 0x1fa25d5c27d151d))))))) (q (q (q (q (q (q (w 0x1fba5d6c7c507ee 0x2d365d38b4d16c2 0x266a5b9c2f916e5 0xd6c1f44baf8a56) (w 0x1c8c1fb873087d3 0x2ece132833a9763 0x2ed62ca85990f71 0x15625becb3b16f9)) (q (w 0x27b43854abf957e 0x2d3a385c9f1112a 0x29725dbc16f14ba 0x2c443d54bb98342) (w 0x1ee40c487109623 0xd0c4658b11095a 0x212e42587b89777 0x1af25dec28f151d))) (q (q (w 0x1dfa5dfc6c903b6 0x6da5e0c7b50b6a 0x76c3c8421f843e 0x3b40a84bc38ffe) (w 0x1aae1a186aa81db 0x23325e2c1810e35 0xa445c948cd8686 0x2e165c2816c9727)) (q (w 0x5825e3c5050aad 0xd0c0b241618686 0x11461a1845082cb 0x1322266c3430999) (w 0xd0c0b144c98686 0x59e1a1816682c7 0x11e2427c343109d 0xd0c23b44798686)))) (q (q (q (w 0x11d61a1847488ef 0x131a265c3430995 0xd0c22a44c78686 0x115e1a1845688ab) (w 0x11ea229c34308a5 0xd0c1f1447b8686 0xf961a183e487c7 0x231a1f3c34307cd)) (q (w 0xd0c46148c78686 0x20761a1881c9187 0x232a478c34311e1 0xd0c44248cb8686) (w 0x24561a18914910b 0x164a342c3430d09 0xd0c49d45938686 0x211e1a188469277))) (q (q (w 0x20a4d2c3431349 0xd0c31f40838686 0x20be1a1882e8c7f 0x20da37cc3430df1) (w 0xd0c4ee48378686 0x24ae1a1892a93bb 0x27ca416c3431059 0xd0c43749f38686)) (q (w 0x250e1a1894290df 0x2052167c343059d 0xd0c2ec48158686 0x1c5e1a187168bb3) (w 0x17924a4c3431291 0xd0c4e145e58686 0x1aa61a186a89387 0x25b24bdc34312f5))))) (q (q (q (q (w 0xd0c3b7496d8686 0x24be1a1892e8edf 0x2162062c3430189 0xd0c59248598686) (w 0x30e1a180c2964b 0x1bda433c34310cd 0xd0c5a346f78686 0x24d61a18934968f)) (q (w 0x20a2327c3430c9d 0x69c40343438686 0x16643dd48298b2a 0x230a414c8291793) (w 0x18e422a48c383b6 0x17c403d871a9797 0x17c64a1877c80f7 0x255a444c88908ad))) (q (q (w 0x6c1cc437786ee 0x1a9c23b401b8042 0xbd453040218b82 0x12c43ed494385f6) (w 0x230c3ec44b18742 0x273a461c7250f0a 0x2dda4abc34705ea 0x111c4ab82f51142)) (q (w 0xbf45934b77868e 0x2f3610b8246964f 0x187a5e7c04702a5 0x1532230c46108c6) (w 0x193433f84cb0796 0x124c26543cb87fa 0x101403c446387e6 0x22be45783e480f3)))) (q (q (q (w 0x58a0acc0a102b1 0x17440b24bd1820a 0xf6c1eb815a8ba3 0x3be235836501de) (w 0xd400b81eb144d 0x58c128824f0122 0xaec41f888f02ca 0x188e31184ca802f)) (q (w 0xcfa27fc1f309fd 0x5e3088341002e 0x289e0b6811f0cb1 0xcea5e9c05100ae) (w 0xe740de82e1063e 0x74c0ec82050416 0x18444478251049e 0x2f5602886588677))) (q (q (w 0x2f4c3674bd780ae 0x1ccc0c48713031e 0x2f525ecc16f0302 0x1b3c5ec80db01ba) (w 0x6340c787330de2 0xbf45654bd58302 0x1b3c0c586f117b3 0x2f6e5ea87bb00a2)) (q (w 0x2f7606e80db0cb1 0x1fec56587e314f9 0x1b3c5ea87bb0cb2 0x2f6c5ee86f10316) (w 0x544040897697bf 0x1b3c5ef809b0146 0x2f6c5ee86f10316 0x2f6e5ea87bb02de)))))) (q (q (q (q (q (w 0xa2414789f11249 0x1bc43678bdf93c6 0x2f6c3898183030e 0x2f6e5ea87bb02de) (w 0x2492446c0031119 0x2f8e17c8be185e6 0x7432c4be5868a 0x542446c0a3111a)) (q (w 0x20414789250166 0x3b45ac4be597ca 0x1c4c4468be50092 0x5fc0bb86f10d9e) (w 0x5bc5ed873302fa 0x2492076cbd50f76 0x22365f180b31266 0xd12499c15116c2))) (q (q (w 0x24cc44680f50116 0x1b3c3898b6117c6 0x5b4399817f02ee 0x3b45ea87bb02de) (w 0x2d845f187588117 0x223653a89248eb3 0x5dc36787590e25 0x1d665ea87bb02fe)) (q (w 0x3e440384590959 0x12543f18be31342 0x1f4404e81310fd6 0x61c367805f17ae) (w 0x1d643998bd90e26 0x2f543dd816f0116 0x2f4c389408b81da 0x62c0c187330d9e)))) (q (q (q (w 0x3b404586f102fa 0x20fc109408b82de 0x2320b3c16701db 0x3c6025815301e2) (w 0x5b2256c20d1275 0x6241a147598332 0xe3445e43438b2a 0x16544b649338722)) (q (w 0x29d6133824e9343 0x26f25e9c0c70efd 0x2332449c9cd1126 0x104c4c04bd5883e) (w 0x4144414bdb882a 0xa944414be5854a 0x2f9e20f847a9107 0xee25f4c2810105))) (q (q (w 0x94404143b9879e 0x22be457816497d7 0x1dfa5f6c59914cd 0x1ed43db87bb036a) (w 0x6d62cc87b10f52 0x72c5f647a98106 0x8aa0e3c1cd038e 0x73611f803d04aa)) (q (w 0x21724e8c57313a1 0x19c116485d8ade 0x40423b4bef8452 0xa6c2e083170d4e) (w 0xd6403d80b102ca 0x21d420f806f0852 0xbfc5f640b182f6 0xb7c41d80b105ee))))) (q (q (q (q (w 0x16242a888290b06 0x15bc247885d17de 0x2ed40e68ac511f6 0x21762cc87b48163) (w 0x2a822c7c5370b1d 0x221c41484eb1492 0x5942e085c31246 0xbfc214835900f6)) (q (w 0x14842a8858300de 0x20ec4be858914c2 0x15bc058885d0b1e 0x2b140bd887511f6) (w 0x2c60e68203176a 0x14d428183bd128d 0x2ed42ad855d007a 0xd92058c1cd0162))) (q (q (w 0xf7c2b788fb12fe 0x16642958ab10f66 0xe1a058c0b1176a 0x16643db44d789ae) (w 0x1eec441877e8b1f 0x29cc4e748838b32 0xb7c0da887312ff 0x160c2a883869493)) (q (w 0x242e48582568aa3 0x14fc524808314e2 0x15bc05884d70aa2 0x71c206840906ca) (w 0x135c480890c89af 0x7ec2ae44d78162 0x140c4b745518a0a 0x2b0c2ad855d0a6a)))) (q (q (q (w 0x154c2bf858892df 0x45c441457f92de 0x21cc037842910da 0xa5c5f682c1062a) (w 0x21d42bf85570a6e 0xb7c4b780b102f6 0x2b622bfc4d70aa2 0x16643bf4a718b32)) (q (w 0x223c12681db14e7 0x20c1068a710cea 0x163c550c85d0502 0x15c44e7887317da) (w 0x14dc29585530b06 0x16325f7c2590a42 0x24341de8bf1879e 0x2ac44a38901007e))) (q (q (w 0x135c4b7857f17de 0xa943d240b18162 0x2c60588bb4877b 0xb7c4398a9b0f51) (w 0x14142a8858289af 0x21b403d81648aff 0xbdc2c147a98852 0x154451f4a9b8ae2)) (q (w 0x15462ae8a9b17da 0x29c2a883ed005d 0x121c21380a1000a 0x2ac429b850311f6) (w 0x71c4dd83ab06ca 0x15465da80b10cda 0x21b45f782df1105 0x4c443988f50852)))))))))) (q (q (q (w 0x2fb247ac101123a 0x23d400d81c1037e 0x14dc2ae85510906 0xec41b28ab10a06) (w 0x26ec47d83ab0766 0x2ed40bd81c70cda 0x2b8437d45518162 0x220c2e1810510e2)) (q (w 0x21b403d887302ca 0x5ec037839f0852 0x160c17b82df1792 0x157414b80670382) (w 0x16142bf8bed0942 0x140c00d8ab10a6e 0x2c42a88897081a 0xbc1f68bb5038e))) (q (q (w 0x15fc2c18bed05ee 0x140c29b85850036 0x154444b8ab1081a 0xbe0588bb5038e) (w 0x19e0948159090d 0xba058c4a10aa9 0xfac04141598aaa 0x20fc3d4806f1442)) (q (w 0x2174268850f0cea 0xe6c29082591792 0x22f42c780b10356 0x5642408469071a) (w 0x2ed446483910aae 0xfbc205802f072a 0xd741af838d176a 0xb1805e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,479173073410974460016663246734049627275281),(11,71947061667895796566125446952206467103),(13,1044953874766045319),(16,1292583676697788442),(23,972891331851583617),(25,1523798),(28,960671695881713977011655163933),(32,1053945129088696492),(33,8154375214119725023388),(41,842269899086774417),(51,990912325082046604),(60,10035537709246315634696),(61,10604445719),(65,1425454),(69,933921),(76,503637179181652529255754080857739783372866),(85,14832787611),(88,932355636670365825),(93,534854176828936409132123234440),(95,11142099159290017587238),(97,86441406101644783734988825),(98,4722884429816101527578),(108,108816532138533191453835302),(111,1103514415159451855),(118,2351232),(119,586852495399830085237791187092),(120,36558171682014199202284711022618157201),(147,842259452384034902),(157,120410080764043),(159,981871590655615111),(163,1085489020795486384),(176,1288047087694594070),(177,157232310509594),(178,157232310509590),(179,70370824765462),(186,86441406128679025882931226),(188,14765465781),(189,12885958742),(211,1974465),(218,70729244578206039729963055),(219,94018043199622),(220,842257802512646278),(221,124804368777350),(222,14905419600110310195234),(223,92918531571846),(224,99515601338502),(227,15369502849),(230,15704924331),(231,194621209362531),(240,10847144907794660253719),(241,11275657350),(242,11678310534),(251,576504185160458266),(252,117570471193471488694116358),(265,3539072),(266,10994736881380184383498),(271,842269349062525062),(273,1058470171944280203),(275,837765199746654346),(276,1053944579064430763),(277,1053937981860438154),(278,1053944578930204810),(279,16616688732437931716369072554770653190),(282,901329760518984575619112189995),(286,18112759891526742782501742838389424141),(310,96718788228417418722279441),(312,117570471175457090184601610),(330,2353044272575195376354240345006122),(334,247607957310063223079140941863),(337,12953493664),(342,12483723443),(343,12081062034),(344,9003056068441828425881),(359,4722848401019082522671),(362,576496490458316832),(373,96718788228419618550841369),(376,247607352773352924822072737816),(390,11585037196439035699226),(393,842272647530365075),(406,247606446115881701997610811420),(413,589390329183402365470105525838591595659282),(417,279804675381591002585202180125),(423,11437373169657520111641),(425,2028466290842674116885172300431366),(428,132502695165982),(441,1058466323519676623),(442,14564253830),(443,4706053881015902406469498419937414),(451,129757674610888),(453,132506990485703),(462,14942159955973048975366),(463,120410080764051),(465,8634067138824709456076),(468,1085496717980852429),(471,1085496717980950733),(475,5792971277609987088524),(476,995415378242396298),(478,8855274888140710928435),(485,15200693639616548700192),(488,130306893635789),(489,1085496717645291693),(495,16376537323),(496,12322906976431257542726),(497,183623811194954),(498,183623811194950),(499,183623744045126),(500,121510666248348),(503,8892357580805170086086),(511,16617155297192223428673112734328700945),(515,13726043985930529177650),(517,1085487371528036553),(519,132506923507920),(529,1085488471039672525),(530,990912328840241299),(532,105563720646689),(539,8634062628074497917066),(540,14698586266),(544,55616823422433217888854151),(547,12953452713),(552,1540279456911474758),(553,1540279456911474710),(554,1540279456911376406),(555,1540278906820018198),(560,15052993573043099418649),(561,12987084338676909056032),(562,247614909629780805311978291224),(563,106115221364881),(570,1558296054712647754),(571,1558296054712647706),(572,1558296054712582170),(573,1558295504352788506),(575,810742502202261534),(596,1558295504352665629),(597,1504258906229694481),(598,4722848400468722704410),(599,1288061931101593622),(600,12323478933583933595723),(601,12765628834750780792858),(602,12765628834200420605963),(603,316947410622438421332469669935),(604,1288077325875019807),(605,132505379643537),(606,1026941675883823304),(610,123616834470152191827386402),(611,1585317652275527712),(612,1585337443753328672),(613,1585337443753263136),(614,1585337443484827680),(617,194620672491619),(618,61479127544630898690383651207710572578),(619,70729244834951358047068272),(620,134156526633137),(625,981870484633411611),(626,16175112400),(627,120960977592459),(629,12618090910408166268950),(634,238047421874214),(637,1657386792527913033),(639,31738066224965565326655522),(640,1621357445551554600),(643,1085481872895901865),(645,9003092090641509187752),(649,1630433370859986986),(659,32947139713123221101887532),(660,1639371844329504812),(663,1085496717980688557),(668,117112015798416),(670,1080994218401956012),(672,12550815787),(687,8892393620597372199057),(689,13651113095330339184727),(694,204517015191604),(701,576496490189815840),(703,1099010814726766761),(711,128655746408554),(712,120409073991839),(713,3473536),(717,14351864145614343323654),(718,1630433364417462346),(719,14315123789751604543522),(720,14499591230488700059682),(721,15089887040847405711394),(722,132506722107441),(723,1896046233139953702),(724,3481969),(725,3514655),(726,3547451),(727,1058466873409265803),(728,3350793),(730,576517380843626538),(731,3514641),(732,3186967),(733,3514649),(734,3186971),(735,3383583),(739,19109680895795185690677187267669344262),(740,1360143716006101039),(741,14647165183078376472610),(742,14794739135668052885538),(743,129206173704365),(744,1771099123350495289366),(745,1085495615381930070),(746,720663361889706131),(747,10884029392041627942946),(748,576510785451458589),(749,2150183021712667094620374800023562),(751,15839207605),(754,576517380843634735),(756,38689795660247136882516006),(759,28723126303),(760,56220880467786581261279264),(762,3547447),(763,98967590600790),(765,1085492868750647441),(766,3416379),(767,11585037196439035723823),(768,13208332681418425950255),(770,247606446115877198397983440924),(772,80273610948709),(774,4169256925423617753120),(775,1085466478122246230),(776,3547457),(777,1053944571010342955),(778,105563720744993),(779,3219829),(780,14647165200672710262850),(781,3285353),(782,14942313105852063088706),(783,15052993570294320398402),(784,5903674258397220945966),(785,1508776250087964704),(786,264950301641537240492568870991),(787,3039567),(788,3481935),(789,3514703),(790,111829881547431942942285874),(791,1058466323049865370),(792,86871082803233),(794,13577380161131182161968),(796,3514711),(797,8633913992795529773222),(798,33853944681719847509622818),(799,4169450597799847788561),(800,1639371844329496620),(802,3514715),(803,247616118703174372530829410332),(805,711649014735487006),(807,542278793643060783018334748694),(808,15200693639617622704176),(809,12953518129),(810,80273610948710),(812,80273610948722),(815,3449191),(816,3481959),(819,1080944184179867760),(822,1802453),(824,3481963),(828,11142297321521979711530),(830,6899798441129537486876),(832,96718788228417968880746513),(833,1053922586415644778),(834,576491542320398358),(835,684627416971264024),(836,13577871088677286715472),(837,35063092006408789468790858),(839,1080959577744744497),(841,10551929453568162258970),(845,100949254004974105169363023),(846,1026942225639637192),(847,125358621393053),(848,1026919683100868776),(849,134702725243050),(850,4722848418613416312911),(851,3416411),(852,576510785250131994),(853,3440768),(854,96718788228419618752167965),(855,38689869442725882091987023),(856,869296443512455201),(860,14161502355),(861,125359024079048),(864,105563586428961),(875,131957100290220),(876,12323339334091656585295),(891,4722659247634904252433),(892,12765561280206010277917),(899,8043483057952845250653),(901,58337127877493368577728540),(907,4722884455657577725994),(912,15839494325),(922,12618090910408166268998),(923,716158662817660982),(925,80273610948662),(927,837749804301860922),(929,864771402066083904),(931,927821796849270862),(933,1080969473349263407),(935,981883686357368922),(936,120410483581133),(938,34155069322960886986653713),(940,869282149592932502),(942,128657491853515),(944,8634058125577939419334),(945,5973131289),(946,123615100291544634567647238),(947,117269494144196338226946082),(948,122105197422654854925770786),(949,986403780672577695),(951,2066283061724913590297),(952,98967590600758),(953,120409073991837),(954,85772108693537),(955,131955220422710),(956,129205167055002),(972,102264782659642),(975,837768498281513018),(1009,106114483216529),(1015,98967590600806),(1017,1053941280395296874),(1019,1080962878159519856),(1028,1639370194860736556),(1029,864786795631353905),(1030,12322934004626561294410),(1031,1026940026280878284),(1032,2629919),(1033,16624574910307145563291670),(1034,576496490458251296),(1035,123323641973908741550309414),(1036,783720354011021446),(1037,12550594707),(1038,38688024556625685391859734),(1039,12550815771),(1040,3383599),(1041,1933493),(1042,1585315452715278367),(1043,59485224696296469153607600217912557602),(1044,1056882),(1045,203417369329699),(1046,70374918848544),(1047,70374650413088),(1048,131951059845201),(1049,1080950781651853342),(1050,153825742750172195953045889649568328777762),(1051,4722884455657577693222),(1052,1058466873409683663),(1053,128654538801323),(1054,1026937277300465809),(1055,3547423),(1056,11437814574651831443511),(1057,1080983767806247005),(1058,113262583144512),(1059,576478346570055702),(1060,15385107038258567241778),(1061,8855301932278463569979),(1062,8670739917045080899614),(1063,1585329197147168785),(1064,6288294749438710112992674367979542),(1065,102816082534539),(1066,1360145915297792047),(1067,129758144094347),(1068,1771099123350495289370),(1069,157233854013465),(1070,12885958758),(1071,132506923630800),(1072,132506923581642),(1073,869297544836251801),(1074,80273610948694),(1075,22951780374),(1076,716152614093766702),(1077,3514721),(1078,105563720523806),(1079,2951834876849242365994),(1080,3449143),(1081,105565599572026),(1082,119859653386330),(1083,120959232483488),(1084,120410416455834),(1085,1053947873639292992),(1086,3481903),(1087,916185044975410292786373419106),(1088,15839469781),(1090,1585329197147226129),(1091,3449175),(1092,1292580927314640918),(1093,108202661326189092844003375),(1094,3732409077475763985571115783299186),(1095,3547439),(1096,981870490338172944),(1097,34760417753075723381899343),(1098,106114617548960),(1099,125359158419656),(1100,2892119),(1101,14698373277),(1102,14315123807345938333762),(1103,842261101920067731),(1104,229),(1105,131955220938833),(1106,842260551895662682),(1107,129207314784410),(1108,711654509138894875),(1109,38688024574640084908032032),(1110,2842967),(1111,2951834874649145237526),(1112,869293696008462390),(1113,132504104575136),(1114,981847947531182163),(1115,119853613244499),(1116,837755299443515453),(1117,837755300248821821),(1118,1058466322915647686),(1119,8633787858466026315806),(1120,981897978128842833),(1121,5829558463251605618710),(1122,503678055356426800436371287143981313679387),(1123,70370891915286),(1124,132505715417264),(1125,70374918914080),(1126,576511335945879578),(1127,3449203),(1128,66195588431350926515830928),(1129,132502963200105),(1130,716158662750707862),(1131,8634062630277010899082),(1132,7084382987553988771984),(1133,119852807610407),(1134,7527086821577518686344),(1135,284758853980834210783664201807),(1136,102816753819802),(1137,2089335797133173826439968242941962),(1138,2029367053930761338902),(1139,2170465435547780508135207559380998),(1140,932347388117860368),(1141,3416435),(1142,1360145915297783846),(1143,10201784459),(1144,2066283061724913590294),(1145,132505044066449),(1147,120409074057375),(1148,990912328639144095),(1149,1085492868750647503),(1150,7505387856700126030729720984199195),(1151,14765433011),(1152,227),(1153,129207784259693),(1154,8892393606303452627088),(1155,15772434571),(1156,120960977551507),(1157,96768768688296),(1158,132506923581610),(1159,106115221397657),(1160,1802357),(1161,134156593750236),(1162,10551803340134145040406),(1163,1026941125658230984),(1164,8634062628074900676755),(1165,958557),(1166,990912328639144083),(1167,11585073225236054728730),(1168,711652309847171095),(1169,3416427),(1170,98967590600818),(1171,7181459542),(1172,16443400338),(1173,35737819283481),(1174,1802349),(1175,508942496047685664),(1176,1657386792527921231),(1177,1058466323519627465),(1178,4722776342873476685846),(1179,1998941),(1180,87421510402081),(1181,576493191252230170),(1182,13726043985930529439826),(1183,114363102478471),(1184,106114684551225),(1185,8412584594056276205740),(1186,72846340947973834312122568),(1187,114363102478536),(1188,576487143736950822),(1189,94904624852840169098043423),(1190,1026919682631098536),(1191,579424855274829802577182949576),(1192,891425031278863905493223014470),(1193,12953297049),(1194,1085492869086191823),(1195,106115422879914),(1196,11437373169657520209951),(1197,8707921672962785788108),(1198,1026942225639629000),(1199,102816283877533),(1200,120411087610010),(1201,87971601760395),(1202,12953452601),(1203,12953321521),(1204,12953321529),(1205,1085492868750573725),(1206,4722776358266639474713),(1207,1085487370924056752),(1208,1540278906819895321),(1209,3408000),(1210,869297543158374545),(1211,106114684543121),(1212,8892389113699881304268),(1213,35738087718941),(1214,1802421),(1215,12550873258),(1216,1062974871083516104),(1217,120960976576587),(1218,10552235715936553009183),(1219,12549775387),(1220,128457260727661745998151750),(1221,1062978719844114637),(1222,842260551895662646),(1223,125359158263965),(1224,1026923531458674856),(1225,16617236431784211581225751566692401181),(1226,132504104468625),(1227,8670987648019868237962),(1228,1085496718115152076),(1229,132506990485680),(1230,86441553801713007995387935),(1231,87971601793159),(1232,4169374036055352926233),(1233,8892398117600668303566),(1234,1504253408134668358),(1235,130305953980587),(1236,292766414593589277),(1237,16175161564),(1238,1630361895557636173),(1239,13318999609771288756258),(1240,16376537261),(1241,869297543963713689),(1242,132506990739537),(1243,508955141706694688),(1244,1085496716772851885),(1245,120960977633482),(1246,103367400792108542938767439),(1247,14228807867),(1248,8633918497494803005611),(1249,31133049948876931300982831),(1250,120960977158219),(1251,1053939631262097546),(1252,8634067138824843673804),(1253,11806749443478283321376),(1254,1504258906229702735),(1255,12550832298),(1256,132506789314765),(1257,12953321625),(1258,106114684543133),(1259,1085486820698218641),(1260,1666452816124461106),(1261,13355924648406880313355),(1262,576524531696156754),(1263,119852807479319),(1264,125358889861273),(1265,106114684551321),(1266,125359158403281),(1267,85769558138971),(1268,106115221422129),(1269,13577902586935636525104),(1270,106114214731921),(1271,893021),(1272,106115020095641),(1273,10551785325185745502233),(1274,990912328639144093),(1275,1085497268139303115),(1276,119310971953354),(1277,16175038669),(1278,106114483224721),(1279,8670987639222433071242),(1280,8117409653533988520083),(1281,120960977592525),(1282,8117346603139205382289),(1283,1585329197416046624),(1284,990879889489027212),(1285,16376488109),(1286,125359091187912),(1287,127557845844085),(1288,16175161552),(1289,14765400237),(1290,12550750355),(1291,869296444452053046),(1292,86871888756769),(1293,1026941125658214554),(1294,11437247068317056942099),(1295,16443138194),(1297,238047489024042),(1298,98416425255046),(1299,48362899556348220757033074),(1300,102816082509963),(1301,3984978645767281836079),(1302,13355929156955920621615),(1303,1058470171944542378),(1304,134155050057884),(1305,8855274904080005603375),(1306,111829918476942290041921591),(1307,1878064824006098994),(1308,8117409653533988561043),(1309,11437499272096421175334),(1310,13060772240176380764199),(1312,837719562094108699),(1313,120410080534685),(1314,166037731803183),(1315,14832787602),(1316,70729244830439509397995567),(1317,13651113095330943262770),(1318,132506990543049),(1319,129207784546474),(1320,12617969311018801094687),(1321,106115020071065),(1322,62871226962395530910769183),(1323,1819518574713471015),(1324,183626025787466),(1325,3506304),(1326,106114617442449),(1327,986376289995923603),(1328,8412526042313250930856),(1329,102816149790893),(1330,102816149790890),(1331,864790096045736000),(1332,864787346394071104),(1333,99517547667602),(1334,7084391984856363483200),(1335,105558418448448),(1336,109416420616143828075511855),(1337,12885958710),(1338,1360149213027319825),(1339,837755298839748666),(1340,132506923598000),(1341,96217938935824),(1342,1026926830329102471),(1343,12550619275),(1344,134156526633132),(1345,842272097774551186),(1346,12416557227),(1347,63229100056630),(1348,8855306452925152616608),(1349,71032730812578761746538634),(1350,1058470170803527855),(1351,106114684625056),(1352,85771571175457),(1353,927828390495969310),(1354,7302553856236453113800483941245000),(1355,113809252556830),(1356,12322888959833724805151),(1357,127557845819545),(1358,113259898937422),(1359,65289410570967669760229521),(1360,328071085525344598664913539248860026069040),(1361,83570534850647),(1362,106115221545133),(1363,108202698242195238399959087),(1364,869296444452093982),(1365,1053948428093325418),(1366,716156463526002742),(1367,986376289861714068),(1368,132506990534857),(1369,1288072926284996634),(1370,1288079525166710815),(1371,1080994218401956011),(1372,120406858768467),(1373,13208386729564038815782),(1374,927827294809628700),(1375,72846414752945283790135462),(1376,13208332681419566997542),(1377,132506923434160),(1378,16175112368),(1379,864776894657339417),(1380,8707921672960638042284),(1381,106115221414045),(1382,12953518113),(1383,70730241049201132289917087),(1384,13355924648408021327914),(1385,129205167063215),(1386,16175038637),(1387,12953444521),(1388,109416420616143826665865263),(1389,8855148803289835233310),(1390,8080516174183870578843),(1391,594281947880267333963476230187),(1392,11437499272096421175318),(1393,120409073901611),(1394,810742502202212376),(1395,102816082665619),(1396,131951596798041),(1397,927840490828922958),(1398,113254932537383),(1399,1099010814726447257),(1400,576504185160458262),(1401,1360215734286155823),(1402,3383424),(1403,102815075917981),(1404,783688463341330481),(1405,720663362091032723),(1406,1914089222441812010),(1407,1058466873409659027),(1408,1058466322915647623),(1409,788217355763269718),(1410,15839486109),(1411,1085466478122491990),(1412,1085496716705767594),(1413,6641584557594231545942),(1414,869290945887281238),(1415,1080925489059192903),(1416,927847086824210465),(1417,869293146118553686),(1418,13577380161132188532753),(1419,5829878276556489662598),(1420,981834202629136455),(1421,35738154827808),(1422,111829881506892948957519927),(1423,122407096840672632358789126),(1424,576493741612089370),(1425,981890282352779328),(1426,103371200875429273300230166),(1427,12953313433),(1428,1026919682966642856),(1429,1049464069583937707),(1430,837755296490463263),(1431,108203104088588605979025455),(1432,128655813378154),(1433,869297544232272025),(1434,12322934004626561294353),(1435,8855491099955487432747),(1436,1080963428250927248),(1437,83572547919905),(1438,105563317084191),(1439,86871619674145),(1440,842274847291859101),(1441,85772107784223),(1442,86871888822305),(1443,576522880616620064),(1444,981870487519322139),(1445,83572548091937),(1446,869282149794193510),(1447,86871620321313),(1448,83569729544279),(1449,927827295346475041),(1450,1080949682677350433),(1451,869295894763405457),(1452,869295894763380881),(1453,71032730817082911062605962),(1454,8892389113697733558444),(1455,8892159402627806052488),(1456,106114483200145),(1457,113259362271313),(1458,981886983817895994),(1459,8855504605810728960144),(1460,8043618117555973234715),(1461,869295894494912657),(1462,128653061865561),(1463,8117553791810533376114),(1464,1062978718233141423),(1465,869290946692645017),(1466,981871590654828571),(1467,106115422879919),(1468,1504264404861640783),(1469,105563720712225),(1470,105563317993505),(1471,864787346394071073),(1472,864793393237540897),(1473,842260551761551505),(1474,58034896418086111723847830),(1475,927847086958428193),(1476,120410617389210),(1477,105563720302625),(1478,7084261373319203307553),(1479,109412029908202684592807978),(1480,125906967576609),(1481,8892357570357997478059),(1482,1053962173263995015),(1483,8855279415932480438384),(1484,579421832443497163427190292510),(1485,12765561280206010277919),(1486,1053947876525031457),(1487,981890282486972449),(1488,1053921484755968033),(1489,856720400726683807567648915482),(1490,1053947876122378273),(1491,106115020087453),(1492,8633792379110902775914),(1493,106114617516192),(1494,1080983771161509969),(1495,132506923376816),(1496,1080977170870444062),(1497,96718788444595699669467183),(1498,16107700353),(1499,869290945954381857),(1500,106114617417873),(1501,72543150100213017770426456),(1502,106114214789265),(1503,79167991635984),(1504,864761501494665258),(1505,131948911910951),(1506,86865781112865),(1507,132506990543017),(1508,12885958770),(1509,1932092624492609558),(1510,8707705472689995358348),(1511,66496823744058005491163275),(1512,1288061931168718877),(1513,864738961506115607),(1514,4722884447410435317786),(1515,87420973490290),(1516,106113543676057),(1517,8892393618399087435921),(1518,716156463526002802),(1519,869282699281571954),(1520,7121276472952225996914),(1521,869296444452053106),(1522,284752505349182113926925770781),(1523,12765664862997775466522),(1524,132503030800430),(1525,166037933129766),(1526,864790096045736065),(1528,15839371467)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2524997,get4 s2524997 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2524997 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc0e388970979 0x109a0acc3ab0162 0x225c48b8909086a 0x71c0ac80b1005e) (w 0x2554058894682b3 0xd7e5da802f038e 0x1d7401784090845 0x1ecc4ae8159176a)) (q (w 0x2c6058802f06be 0xbc1d689991769 0x16643d980b106be 0x2c64be8bec805f) (w 0x23cc0acc58d0a6e 0x2ed21afc02f176a 0x29221cac02f0822 0xa1c2c180831076))) (q (q (w 0x12ec2ae885f0b0a 0x225c24e85031562 0x14fc0e38395005e 0x29242c143ab976a) (w 0x14fc2958553039a 0x2fb42b882870106 0xe541d5896f051a 0x208c5da802f11e6)) (q (w 0xeac4b7828d17da 0x2ed4479839506be 0xc4c43943ab805e 0x16c41d81c11456) (w 0xfbc02a839b0902 0xd942c7838d0816 0x71c29085350a56 0x10f425d8bed04b2)))) (q (q (q (w 0x51c143808311e6 0xbc1ca835f0756 0x15e42ab402f976a 0x2ed41d5802f0627) (w 0x2e544fc402f872a 0x1eaa1afc76106ea 0x18da1bac02f0b32 0x237c4de85211312)) (q (w 0x14a21c6c4d106d6 0x10cc34543958cee 0x19bc467846f127a 0x16643d843ab8a1e) (w 0x11641c6817a87d7 0x21d45e48375176a 0x225c211894e871b 0x19d4447885487db))) (q (q (w 0x2a845da43ef94e2 0x11be12c858f0602 0xfbe2c7830107dd 0x168225dcacf00f5) (w 0x6b40f686650412 0x13c427b89510a22 0x115431b86610ce2 0xacc4eb81ab0976)) (q (w 0x2ed429f846f17da 0x163c5e484d107d6 0xdd442e836b08d2 0xd6c01789c90942) (w 0x5ec1f7808306ba 0x14dc22c837904b2 0xfb44648a4d0a42 0x2ed4017858f071a))))) (q (q (q (q (w 0x2ed4207885d038e 0xfbe2078bb4871b 0x2f22189c3131769 0xdd422c887511be) (w 0x81c2d0440f82f6 0x14440d681ed0cca 0x19c427884f712a2 0x20ec2c841ed8cc2)) (q (w 0x7b431b845500f6 0xa6c20341ed8106 0x19941018617062a 0x19c447589510a22) (w 0x115431b86330cc2 0x7b44eb81ab0976 0x14fc22c802f0566 0x5ec1b583eb176a))) (q (q (w 0x134444d837906ea 0x4ea0f6c58f1792 0xa0409dc22b008a 0x14840f68bed139e) (w 0x2ed429a89e10a6e 0x16144e441ed838e 0xfb40f688c888df 0x163c1898521081e)) (q (w 0x21741c6887307de 0x7b60e38bb5005e 0x21d2189c28d17d9 0x2f6c42e8bc91126) (w 0xfc41ba81c7176a 0x163c207885c871b 0xe3429084131332 0x2ed422c81c702f6)))) (q (q (q (w 0x10d44cc83a303da 0x2ed401785fb0826 0xe360e381ed13ca 0xe3420b83d50b19) (w 0xe440e389e5005e 0x1c845f641ed83da 0xe365da827b0502 0xb721c8cbd30dbd)) (q (w 0x34c45743d5854a 0x2f2420f817a87db 0xbc4d1858c87df 0x15c42ef8582881f) (w 0x270c42e441383da 0xa0420bc08302f6 0x217225dc259176a 0x2f242c7820d052a))) (q (q (w 0x189c1f142958106 0x133c1cd84bd8aca 0x15ac14a890d0a3a 0x2fb413d823f0b12) (w 0xfc412c82a50976 0x21cc526899b14e6 0x225c28184131792 0xfbc43a81c7081e)) (q (w 0x235a2a8cbb50832 0x12342c88045043a 0x1145414555826e 0xfc425d45a18012) (w 0x168446b885f175e 0x12342aa8bed14e6 0xbc2098551026e 0x71c20788970a06)))))) (q (q (q (q (q (w 0x2ed420c83ef10ea 0xfe01f83ba8aa3 0x20a2d0c49f005e 0x6d42efcbed14d6) (w 0x4c409b887309ae 0x160c16f85a1091a 0x154429b852b0b0a 0x21d420788970a06)) (q (w 0x7b420c83ef038e 0x177a0dacbb50a7e 0x8b42c18a4909ae 0x140c29f85370b0a) (w 0x15ac14a43ef83da 0x12ec5f6827b0b12 0x266c53983f104b2 0x140c1f78413149a))) (q (q (w 0x2ed40e3840f112e 0x4dc43981350262 0x1546480851887df 0x2ed424683ef0a56) (w 0xa9426784bc87df 0x1624439890d0ad6 0x12ec5f68555047e 0x2ebc20983f114e6)) (q (w 0x2f24017852b10be 0x71c20788970a06 0xfc1f7839b176a 0xbc5da840f093e) (w 0xd74213403f87de 0x14ac29a83bb0012 0x10e41b243ef805e 0x14d40e3848307de)))) (q (q (q (w 0x103e44b866c87df 0x2e12241c1c70d75 0x29245f680831536 0x29c1cf822d09ae) (w 0x272421380ab0012 0x14ac29f802f0b06 0x120c1ae8a4303da 0xd7423785370a6a)) (q (w 0x14d401783ef0906 0x225c05840ab8a56 0x14dc05585030a0a 0x2ae01f81c7176a) (w 0x140c4c0889713a1 0x127c2c6439f838e 0x9ec2e7829487df 0x15ac4cd8a7304b2))) (q (q (w 0x26042c6847d0b12 0xfbe43981c707de 0x96414085510529 0x11f42c4899b0ad6) (w 0x29cc43981c7112e 0x163420983ef17da 0x2ed401f80ab073e 0x9641c68416852b)) (q (w 0x2ed42ab855907e2 0x2ac5da839f14e6 0x2ac24e89be8157 0x254201fc03f052a) (w 0xdac34d861b0702 0xeac0bd869511be 0x18ac322847b08ea 0x143c33786730cbe))))) (q (q (q (q (w 0xfac5da853f09a2 0x25e2055cbc90742 0xa56017851917e2 0x189444384c10e69) (w 0x11d40bd864306d6 0x163c1d0858d091e 0x217443a81b5052a 0x2ed401f8bc91202)) (q (w 0x14ac055858e852b 0x21d442e82950a42 0xfe0da8bb5007e 0x8a2055c5030ab9) (w 0x160c524813b8276 0xa4c0418bed0ae2 0x217c29f8287051a 0x12741b285030aba))) (q (q (w 0x7b45da81c7093e 0xe64237838a836b 0xa5c46c81fd0b06 0x140c2ae885f005e) (w 0x71c24f849d06ca 0x8a60da81ed176a 0xd9411485371499 0x2ed40e3849f093a)) (q (w 0x2a6c00d83768453 0x8a4140827b17da 0x140c017855d036a 0x71c24f849d06ca) (w 0xfb2017c1ed176a 0x29cc42e817b06d6 0xbc1f8803f10da 0xbe01f84a10c2a)))) (q (q (q (w 0x18a422b898307cd 0x34c2e185c5110e 0x21741b58a730972 0x5ec01f886d005e) (w 0x3f40118b16836b 0xbfc015820101fe 0x2c4011c5050526 0x10a430a8ad516f6)) (q (w 0x2ed40f681b502de 0x29ca017c02f007e 0xfc0e183590972 0xe842c740b1976a) (w 0xf9c1f8885f10ea 0x2c42e28629139a 0x2ed4282802f06d6 0x2dea058c17b10ba))) (q (q (w 0x7b421486150046 0x2c40b7803f176a 0x2a6c189855c8047 0x7b44c78503082a) (w 0x10a40e38023176a 0x56401f8b7b0c2a 0x2222011c023176a 0x12e4069841f06d6)) (q (w 0x8c5e48a7302f6 0xbc43a803f10da 0x1df2011c37510ba 0xbe57987a10bca) (w 0x162201fc41f08ed 0x2c64b785730aa6 0x1ec5bd8023118d 0xbdc29b835902b3))))))) (q (q (q (q (q (q (w 0x15c405885830aae 0x1bc02f829682f7 0x14dc4b781c502f6 0xba0bdc0b10aae) (w 0x6fc2c98a1510fa 0x1ac02f8083052e 0x964011806f00ca 0x71e20f8456836b)) (q (w 0x1dc42fb874f01a6 0x273c01741ed924a 0x21f40f682810106 0x9643558593110e) (w 0xd9c4b781cd0a6e 0x8c1ac85350ec2 0x7340bd81b50a6e 0x2c442f85570a6e))) (q (q (w 0x98c2f240b192de 0x19543a1873b001e 0x6d42ae417b8046 0x20ec0bd800d0a0a) (w 0x194035805f0106 0x73629584e500de 0x7b61b288970849 0x160c470822d0369)) (q (w 0x4c40f685030aba 0x2c43a884e50382 0x1ac0e685710a56 0x2ac44c041b580ca) (w 0x13943a886ba8383 0x121c0808846839b 0x1cec21380d3171a 0x211a114c02310ca)))) (q (q (q (w 0x17c44678923118a 0x2ec355897300f6 0x20c03389cf0352 0x7f402784291076) (w 0x8a400688f30502 0x8c273858b0aee 0xd64295875109ca 0x13e2ae82590a6e)) (q (w 0x160c53382df0af5 0x12842c286150afe 0x96429b8023009e 0xbdc0ac404f8aba) (w 0x6c02785710b06 0xd640e6835d0a06 0x1d440e08537036a 0x20b200dc4e50162))) (q (q (w 0x1044214804f87e2 0x23ea033c01b0046 0x37a058c40d0d3e 0x37e2c580bb89d2) (w 0x6c0338159891e 0x2b64548882c80cf 0x194035817b142a 0x8c4b9892307e2)) (q (w 0x20c4c783870a42 0x243420888a1081a 0xe1a0bdc06f1202 0x26c441d41a98a56) (w 0x5ec0d4806f0176 0x56406f88a1081a 0x256a05dc01b00ce 0xc3206fc519079a))))) (q (q (q (q (w 0x9ec5314159821a 0x14dc1e9858c82f7 0x159446786aa8353 0x7064d18586836b) (w 0x2c442c183231395 0x225c25085030e06 0x1f0c20f87c50382 0x15942b4856b0832)) (q (w 0x1aac46787c9054a 0x1eac3c18af50c16 0x1a120e6c0230176 0x160c46582df0896) (w 0x123c44b85031622 0x107c3e2889b0382 0x1e0c3e484190ac2 0x2ec3e187d10046))) (q (q (w 0x16942bd41c18ad6 0x160c41682df07e2 0x123c44b85031622 0x2ec3d587c90046) (w 0x4dc0ba872283fb 0x1c0c0fe887f0202 0x248c35588cf1136 0x8c52d85ab12e6)) (q (w 0x7343cb87ab0f06 0x5d605d87c30fa2 0x162c247881f17a9 0x15a414d81750f8a) (w 0x1aac467856b0382 0x1f440e687970046 0x20b20e0c0bb0f86 0x8a62478585136a)))) (q (q (q (w 0x268c24289f70745 0x5d42b98b110452 0x106420f87c51136 0x8c3e181c113ba) (w 0x1f440e687970a1a 0x2c4402741758176 0x5d2027c4a1149a 0x2ec3e587d109a2)) (q (w 0xee425081fc82eb 0x14ac28c80451226 0x2ec0ba87cd121a 0xee402783648383) (w 0x1f24011848f079e 0x1140e0856f0b1a 0x1f34295890d0a32 0x13e48080bb02ea))) (q (q (w 0x13c205dc5a90b25 0x18e422b417586d2 0x736132857a8383 0x25ca0fec4b107c5) (w 0x41c4f94229946e 0x7de0b981f6845b 0x11e214ac0231029 0x58c39242f78736)) (q (w 0x1445c18864861b 0x2d04392431380ae 0x1b8c0c1817d0e0a 0xcc0b7834905e6) (w 0xda45de85f686d3 0x1c921b4c16f13fa 0x6340c086e30626 0xda61b480330f5a)))))) (q (q (q (q (q (w 0xec01e83190065 0x5fc3928afb10ca 0x2d2c36281870e0a 0xca1bac16f06d2) (w 0x3743ac83778246 0x1eb4382872506ea 0x63c0c38b4b02fe 0x21921b4c3690d8a)) (q (w 0x5b406e837594fe 0xddc0c88033113e 0x12e02589e086ef 0xe2e019801d024d) (w 0x296a1c6c2370c09 0xbe448743998046 0x1f74307808c873f 0x162c2ba80fc8747))) (q (q (w 0xe2c17f80f5029a 0xa601981270052 0x90c29d880f0119 0x1f5c059814b0bee) (w 0x3d423480ee8487 0x1f5c21f85810486 0x162c25289e081df 0x49c01387d701de)) (q (w 0x58a077c0330052 0x3da121c10106d2 0x2340a583ab803a 0x2be43ee43b9804e) (w 0x2d42fd8059079b 0xb1c58543d38fae 0x162c1e980ff02b6 0xee41f884cb091e)))) (q (q (q (w 0x8c013836904b2 0x7407e415b8f5a 0x19340ad834105be 0x3bc12185bf0c16) (w 0xa41bb872506d2 0x8c0198127004e 0x5342c640ef8f5a 0xd044088160829b)) (q (w 0x3fc07b82df017a 0x9c0808369029a 0x16042c4415b824e 0xe2c0a680f48487) (w 0xddc392815b0486 0x8c0198127004e 0xf320a6c0ef0f5a 0x17dc0468bcd0bf6))) (q (q (w 0x1f5c05a80b30296 0x52e12c8127004e 0x9c1c5824301e9 0x3bc0a6814b024e) (w 0xeac01980290f5a 0x1eb4077814d0296 0xcc09380270052 0x2d8452985f681df)) (q (w 0xa60ce802901de 0x16fc305838d0679 0x2f40b288f1103a 0x1f5407f80f705be) (w 0xc043c283690e92 0x1eb401181e70282 0x3be3928033073e 0x38407bc2ff01f9))))) (q (q (q (q (w 0x67401580ef015e 0x3bc00e80f681df 0x2782077c02b033a 0x123c3ee860f01e2) (w 0x133426483f107ee 0x1d243ea80170cae 0x6741b487d70f7a 0xe7c3d68023038a)) (q (w 0x2d7a078c4590052 0x96413287dd05fe 0x7c3b687c301e2 0x1eb4015805900b6) (w 0x1f5c02540f7873e 0x27940ab404b81de 0x6743eb804b011a 0xae07780290056))) (q (q (w 0x123c0df80af02a5 0x195c3e184c900aa 0x2043b6801701e2 0x3dc015825904fe) (w 0x1d243ea80ef08b2 0x8c0ce83690f7a 0x1c94014839f0f5a 0x23742fb402b86ee)) (q (w 0x5441ec804900fa 0x12e015819d02aa 0x1561f883f70745 0x99404685fb0fb9) (w 0x132c32b801704b2 0x16c3b687c300aa 0x1d243ea802700b2 0xdd41b487d70f7a)))) (q (q (q (w 0x123c5b080230f5a 0x2cc2fb804902ae 0xa402580b5015e 0x67401583130e4a) (w 0x9dc53240278066 0x19c42c94029842e 0x223c2fa88508057 0x16541b4857a8097)) (q (w 0x40c138405584ca 0x1d2439288c302c6 0xc4c3c283690f7a 0x9c382832b0b3e) (w 0xb842f386e30b56 0x94445582e705ca 0x8c3d682650c1a 0xda43a487d50066))) (q (q (w 0x1f63b6878503b6 0x68c03d86531185 0xda403e83490336 0xe24012407d8eda) (w 0x101403c85e903ea 0x99c12885e70b6e 0x16c430f40258b2a 0xe240738431004a)) (q (w 0x22142f484cb0026 0x165420283cb00f2 0x16dc1b487bd0faa 0x94441085e710d6) (w 0x1db40ed86c504ce 0xe24218823c8027 0x1534265807703ea 0xf2c03c88850bd2)))))))) (q (q (q (q (q (q (q (w 0x21ac2db8595080a 0x944410867f0bce 0xb6c16e82b504ce 0x9442f188710026) (w 0x76c03e86c504ce 0xda43de87490faa 0x4e3ec876d0f0a 0x132a012c0ad055d)) (q (w 0x165c0e64079880a 0xb7c02a876c80fb 0x165446340558026 0xbf40ae836900f6) (w 0x20602a87ad0026 0x2d62c6848f1059 0x9044e740e786d2 0x165420280e701df))) (q (q (w 0xbd42fb87e30d8a 0x1eb4040872505f6 0x4e009803300aa 0x2bd202ac3f70999) (w 0xd7450640818046 0x39e50187d71376 0xde42b588cf0131 0x28342c589270d56)) (q (w 0x280c07383b10fb6 0x8c3eb87bd0faa 0x20dc3ec40998fa6 0x8e4262867b1012) (w 0xe141be89310a9e 0x1f0c1fb84cd08ca 0x125c24a84990132 0x1ef43a487d5091e)))) (q (q (q (w 0x193433f82e106d2 0x1e1417387df0102 0x1b1204cc0230f5a 0x281c03c87c300c2) (w 0x4c1b4809901cf 0x1c14040864d0046 0xcb411d8b148133 0x9c3628273067e)) (q (w 0x182c33f80990282 0xb9417086e30102 0xda43a487d505ce 0x8c01983010f0a) (w 0xadc2d340278f5a 0x8dc137832d0d56 0x2bd4305833d0682 0xda43a487d50282))) (q (q (w 0x125423c40818602 0x100420e861c8133 0x125435484cb08ee 0xc32078c9730d4e) (w 0x3de0808369026e 0x40407b80f10fa5 0x16ac16b829b062e 0x6f43558a5b10e2)) (q (w 0xd0411b832904de 0x1f54305864d067a 0x1c141b487bd0e92 0x1eb43ef80270102) (w 0x2bd401987850046 0x257c03d40278046 0x1f4a040c033161a 0xda4073849511ee))))) (q (q (q (q (w 0x101431a807881cf 0x96414186c501e3 0xc5410b8863068e 0x20438280e700f6) (w 0xcc16b82db0536 0x9c009878506d2 0x164c2d486ab10e2 0x17da040ca5b10d6)) (q (w 0x2a0413e80e78ae2 0xb7c552853f068e 0x165401380130102 0x147c0b480428103) (w 0x2c4c47f81491202 0x8843bc8315139e 0xcc00980270102 0x16a41fd89ea804f))) (q (q (w 0x58c03685c50f86 0xec39288650b2a 0x1b143518a6b0202 0xa0c2fb8779142a) (w 0xa412b825904fa 0xcc00983690442 0x7da014c02703a2 0x1f4c09687050b2a)) (q (w 0x1b143e187550742 0x2a4432805900da 0xa43ed80330026 0xda439281010076) (w 0x9544a183468103 0x1f5c0408315042e 0x2c0a040c0330026 0x204019812f0266)))) (q (q (q (w 0x2b5c4a640818026 0xc6410b8a81058a 0x14fc3eb8081062e 0xa601480330026) (w 0x1f64040c56b1495 0x3f628681c31502 0x123c2bd85450995 0x148407e858d059a)) (q (w 0x80c10b85110bee 0x14fc3c28369139e 0x19c43d680270026 0xcc35588cf0b26) (w 0x9e3ef80290046 0x9a07ec1c90dad 0x14fc28680fd124e 0xa40118af50c9a))) (q (q (w 0x8844be89ce804f 0x4c01387db0066 0x21940368a8a8053 0x241c3bc8a150902) (w 0xa448082210a3e 0x9c3ed80330026 0x9e110890c8027 0x148441185d30ab1)) (q (w 0xa610182170a22 0x299207fc2b10dc5 0x164c33880330052 0x4c3ee81a70046) (w 0x14d42a980fe8053 0x15c441182df05ce 0xa412c8b070682 0x1f642688af50c16)))))) (q (q (q (q (q (w 0x1f6c3eb878506d2 0x1f740d387ad0046 0xcc3ef80270026 0x362014c0130fba) (w 0x18ac52d40ff859a 0xa64808028824f 0x1f7429580e70b11 0x19b42fd40e78026)) (q (w 0x1f74416848f0fae 0x52e1f883690026 0x520a6c1a70fb9 0x16c4131826d1256) (w 0xdf40a6861f0f5a 0x20b441784310786 0x52c36283e307ca 0x182c2d9864d0c56))) (q (q (w 0x1f543e18af514b6 0x4c3c283690f7a 0x561f880290eda 0x1f5c24a80b10e09) (w 0x1f4c07b84388163 0x84c416883f0162 0x23ec1f883690066 0x4c3ee80150fae)) (q (w 0x8740ff80e6802b 0xcc4868ac310be 0x5448080130fba 0x39e009814c8163) (w 0x3de12c85e50fb1 0x157427c8b2f0fb1 0x4c3ee878501ee 0x19843ed80150fbe)))) (q (q (q (w 0xa43b680b10b26 0x4c07380228027 0xb5c2fa82128027 0x107c1d0847a802b) (w 0xa63c387830f1e 0x164a058caad02d9 0x2b7c51940e790fa 0x58a07bc25104a6)) (q (w 0x4140a5ca5b0b56 0x116c22e861e829b 0xd240fd8b2882a7 0x69c3c8415b8696) (w 0x6fe3b1884f02cb 0x13aa0e6c36b0f19 0x7d622f84cd1132 0x596011859502c9))) (q (q (w 0xa5204cc10d0131 0x61619881850646 0x296a0fbc34b0045 0x9061b5823d9796) (w 0x73620f81cd08ad 0x16540fb82850f21 0x73431c8a5b0046 0xf920e6c06f0f06)) (q (w 0x1af41fc8a5b0c56 0x1e3436d836b032e 0x59403787830ec6 0x5941fc816f105e) (w 0x1af20fbc06f0f06 0x20ba0fbc1f700ba 0x17435e83f902ca 0x21a2121c06f0f06))))) (q (q (q (q (w 0x95e36d8a5f00d2 0x95a158c2490316 0x1af415882430ec6 0x90e0fb824900ba) (w 0x1cdc37d849517a9 0x2f40b680690202 0x5941218787039a 0x5963c9801303ee)) (q (w 0x25ca0e6c4d10ffd 0xac28a41f78046 0x11544ef87268057 0x22c25c42438e6a) (w 0x1e9212bc7930e66 0xc62158c7e9022e 0x74455f42b5844a 0x7244e742b789f2))) (q (q (w 0xb36152893a858f 0x13a126c2650499 0x8344a442ff9332 0x58a186c7a7100a) (w 0xb841728321045e 0x15ec40a883f019e 0xcc40118213118e 0x4e435c88d6845f)) (q (w 0xa4449243138012 0x67454f428b8516 0x2b2c470815a867b 0xdd60918319032a) (w 0x56a1bbc281100d 0x28c21c4c3490582 0xe5c34e438b887a 0x2321c6c0f501f2)))) (q (q (q (w 0x27940a343978346 0x6d626881b4828f 0x1f0a1cfc5950e61 0x1f443e687cb0c5a) (w 0x2ae422943a38f8a 0xeae35588871196 0x1f9a0e3c36b038d 0xf363f583b99496)) (q (w 0xf321e9c3611419 0x2f3a1e6c567083e 0x5bc30a84290256 0xf660768ab48257) (w 0x11521f5c38309fd 0xea21f7c45f018e 0x52402143fb9202 0x10e18a831911fe))) (q (q (w 0x1eb43dd862d0f5d 0x1eea206c7b70f6a 0x8c3db87b5036a 0x104624f8a02836b) (w 0x14f2209c49f13f5 0x103a20bcab7058e 0x14142ae440f86ba 0x10e61328b36884b)) (q (w 0x10fe52f80571751 0x13a22ac1330cf9 0x38c59e404f834e 0x11be0d3802288af) (w 0x2bea061c1710185 0x165403c41718322 0xd8e1b1840e80f3 0xf4202ac59500a9))))))) (q (q (q (q (q (q (w 0x16541e543d187ae 0x51e56281468797 0x176a1c3c8a1070d 0x69c17f43d7835e) (w 0x103e0be896c85ff 0x2eea23bc3550b8d 0x8c19f44838046 0x69c00d433f8662)) (q (w 0x127e2ca8b468037 0x2f02258c17d1341 0x49446a44bb8046 0x172c2f58274897b) (w 0xf9458c87d284eb 0x22844c841fd83fa 0x135e2718b688983 0x22da272c1271669))) (q (q (w 0xf3611488eb079a 0x155a273c8ff0d41 0x14b406f855b1656 0x3043c340df949e) (w 0x68c01844e98dca 0xd1a018c0fb01f2 0x5207dc58d0d12 0x9cc35b401583b6)) (q (w 0x1142282c71f0e62 0x291c246445186d6 0x294c50c453b8912 0x4c43a14551969e) (w 0x62c4174135826a 0x155658787ce8aa7 0x155e3c680d30e59 0x156621e89e51289)))) (q (q (q (w 0x114c3c680c70dd5 0xfdc3d5456188a2 0xa0421245738f72 0x109606989148503) (w 0x15fe3e789c30ffd 0xc2401a823107ad 0x9fc23f43d78616 0x29745bd427984f2)) (q (w 0x1845cc427f82de 0x12843938725083e 0x2bc5008733091e 0x1854029858195a6) (w 0x5bc13f82790046 0x70c13c827f1666 0x297430a4053838a 0x164325427982de))) (q (q (w 0x9244268a150b0f 0x214c14380fd0602 0x168656980fc8b1f 0xcf402c858101c1) (w 0x8c395898f028e 0x161a02cc0b314ba 0x163c2d080591402 0x161a02cc8530166)) (q (w 0x214c02c847f15ce 0x5bc13f805304f2 0x16613389c280a7 0x51e2c9862907cd) (w 0x1bf213cc3a107c5 0x138c3cd81071152 0x860108160820f 0x58638183230f55))))) (q (q (q (q (w 0x34c2d58ab30f05 0x28d213fc84714b6 0x1eba271c8eb1222 0x1e1a2c0c6e505ce) (w 0x18b43ff45879482 0x1f7440387e91006 0x1686132854c8b1f 0x107c5ea89870451)) (q (w 0x13ac45686f88b4b 0x125446045a7883e 0x16c6465882f157a 0xb943b380bf0b3d) (w 0x82c2da40bf85c2 0x16fe0668a1c8b67 0xf061e083c90a1d 0xf260f981eb09e5))) (q (q (w 0x2ae1b288fb0155 0x21ac03c814500ed 0x37a03bc4050b6e 0x62436f40df875e) (w 0x13443d041458da2 0x2a1c3c745b78f46 0x171e10686788b8b 0xdce1b9893306c9)) (q (w 0x51a2e5c62b07cd 0x8520a3c02314de 0xe840a342158bba 0x25e20a3c7af0f6e) (w 0x1d0a2e7c52b1316 0x154a2e9c16d023e 0x4944cf455387f2 0x2ee05d854e8bb7)))) (q (q (q (w 0x1f522eec263002d 0x136c3f087f90ac6 0xf344b9456389c2 0x1c9c316872e879b) (w 0x60439845df8e5a 0xed401e851c8bd3 0x29c051862e807b 0x17ae5988022876b)) (q (w 0x26e42ad8b71044d 0x102458483ad0a5a 0x39e073824e844f 0x1c4a1d6c12f0631) (w 0xeb415744098306 0x17c655187de875b 0x181641485f79196 0x1fac0b78199092a))) (q (q (w 0x2b2c2c883490e26 0x1f621d6c3ad0582 0xb7c2da8685018e 0x80c14d87930ef6) (w 0xe240cc86f11052 0x20021c4c7fb075a 0x1e4c4a4859183b6 0x20a41c4834704b2)) (q (w 0xe263bd83ad0406 0x1e4c2ca85e51001 0xeb6367877b04ce 0x1836155828b12c9) (w 0x20a430680151001 0xa6c3c983ad100e 0x27f45f140158ef6 0x2d5c44643ad8346)))))) (q (q (q (q (q (w 0xd1a1d6c1a3075a 0x18365ab8925051e 0x18344fe82fb1249 0x121c24786048c1b) (w 0x1e4c378822d0fd6 0x684389882901da 0x541d6860d02de 0x29415580ad013e)) (q (w 0x561c487330152 0x30410985910095 0xe24399834704b2 0xabc16087930ef6) (w 0x231a025c829002a 0x167a04fc08b1052 0x94c12781d304ba 0x40c18c82710406))) (q (q (w 0x84c447883f02c6 0x1fe43e0875f013e 0x1c4c04588290f26 0x179a04fc7330d9e) (w 0x99c53a885900ee 0x68c0cf809e80ef 0x1dec02586f10692 0xabc16082b30712)) (q (w 0x20a40a54015802a 0x5408083890e66 0x2f8c1a440158116 0x27e0d18bde8097) (w 0x1da052c89f17ad 0x5cc0d388070a82 0x1c4c3678b270e66 0x543bd8953013e)))) (q (q (q (w 0x1e4c06088c680ef 0x257c4f3409f8de2 0x25c420c88f90fd6 0x221c37887930fbe) (w 0x1ccc2fb848f0d56 0x27e03b8015013e 0x17420b9c2a302b5 0x20a404f422d84ce)) (q (w 0x9760be86f0813f 0x974399895f0811 0x1dc3788015013e 0xa744b48684802b) (w 0x84c447824f04a2 0x22c1ec407792ce 0x543d387331052 0x2f64389409f8fd6))) (q (q (w 0x101444285d91546 0xa3c151892484bb 0x1b3c0cd89fd0696 0x21ac0d3880704ba) (w 0x22c41487eb14b6 0xa2c1a6409f813e 0x27e04f87de84bb 0x17c424788770095)) (q (w 0x20a4045882d105e 0xa2e52f86588097 0xfdc5b18995100d 0x154a025c3dd0096) (w 0x66436786f10be2 0x12e414804b0336 0x1e4c060817d118d 0xdf444e429d9052))))) (q (q (q (q (w 0x281c1f284310786 0xa8e1fb849f14b2 0x22cc5298be304b9 0x1c4c0cf82a3100e) (w 0x33c0b18bd103f2 0x231c2d5862b10d6 0xa74378808b14b6 0x1d7c414804b0e66)) (q (w 0x1e9c3c987f90f82 0x241c5ad404b802a 0x1f4400a890104bb 0x2002025c09f0096) (w 0x8343c988290b6a 0x1dec02587a7100a 0x19432c4015802a 0x2dba025c06b14be))) (q (q (w 0xd3a04fc3b11602 0x1e4c40082e703b6 0x1dec10985f50fbe 0x1bc400a87bb0046) (w 0x12441fa861e853b 0x118c23088cb105e 0x15ea151ca5b10d6 0x2962176c25f05da)) (q (w 0x11ea1a7c48f138a 0x19140888847012a 0x95c3ef411194b6 0x296c2d5815d0713) (w 0xf8a1d6c0150046 0x121c1cd848f0c46 0x22c14a4409891a 0x2d214ac0150f76)))) (q (q (q (w 0x5404580230a56 0x24b42d040b587e2 0x164c41685a9091e 0x1dec05a880708c3) (w 0x543dd808b0046 0x7cc41a40b587e2 0x16a405d85a1070a 0xb943c9447b8b26)) (q (w 0xbba2a0c0150f76 0x17e418681cf03b6 0x17341808a2d0cba 0x1fe43af832d0b46) (w 0xa7407180150046 0x150415d877b100a 0xc8457b87a6839f 0x1c4c0c8892d039e))) (q (q (w 0x20b4338848f092a 0xa5405a85930dee 0x22c011877b04c6 0x1ccc14e80150f76) (w 0x289a05ac3f1075a 0x65c02881cf97ba 0xeb4399829d00ae 0xa542ec8712852b)) (q (w 0x22c01180b50d9e 0xa2a05ac3f1002a 0xa740cb805700a2 0x1022145c3ad0e66) (w 0x1c4a177ca5f084e 0x4dc09287a7030a 0x12c3e8853905de 0x1ccc14e808b0046))))))))) (q (q (q (q (q (q (q (q (w 0x1b3c13183f1075a 0x1eec05a87eb0516 0x612177c77b002a 0x2b8c073418584c6) (w 0x98c01181850f4e 0x2d43f5828b0d9e 0x1c4c3bd80150f76 0xeb439982ef0322)) (q (w 0x5643d340b5853a 0xa542d680a50e26 0x1b3c4028213032e 0x8c12c82631586) (w 0x2d41d68733053a 0x22c49788070fd6 0x205400a87bb0ef6 0x543dd808b0046))) (q (q (w 0x217c281889681cf 0x98c40a41599356 0x1dec073828b0d9e 0x543dd808b0046) (w 0xec402c87d081cf 0x1f7c4dd88010f26 0x564403840506c6 0x1b3c3bd87fb016a)) (q (w 0x1014416848f0516 0x1fec05a8159100e 0x1b3c00a808b0046 0x10c423d40598516) (w 0x10141e58079110a 0x2bd432686f704c6 0x6c1b189c882b3 0x123c22c858d0a6a)))) (q (q (q (w 0x201c05a882d105e 0x39c37b82bb02b2 0xa2c3678059100a 0x5401187bb0116) (w 0x1d7c3e087f90ef6 0x16652283188037 0x12c0c888bb026e 0x84c447801b16c6)) (q (w 0x1dec14586cf04c6 0xa7400a87bb0046 0x6e07383ad0e66 0x8c109888f00b1) (w 0xbda025c77b002a 0x1964389893f092a 0x40401d812f0246 0x2d41d687330096))) (q (q (w 0x6c52d86450fd6 0x1e9a025c0150046 0x223c402804b10aa 0x1dec00a80230426) (w 0xa5405288ba8097 0xa7400a87bb032e 0x16607383ad0e66 0x1fac3e88b6304f1)) (q (w 0x6c52d862b00b2 0x12a00dc0150046 0x1eec02c86cf04c6 0x201400d877b002a) (w 0x201c20284608037 0x164367801b1422 0x8c3dd808b016a 0x194200ac77b002a))))) (q (q (q (q (w 0x1014414882d15ea 0x12e045801b84e6 0x2dcc1a4889517c1 0x1eea02cc0150332) (w 0x201c36780590096 0x15ea02cc01500ba 0x17400a40a585ce 0x165c0528792816b)) (q (w 0x22c367880704e6 0x7ec17a8924814b 0x1eec1a4834b112a 0x1bc405a8015014a) (w 0x12c36740a580b2 0x1de2025c8bb0326 0x201c00a804b02d2 0xe6c4db404b814a))) (q (q (w 0x1f7c0638aa30c9e 0x5a43e885d90fd6 0x1bc4045801500de 0x654389879300b2) (w 0x1b3c40384051052 0x29402587bb0336 0x273c0218a888097 0x26ea021c221151a)) (q (w 0xe2202cc4a106c6 0x12c0118213107e 0x1a403181ce8097 0x255a052c0150322) (w 0x156a05ac0150442 0xf92073c99b070e 0x127c1fb8159889a 0x73e0c485d8830b)))) (q (q (q (w 0x5213cc0a50be1 0x11c452c428b80c2 0x1ccc14587d102c6 0x16ac2c9862904f2) (w 0x1254389882f14b6 0xa2e414808b105a 0x22c1ec82790e65 0x1254389882f1052)) (q (w 0x9e6414808b105a 0x1e9c00d8b770f75 0x1b3c045801504f2 0x70c485401b8516) (w 0x280c2c6853d156e 0x22c416848f002a 0x6c3f5853f1052 0x26ec1ae83d28387))) (q (q (w 0x1f7c3e8880d0736 0x18a43fd88010386 0x22c416848f0b26 0x70e00d87eb1052) (w 0x27a13cc45d0fbd 0x20342b787d1107a 0x54c27c83c30b06 0x149c36785a30a92)) (q (w 0x9bc13982df05c2 0x1d7c40a82d504d6 0x19fc3fd87f90f82 0x11642c9862915ea) (w 0x88c400850d091e 0x1f7c00a87931202 0x20bc416843104f2 0x1cca04fc08b1052)))))) (q (q (q (q (q (w 0x67c0cc8713084a 0x22c05a89e30f4e 0x1eec025809e816b 0x17c43ef8793016a) (w 0x14fc00d87eb0386 0x20a44178a5b0b56 0x2734400401b8116 0x164c314804f0fbe)) (q (w 0x20a4045882f08b2 0x249200dc01b100e 0x14842b8854d06ee 0x542c68a130b16) (w 0x6c12c848f1052 0x2bd433f808b105a 0x184367401b9052 0x12e1fb84050fa2))) (q (q (w 0x25f44928281100e 0x163204fc3f1002a 0x123c4be809f01de 0x6c414808b1196) (w 0x2941178732813f 0x1d7c3c9892b0de2 0x22ec3d387f90f82 0x22c4148815013e)) (q (w 0x2d60a987de813f 0x296c2d580a50711 0x1e4c49586f11052 0xff40278806814b) (w 0xcac2d180b507e6 0x1e4c17280a50e26 0x6c3fc87c10ebe 0x20a42bd88150576)))) (q (q (q (w 0x22e04f84590116 0x2d8a025c04b0029 0xd8c12b896f00ba 0x140c29a83650fbe) (w 0x543fd855b0aba 0xfc44148a5b0b56 0x201a00ac2590036 0x6c00a804b8096)) (q (w 0x69c02540158116 0x5600a87bb0036 0x84a00dc39b11f9 0x49c1f0404b89ea) (w 0x27e34b893c8117 0x296090811f036d 0x11d41a9836d07c9 0x1174261845b097e))) (q (q (w 0x1244249889c816b 0x1b8c20f801481df 0x191405a8452824f 0x296c047862b0c72) (w 0x1b8c05e80570d0e 0x5bc37386d502da 0x2cfc0288b3f0b32 0x47c02b8686816b)) (q (w 0x49c59f80b50242 0x2d659d8331028a 0x2cfc05a805f0dc1 0x29c5c440b59676) (w 0x2cec02885db0d0e 0x2cfc092816f02da 0x2d43728331028a 0x16540d386ee816b))))) (q (q (q (q (w 0x19fc32680f0824b 0x10a093caf501e3 0x2a04480877902d2 0xa1413e84c11512) (w 0x2ddc13e84c10ae2 0x10c10b82c68087 0x1e445e188e48087 0x1e420a2c0830b2a)) (q (w 0x2a141a341c38b2a 0x1b1a12bc2c7047e 0x8b639387e9045a 0x8b414d81450b49) (w 0x6940a484a1062e 0x5bc041848f002a 0x10c03d81a70026 0x111c14782030ad6))) (q (q (w 0x273c0ad82570982 0x1c20a2c5711142 0x111c1128005051e 0x10c26089cf055e) (w 0x69c12b81451502 0xd240448b66844b 0x8940e282c1068e 0x69c0a285890086)) (q (w 0x111404e80b6844b 0x2de17a82ca813b 0x1304223828f0349 0x5cc0a4809d016e) (w 0x5141128317062a 0x160a0a2c2571142 0x111c0fd81ff087a 0x27405b84c11462)))) (q (q (q (w 0x22841ba831711ee 0x160c3b5838a813b 0x111c0fd81ff0a2e 0xdd426089cf004a) (w 0x69c54085891142 0xd240cd8b66816f 0x2dc0e282c1068e 0x2760d38589013a)) (q (w 0x129a05bc62f00e5 0x2411580b71316 0x287c0128311000a 0x5a418b41498886) (w 0x273c0ad819b0292 0xdd404e85710b0a 0x10c4508901028a 0x107c46d409d84ae))) (q (q (w 0x1fa20a2c2291292 0x5a40ad41498b2a 0x25f44e783171142 0x117c31f4169813a) (w 0x6962e886d30e62 0x1acc36684b10d6d 0x1634290822d034a 0x22840ad816f0406)) (q (w 0x69c041897d139e 0xc5c0b4807b11a2 0x22840ad80430026 0x111c1478259139e) (w 0x95c04e897d0982 0x52442485e082b7 0xa6c0418145049e 0x145c2458013002a))))))) (q (q (q (q (q (q (w 0x9418880090456 0x80c12c815b143e 0x15ac26089cf088e 0x2742c5858d12fa) (w 0x27612b8043034e 0x51637780c70f21 0x1322010c48f0041 0x273a0adc8851122)) (q (w 0x160a0b4cb391032 0x278428b84850b0a 0xd8c1e889c7084e 0x7fc59c88a1139e) (w 0x10c1a481a30532 0x95c04e8863068e 0x5a40018005027e 0x6640d183471366))) (q (q (w 0x10c12b88630692 0x287a09fc1a7013a 0xfa41b241698152 0x10428c8481079e) (w 0x16342c4844302d2 0x95c4d988a1027e 0x4fe480809d0086 0x165453a882101e1)) (q (w 0x5a65df881281e3 0x1adc3988595024d 0x1af40698168824f 0xc64101808301e2) (w 0x1742078c3170536 0x20c078879101a6 0x96409383190406 0x38421e803081e3)))) (q (q (q (w 0x4ec00184a707d2 0x16241ef8535138e 0x139c16282ab0586 0xc5c07882911726) (w 0x68c0cc813f0632 0x218c1a3834902de 0x10c12b809d1366 0x2cda018c0131142)) (q (w 0x10e04181a70b2a 0x8a04ec5950bd5 0x1e42021c2490086 0xc401140f18afe) (w 0x8a021c043024f 0x113c0094125824a 0x13442b484f70277 0xb7432f85e111d6))) (q (q (w 0x76c33c85e310e2 0x287c00489c6827f 0x5a626c80fd139e 0x9240b480fd0559) (w 0xc4156416988de 0x5a401183470582 0x6964e0831482d3 0x1c42112c5950f49)) (q (w 0x16543fb422d8b2a 0x8c144828f04af 0x9e4547825684f3 0x9e6011819b0fc6) (w 0x1ffa09fc2a5027d 0x89409f828b8b2a 0x11bc00a82590086 0x4fe1248169034a))))) (q (q (q (q (w 0xc3c0a1845f01d5 0x17b42dd85fd0612 0x31c1528ae10be6 0x8c0ca822d002a) (w 0xa9447840eb82de 0x31c075839f002a 0x49409382250026 0xd1c0b782df05fa)) (q (w 0x10c011813f0696 0x11bc0e1809d08de 0xc94150830a8087 0x4fe24784e2813b) (w 0x8c17d82f504ad 0x228c2ca80f08287 0x4c23782590512 0x2ba426340f18046))) (q (q (w 0x21ac13c88a30b2a 0x28ec5f285f3073e 0xd2c16f82fd02de 0x76c12e80f1068e) (w 0x70c124828b1202 0x72401882250026 0x1284116848f002a 0x8c02185330b1a)) (q (w 0x8fc28e40f188de 0xe7c116839b13aa 0x19145cd86f908ea 0x52420f8a350d1a) (w 0x163400a848f01e2 0x70c50585330ad6 0xc411280130086 0x2b22078c46f0046)))) (q (q (q (w 0x11642c189010b0a 0x5a600a848f0b4e 0x5a4271863312e1 0x7fc0638015083e) (w 0x6641168299024a 0x70c1248acb0336 0xc411280130086 0x11bc07881430046)) (q (w 0x107c01084e282d3 0x26742e0811701a6 0x6960118acd0043 0x6941cf81690691) (w 0x3c40a180150026 0x11bc0e18031044a 0x3c40a183470046 0x5a623781490046))) (q (q (w 0x11bc0e184b9073d 0x17cc2d58acd0026 0x4c1cf80d305ba 0x5415280f10286) (w 0x11bc0e18031044a 0xd2401141a58046 0x3c623780f10286 0x16541f7825d0aa9)) (q (w 0x24040b480430492 0x31c16e85f30c72 0x6940788199024a 0x89400a82a50026) (w 0x70c14581db0062 0x3f2021c02308de 0x3f412b40f1834e 0x54152876e82d3)))))) (q (q (q (q (q (w 0xbf40928127044a 0x2254552816f05be 0x2b5c0e180fd04ae 0x8c0d380430106) (w 0x275413b8256834b 0x10c0418ad7174e 0x2b5c48541ff8046 0x8c021808304ee)) (q (w 0xb7c0758012845b 0x22540cc8125154a 0x6941cf80430106 0x80c01181a70386) (w 0x8c0d38225045a 0x10c0418ad702d2 0x3ae0938023034e 0x49e01181a70285))) (q (q (w 0x10c0418ad704ad 0x142a0a1c023034e 0x7fc25383e9087a 0x2b5c0098021073e) (w 0x20c00a834902de 0x1624298858b0086 0x69c0a481c301d6 0x15c401882250046)) (q (w 0x49c01181a70286 0x131c44c83ee8043 0x4c0e1812515d2 0x22f43e741258b2a) (w 0xe7c1c9838f07da 0x49423481990b06 0x8c00981c302de 0x95451741258b2a)))) (q (q (q (w 0x228a0a4c5550287 0x16540a481250286 0x4c02180830506 0x123c44b89010046) (w 0xd2445085710b16 0x3ac0d38127068e 0x2b5c12b80210046 0x10c0418023034e)) (q (w 0x1fc1e7804c8043 0x215c28e858d029e 0x9dc10c8533048e 0x3ac010804d912a) (w 0x8601180430106 0x3b2011c6930025 0x1fe34980438042 0x17d4075c0210425))) (q (q (w 0x496010814a81db 0x49e0b788951679 0x50e06380b50721 0x278a05ac0b50dbd) (w 0x845d941498506 0x2ee01080ba8297 0x7bc15282e107ad 0x5f45d38722829f)) (q (w 0x4a0b4c6e116a6 0x841a041a581a6 0x7fe01084cc8387 0x1532109c0210991) (w 0x842a542198042 0x8b601084ca844b 0x231a123c0210a9d 0x8446542578042))))) (q (q (q (q (w 0xa2e010868484f3 0x1aaa14ac02115e9 0x844b9429d8042 0xb060108a5a855b) (w 0x1a92165c0210b25 0x8442342ef8042 0xc3601086ae85ef 0x20ba175c02105d5)) (q (w 0x8441b43118042 0xdb601089dc8683 0x2c821bbc0211059 0x8416743878042) (w 0xe2601085d8859f 0x25221c5c0210e2d 0x84340438f8042 0xe7e01085e48727))) (q (q (w 0x1aa21d6c02115e1 0x8413643cf8042 0xf4e01084b684db 0x3121ebc021081d) (w 0x8437b40c58042 0xf96010893487c3 0x23321f4c0210b69 0x8423143ed8042)) (q (w 0x5e010801687fb 0x15ea204c02117a9 0x8419d440f8042 0xbe010802e8677) (w 0x1ab2166c0210599 0x840fa44258042 0x906010824083eb 0x532015c0210055)))) (q (q (q (w 0x841d5414d8042 0x59e01081668757 0x8a211ec0210479 0x8427242298042) (w 0x110e01085b0887b 0xb5213fc02104fd 0x8425642d58042 0xf6601083d8888b)) (q (w 0x16ca07dc02101f5 0x8417644478042 0xf3601083cc85db 0x1772151c0210545) (w 0x8403b444d8042 0x114e010855280ef 0x73a088c0210221 0x8402541cf8042))) (q (q (w 0x22e010808a8097 0x2faa010c02102b5 0x212c3d2415b9016 0x118e59184b288c3) (w 0xb52237c6a70559 0x134457e447b85ce 0xd043d0448b8596 0x20cc10c44938f46)) (q (w 0xafc11444a78e62 0x3ac2d682a10bfe 0x8641f58224895b 0x1e84597877c87d7) (w 0x123c13c44b18f46 0x1306597877e896f 0x1eda261cb6504f1 0xa2a260c7b50982)))))))) (q (q (q (q (q (q (w 0x1bbc3c882e7054a 0xa9422244c78f72 0x43608684088993 0x1e42209c4130f21) (w 0x1672265c783093e 0xd941cd8a4d0b8a 0x1e3c501878b1376 0xe6c2e2850e899b)) (q (w 0x10d444089170a42 0xb2c33884cd06ba 0x1e2c50183730f1e 0x1e342e28a94899b) (w 0x4c3c4829d0cbe 0x108c4cc44d98f06 0x187433484d88847 0x1e24266878307ea))) (q (q (w 0x108c24b84990f02 0x11640ff83f10f22 0x123c37d84950f0e 0x24b428744238f16) (w 0xd744dd85c50736 0x1e3c501878b141a 0x280c1b982cb0ce2 0x1e2c21180550f06)) (q (w 0x12543c3848f08b2 0xa5432644238df6 0x14439d44238846 0x1b6c35e805714be) (w 0x5dc0c181870e36 0x1e1c211849982de 0x9e2211c6fb092a 0x108c37d84590932)))) (q (q (q (w 0x1336018877e8933 0x43413c877d0312 0x116421184990f0e 0xa72211c0130df6) (w 0xc5a24cc4eb110e 0x55405080b90586 0x27d421a8423025a 0x1b6c0be84b70846)) (q (w 0x28e421340b988b2 0x9e424789f5086a 0x1332161c42308b2 0x2e605c82c30302) (w 0x163425a85310f1d 0xdec24780ef0b36 0x1dfc0c0882504f2 0x1ce43c489e112a6))) (q (q (w 0x108c22c878b0f02 0xb0432282950c9a 0x34406586390486 0x4c20f84990582) (w 0x32e3c3871b08b2 0x1e1c36d83d70025 0x1c6c05c80cb0172 0xd2c5d388b08173)) (q (w 0x1c6c3bf86bd0df6 0x5f40c6818b0306 0xd22077c6db02de 0x1af2121c7e3142e) (w 0x3bc0b78243030e 0x6243bf81770e36 0x1c6c5ec877e8487 0x1bec077817f031e))))) (q (q (q (q (w 0x14405842c38486 0x10d602b87370163 0x1dfc1a48b61142d 0xb0c35e8435178a) (w 0x5bc07782430df6 0x90e33082ca81df 0xb0e1bb83f11499 0x96413d839f0105)) (q (w 0x123c161889684f7 0x157a161c5370396 0x1b041614415882a 0x72c44b8503082a) (w 0x16340d384a10a6e 0x140c20a42c38a6e 0x10544c78ad4882b 0x20a20ac5370396))) (q (q (w 0x123c1bb443580d2 0x19ac07f8406896b 0xb942e685a30d2a 0x97c41340ff85c2) (w 0x25e41ee82fe896f 0x15620d4c1cb0352 0x39a266c57d1562 0x1f62073c53704f6)) (q (w 0x9ee3f282ef116a 0x9ec02784cd0f95 0x1ff42c68589091e 0x14dc0e581a901ce) (w 0x39e00a89010586 0x3ea0d4c1470f55 0xb2c1bb85a9091e 0x72e1428a7881f7)))) (q (q (q (w 0x78616c81e105ad 0x1df43c383d90e35 0xb0e2a8842884f7 0x237216cc0bd0931) (w 0x10a45c8898f005a 0xbbe2528b7b02de 0x23614680490119 0x23400682930a0d)) (q (w 0x263c2fd802d05de 0x5bc2148b9116f6 0xbe4006428d8946 0xbbe450838d05e6) (w 0x1852146c1a70519 0xa36146838d834e 0x133617982f90015 0xd12007c17f001d))) (q (q (w 0x51c5c342918522 0x29540238b8d00b6 0xe34250828d175e 0x6042148b7b005a) (w 0xa4c46e8a66808f 0x2342528181008e 0xe342148b7b005a 0x10a41b285fb02de)) (q (w 0xe3425284a3034e 0xb40468358808f 0x5bc2148b7b0bf6 0x128c252804706ca) (w 0xb645081a7071a 0x22545db8b7308fd 0x1c6452e82c302de 0x25a451d404782de)))))) (q (q (q (q (w 0xfb2046c1db00b7 0x1b9436e841f022e 0x2dec1b4803102fa 0x123c0ae8b430942) (w 0x40405e816c828f 0xa9437284090516 0x2b2c07782df0dba 0x1b4c37480b506ea)) (q (w 0xa943cd428d82de 0x1c9a149c28b0932 0xb7c0748acb0932 0xa4a1bac0ef018e) (w 0x3bc063837508be 0x12841b4828d0062 0x1262149c48f028e 0x3b4570858101d2))) (q (q (w 0x2e0407783690286 0x51c2508369051a 0x2bda074c293091e 0x3a41498b7b02de) (w 0x2d40c68ac681d3 0xa2a076c0e9016b 0x5bc0a3c34905be 0x31c37e82a501de)) (q (w 0x3bc0c183690062 0x2b920c6c0ed01d2 0x25dc1a4828f05ea 0x2d140b787e3031a) (w 0x3a43ba80ed01d2 0xbf456686c081d3 0x942076c0e90d82 0x9c42cf81d304c2)))) (q (q (w 0xcbc11b824e831b 0x1592130c3050576 0x814146c4d314ae 0x181c1308309059e) (w 0x76c0ec839d0cb6 0xa2c16e8113021e 0x17d444782a502ce 0xa7446780eb0b5a)) (w 0x4c3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,5387097863744825597983),(9,86),(10,114),(11,8782530966338704686193726175051807),(13,7505387883296789250697935456788507),(16,106393515609144219029667872),(17,1288059732145463322),(18,14161445043),(19,1085496717980688559),(20,856725237389638826925274611738),(21,58830449360938),(22,132505983500321),(23,1360215742808981551),(24,1581243),(25,1523798),(28,960671695881713977011655163933),(30,129758144356491),(31,12765664863547799822362),(32,1053945129088696492),(33,287),(35,869281592588378142),(37,3154460710),(38,129205569708205),(39,16175005774),(41,6899870500373311791134),(42,1585329197147611168),(44,14698496157),(45,93698872183985379184402470),(51,1085486271345197214),(59,477893215886587456034651365398),(60,1585329197415661585),(61,10604445719),(62,508942495779250208),(63,391843406298734618),(64,13651694059682874056754),(65,1425454),(69,481935193277063238),(70,767581160931208250468149420079),(76,1558295503815794717),(78,11585073224685896048666),(79,14906635606647940743250),(82,770202957992124550),(85,8892357580805170102448),(88,5903674260600472608822),(90,105563586494497),(91,581898014901168852115137839238),(92,8006729189091798048822),(93,62129386946608),(95,64473683330876377718920003313610309666),(97,10551929455767118389273),(98,517946946456313882),(101,8043757784128191094838),(108,108816532138533191453835302),(111,72846451628441024945823924),(115,16174653495),(116,121506236358689),(117,432),(118,995381289220464673),(119,442401),(120,15705055413),(123,91282754872004460325232678),(125,869295890736218144),(126,16108044469),(127,4126125165187520389393436947090803875570352162),(131,8043618172539943247899),(134,4243165518152532975645),(136,409868250168680467),(146,2147737626),(147,788225052746457119),(149,66498004470788910746787873),(154,8080538682834816122944),(157,5570617367),(159,126034759864846843623465015),(161,7084234319280275202071),(162,1080947480969535511),(163,869282692704124950),(164,869290946088607889),(165,11806425149670160793647),(166,32437740757021),(167,427413762655321143917864083924467887513646),(169,15052993573043837698114),(172,12322825909438941618199),(173,11142698207316200529958),(176,7600923335263932358715),(177,157232310509594),(178,11745353782),(179,2080587798),(180,7600927852612421271585),(184,87421711753363),(185,125357278978208),(186,13208337187768711700553),(188,14765465781),(189,132503701938349),(194,12322933995829931016215),(198,3367566349224661081091790417276970942979039242),(210,3691241495),(211,1974465),(212,1053962173398122560),(218,1053947873706115122),(219,94018043199622),(220,842257802512646278),(221,124804368777350),(222,14905419600110310195234),(223,1585373175330578449),(224,1932092074401251350),(225,1441187618644951072),(227,103367400792108542871592982),(229,1085496718114955439),(230,1080927140004585571),(231,50033148305437),(240,767611684168065468537604784168),(241,11275657350),(242,11678310534),(246,8412701698093558784147),(250,34759975013199154105229334),(251,3408064),(252,117570471193471488694116358),(254,1504330933032583247),(255,193519952724000),(265,193520221224992),(266,14905446625006609326090),(268,1657386792527724592),(271,842269349062525062),(273,1058470171944280203),(274,1657386792527921200),(275,8892389103253648261258),(276,63779392602162),(277,1053937981860438154),(278,193520221159456),(279,2028404388097574244853803695472671),(282,901329760518984575619112189995),(286,48384350666774),(288,463919145969901590),(289,359),(291,1657386792259289136),(294,11142342363015744405542),(299,2147737622),(302,8670987648569691291822),(304,19108991236916165396961733961845014550),(310,11806208971389213605905),(312,117570471175457090184601610),(314,2271877482961575959455378239143952),(316,6174736416),(317,981886983951794208),(319,927789354141868058),(320,132505111224489),(325,30790016974870),(326,67133519155187911042231414372339908647),(328,1085473625417785504),(330,413),(334,420),(337,123314123359377918959812633),(342,416),(343,12081062034),(344,8855419042361449373723),(346,129205166882955),(347,72846414545774203305271335),(352,428),(353,99516406693921),(355,12550774954),(357,424),(358,517946396431958042),(359,481918149437308975),(362,35738154893344),(364,680106771759169623),(373,11806208973589042167833),(374,292759817054060569),(375,4482917660280064795871778228568211),(376,247607352773352924822072737816),(379,17594266632214),(383,1085496718115045454),(390,4243215057748501389391),(392,5906235424),(393,1053962723153895571),(406,247606446115881701997610811420),(413,71946493676246669195163410942241554450),(414,65289410557456870878118033),(415,1441187618913386528),(416,517972787932479526),(417,279804675381591002585202180125),(423,12323411414226354020431),(425,2028466290842674116885172300431366),(428,132502695165982),(431,8634058130525808877772),(433,1794261),(436,704545),(438,63779392733266),(441,8670996655769617293516),(443,6174670880),(451,32989308665882),(452,50033148035101),(453,517972787932512298),(455,26391433527334),(456,864774697177841687),(457,11806208971939372072977),(458,1747458235386396716),(459,62871263855890825760309384),(460,3506368),(462,14942159955973048975366),(463,56628540211247),(465,13651644576718465384498),(468,1085496717980852429),(469,8080367507011749019670),(470,43432857034774),(471,1085496717980950733),(474,1058466322848080019),(475,5792971277609987088524),(476,916146359274931756155043266610),(478,8855274888140710928435),(480,1630361895557537869),(484,1612345298024603689),(485,1855545174051389472),(486,8634058074994229567538),(487,50032946708506),(488,15906595021),(489,34760565381070958293868591),(490,11437499272096353927190),(491,50033617788953),(492,50031738748959),(495,16376537323),(496,292764765259038737),(497,183623811194954),(498,409860003831472150),(499,183623744045126),(500,56628540203050),(501,7464206541237453734074509424951330),(502,50583642456090),(503,1540278906014588953),(509,132506923425997),(510,1585317101915709472),(511,16617155297192223428673112734328700945),(515,13726043985930529177650),(516,517964540790104090),(517,1085487371528036553),(518,13651644576717525745714),(519,35737886392352),(520,14698537165),(521,120410281476150),(522,132502762266769),(523,1080994218401956027),(529,119307481538614),(530,11806208973589243494429),(532,105563720646689),(538,10671415342),(539,8634062628074497917066),(540,72544183090809514660061227),(542,508963388580814865),(543,70730240842023453326450794),(544,55616823422433217888854151),(545,8043708243432174190624),(546,481917599077490714),(547,463903200903553035),(550,8782530966338704681682979587874833),(552,12618036865563303231567),(553,48383813427217),(554,842260551895662620),(555,105555331112985),(560,8855301948774091194429),(561,7018253522754801600073995938955290),(562,247614909629780805311978291224),(563,106115221364881),(567,347),(570,1558296054712647754),(571,2332724718724998253256490438705158),(572,1558296054712582170),(573,292766964819165209),(575,810742502202261534),(577,8855365002467409100888),(581,517973337956999210),(585,8633913959253377761318),(588,517963990832963606),(591,62128313196576),(595,111230030553349177867632670),(596,1558295504352665629),(597,1504258906229694481),(598,4243233067197262110767),(599,1288061931101593622),(600,108207494769468566795665455),(601,12765628834750780792858),(602,14831714336),(603,3991985854153201052113576856492454261295464482),(604,1288077325875019807),(605,105557411618858),(606,986375740105891990),(608,108207494796490164559937583),(609,8043618171435868438560),(610,123616834470152191827386402),(611,72542633411212427745779734),(612,4243233054552609906714),(613,1080977166172602400),(614,8412584594056007590027),(618,61479127544630898690383651207710572578),(619,8043618171432042995739),(625,126038633780181514431455287),(628,981868287690530839),(637,1657386792527913033),(639,31738066224965565326655522),(640,1621357445551554600),(642,8855301933380122583070),(649,1630433370859986986),(659,32947139713123221101887532),(660,1639371844329504812),(663,1085496717980688557),(669,120410080493714),(670,1080994218401956012),(683,86868264411159),(684,8892375604000712237256),(688,12618257541945044385871),(689,24832065637),(694,204517015191604),(697,1080977173152145472),(704,8043645190834743615543),(707,981886976972283931),(711,13651671607113128214578),(717,14351864145614343323654),(719,14315123789751604543522),(721,15089887040847405711394),(725,3514655),(726,3547451),(727,1058466873409265803),(731,1053944575104409658),(732,3186967),(734,3186971),(735,11437373171306787553299),(738,128650578780214),(739,91277847448039477437923375),(740,1360143716006101039),(741,235850546364486),(742,14794739135668052885538),(743,8892389113700082729166),(745,475417337985142373782020735040),(746,720663361889706131),(747,10884029392041627942946),(749,986376289995956359),(751,916146359275120907338318757918),(756,1080950779504238625),(759,28723126303),(762,3547447),(766,3416379),(767,11585037196439035723823),(768,13208332681418425950255),(772,80273610948709),(776,3547457),(777,1053944571010342955),(778,105563720744993),(780,14647165200672710262850),(782,14942313105852063088706),(783,15052993570294320398402),(784,5903674258397220945966),(788,3481935),(789,3514703),(790,111829881547431942942285874),(791,1058466323049865370),(792,86871082803233),(796,3514711),(797,8633913992795529773222),(798,33853944681719847509622818),(800,1639371844329496620),(802,3514715),(803,247616118703174372530829410332),(805,711649014735487006),(810,80273610948710),(815,3449191),(816,3481959),(819,1080944184179867760),(824,3481963),(828,11142297321521979711530),(833,1053922586415644778),(839,1080959577744744497),(841,10551929453568162258970),(849,134702725243050),(851,3416411),(856,869296443512455201),(860,14161502355),(864,105563586428961),(876,12323339334091656585295),(899,8043483057952845250653),(901,58337127877493368577728540),(922,12618090910408166268998),(923,716158662817660982),(925,80273610948662),(927,837749804301860922),(929,864771402066083904),(931,927821796849270862),(933,1080969473349263407),(935,981883686357368922),(936,120410483581133),(940,869282149592932502),(946,123615100291544634567647238),(947,117269494144196338226946082),(948,122105197422654854925770786),(949,986403780672577695),(952,98967590600758),(953,120409073991837),(955,131955220422710),(956,129205167055002),(972,102264782659642),(975,837768498281513018),(1009,106114483216529),(1015,98967590600806),(1017,1053941280395296874),(1028,1639370194860736556),(1030,12322934004626561294410),(1035,123323641973908741550309414),(1037,12550594707),(1041,1933493),(1045,203417369329699),(1048,131951059845201),(1049,1080950781651853342),(1052,1058466873409683663),(1053,128654538801323),(1055,3547423),(1056,11437814574651831443511),(1057,1080983767806247005),(1058,113262583144512),(1066,1360145915297792047),(1069,157233854013465),(1072,132506923581642),(1074,80273610948694),(1075,22951780374),(1077,3514721),(1079,2951834876849242365994),(1080,3449143),(1083,120959232483488),(1084,120410416455834),(1085,1053947873639292992),(1086,3481903),(1090,1585329197147226129),(1091,3449175),(1093,108202661326189092844003375),(1095,3547439),(1098,106114617548960),(1101,14698373277),(1102,14315123807345938333762),(1103,842261101920067731),(1104,229),(1105,131955220938833),(1106,842260551895662682),(1107,129207314784410),(1113,132504104575136),(1114,981847947531182163),(1116,837755299443515453),(1118,1058466322915647686),(1119,8633787858466026315806),(1127,3449203),(1129,132502963200105),(1131,8634062630277010899082),(1133,119852807610407),(1136,102816753819802),(1137,2089335797133173826439968242941962),(1139,2170465435547780508135207559380998),(1140,932347388117860368),(1141,3416435),(1142,1360145915297783846),(1143,10201784459),(1145,132505044066449),(1147,120409074057375),(1151,14765433011),(1152,227),(1153,129207784259693),(1154,8892393606303452627088),(1155,15772434571),(1156,120960977551507),(1158,132506923581610),(1159,106115221397657),(1164,8634062628074900676755),(1165,958557),(1166,990912328639144083),(1167,11585073225236054728730),(1168,711652309847171095),(1169,3416427),(1172,16443400338),(1173,35737819283481),(1175,508942496047685664),(1176,1657386792527921231),(1179,1998941),(1180,87421510402081),(1184,106114684551225),(1189,94904624852840169098043423),(1190,1026919682631098536),(1193,12953297049),(1196,11437373169657520209951),(1200,120411087610010),(1201,87971601760395),(1203,12953321521),(1204,12953321529),(1205,1085492868750573725),(1208,1540278906819895321),(1210,869297543158374545),(1213,35738087718941),(1214,1802421),(1215,12550873258),(1216,1062974871083516104),(1218,10552235715936553009183),(1222,842260551895662646),(1223,125359158263965),(1225,16617236431784211581225751566692401181),(1227,8670987648019868237962),(1228,1085496718115152076),(1234,1504253408134668358),(1235,130305953980587),(1236,292766414593589277),(1237,16175161564),(1238,1630361895557636173),(1239,13318999609771288756258),(1244,1085496716772851885),(1245,120960977633482),(1246,103367400792108542938767439),(1254,1504258906229702735),(1255,12550832298),(1257,12953321625),(1260,1666452816124461106),(1261,13355924648406880313355),(1263,119852807479319),(1264,125358889861273),(1265,106114684551321),(1266,125359158403281),(1268,106115221422129),(1270,106114214731921),(1271,893021),(1272,106115020095641),(1278,106114483224721),(1279,8670987639222433071242),(1282,8117346603139205382289),(1283,1585329197416046624),(1284,990879889489027212),(1285,16376488109),(1286,125359091187912),(1287,127557845844085),(1290,12550750355),(1293,1026941125658214554),(1295,16443138194),(1297,238047489024042),(1298,98416425255046),(1300,102816082509963),(1302,13355929156955920621615),(1305,8855274904080005603375),(1306,111829918476942290041921591),(1309,11437499272096421175334),(1310,13060772240176380764199),(1313,120410080534685),(1320,12617969311018801094687),(1321,106115020071065),(1323,1819518574713471015),(1326,106114617442449),(1327,986376289995923603),(1328,8412526042313250930856),(1331,864790096045736000),(1332,864787346394071104),(1334,7084391984856363483200),(1338,1360149213027319825),(1339,837755298839748666),(1340,132506923598000),(1341,96217938935824),(1342,1026926830329102471),(1344,134156526633132),(1353,927828390495969310),(1355,113809252556830),(1356,12322888959833724805151),(1358,113259898937422),(1363,108202698242195238399959087),(1364,869296444452093982),(1365,1053948428093325418),(1367,986376289861714068),(1370,1288079525166710815),(1373,13208386729564038815782),(1376,13208332681419566997542),(1377,132506923434160),(1381,106115221414045),(1384,13355924648408021327914),(1389,8855148803289835233310),(1390,8080516174183870578843),(1392,11437499272096421175318),(1394,810742502202212376),(1396,131951596798041),(1397,927840490828922958),(1398,113254932537383),(1399,1099010814726447257),(1403,102815075917981),(1405,720663362091032723),(1407,1058466873409659027),(1408,1058466322915647623),(1410,15839486109),(1421,35738154827808),(1422,111829881506892948957519927),(1423,122407096840672632358789126),(1425,981890282352779328),(1426,103371200875429273300230166),(1428,1026919682966642856),(1430,837755296490463263),(1431,108203104088588605979025455),(1432,128655813378154),(1444,981870487519322139),(1446,869282149794193510),(1448,83569729544279),(1450,1080949682677350433),(1452,869295894763380881),(1453,71032730817082911062605962),(1454,8892389113697733558444),(1456,106114483200145),(1461,869295894494912657),(1462,128653061865561),(1465,869290946692645017),(1466,981871590654828571),(1468,1504264404861640783),(1469,105563720712225),(1470,105563317993505),(1471,864787346394071073),(1473,842260551761551505),(1475,927847086958428193),(1476,120410617389210),(1477,105563720302625),(1479,109412029908202684592807978),(1483,8855279415932480438384),(1486,1053947876525031457),(1487,981890282486972449),(1488,1053921484755968033),(1489,856720400726683807567648915482),(1490,1053947876122378273),(1492,8633792379110902775914),(1493,106114617516192),(1494,1080983771161509969),(1495,132506923376816),(1496,1080977170870444062),(1500,106114617417873),(1502,106114214789265),(1503,79167991635984),(1505,131948911910951),(1507,132506990543017),(1512,1288061931168718877),(1517,8892393618399087435921),(1522,284752505349182113926925770781),(1523,12765664862997775466522),(1524,132503030800430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2524997 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xafc51d8a3d0ac9 0xe740c6865b0576 0x31416682050416 0x33c064815f088a) (w 0x223c2fa88cf04c2 0x57e15280eb053a 0x1c440af870b0105 0x1bd438487010dfa)) (q (w 0x25d4077833102ee 0xbcc233415f82de 0x63607480ed0c2a 0x27b40c689fd08fd) (w 0x5bc016861502be 0xc42074c0ed01d2 0x3b622c80ef07e2 0x15844de841b0c8d))) (q (q (w 0xfd43c087890f1a 0xf1c211814108b2 0x57e3c5801313c2 0x1e1c1eb805f0e35) (w 0x278436d801306e6 0x221c0af87830f16 0x116413c8311053a 0x11b41af418d81de)) (q (w 0x106c219836c8417 0x187420f809e84c3 0x6342e282610c8e 0x1e2420084050d7a) (w 0xf1c21181410f02 0x1164077831104f2 0x27e009829d119e 0x984323838302e9)))) (q (q (q (w 0x1e444cc820b0b8a 0x57c3c1878d013e 0x1e2c3c087890026 0xf1c07684230282) (w 0x1164077831104f2 0x27e14e865f110e 0x1164077849f0825 0x32c0c88af681db)) (q (w 0x108c252858d07a2 0x27c1b0835b08d6 0xe1c15f856c82bf 0x46615481190ace) (w 0x16e408c8ab501ad 0xdec30e889d0d2e 0x107c39a84910032 0x221c18882790932))) (q (q (w 0xb042d5829d119e 0x1044076878281af 0x1df406b878701db 0x4c23580e302be) (w 0x3bc3c0878908b2 0x27c1df836106b6 0xd841ad846a81af 0x1d440654119813e)) (q (w 0x3bc18883f1013e 0xc441fc878308b2 0x67435e80ef08b2 0x2e605c84230232) (w 0x1e1a04fc0ed013d 0x1c6c077809f07b2 0x132a04fc0b90efa 0x125408640b981de))))) (q (q (q (q (w 0x32e36886e50dba 0x29dc24a84e30df5 0x3b61568409091e 0x4662c0841f12e1) (w 0x57e20282730431 0xcfa0bac1c10581 0x74070418d8d1e 0x3c325419d814e)) (q (w 0x1c740be86dc801f 0x10ac23e858a8383 0x1e2105c0a71252 0x1af43c386fb092a) (w 0x8341f4428f8f22 0xc74341873f0527 0x6ec512816b0a3e 0x29c32a873b036e))) (q (q (w 0x674105806f0106 0x5ae032819c814f 0x6740b5806b014d 0x5ae17c8290814f) (w 0x37e1d488a101bd 0xd920ceca2301d5 0x2284006420b9142 0x2e450800a801b)) (q (w 0x2602003c8a1000d 0x228450642919142 0xd7e45089e4863b 0x286a1b0c8a1131d) (w 0x228453e43659142 0xdd64508a6086e7 0x2f6a1bdc8a11299 0x22840f643839142)))) (q (q (q (w 0xe364508b2883db 0x2aa17fc8a105fd 0x22844b540ab9142 0xf1e4508558877f) (w 0x29e20b9c8a102e5 0x22840e543d19142 0xf5e45084cc8397 0xb3c2cd83250071)) (q (w 0x1324152810b0212 0xd2a01cc1d303b2 0x1ec0fa410b850a 0x254c0fac6d30e4a) (w 0xc9639380151066 0x18c2209c0310e39 0xb44207441b80a6 0x15a4169886685a3))) (q (q (w 0x221c32f88cf09ee 0xd541ab8351053a 0xc72169c7bf002a 0xb4c3c0431d893a) (w 0x45608a816285a7 0xd46286887b0055 0x4f624489090279 0x16321aac8ff055d)) (q (w 0x97c31e43578902 0x5a211c23904ca 0x9440d682d10f12 0xb2c43e80eb075a) (w 0x173c4d542d185a6 0x6cc56087528857 0x2d443ec446b835a 0x7fe22f81fe88fb)))))) (q (q (q (q (q (w 0x1ee20a4c1a30291 0x5dc398447f8bd2 0x118416a41778e22 0x1a4c3ee44618f72) (w 0x40416085ab02ee 0x1e4409481310e62 0x128e5e182dc893b 0xb7452b81df0739)) (q (w 0x129616980d312b2 0x1cc4265c0d304ad 0x5b40cb8ae8899b 0x28942668483016e) (w 0x1e4448e848f000a 0x1274056800911ae 0x1c443dc81890fba 0x235c5c480310ef2))) (q (q (w 0x7360e68568816f 0x120e101838b0ffd 0x184366817f04ad 0x1bc398879101a6) (w 0x24045ad44cd8fba 0x1e4415281cc89a7 0x106440182ad11d6 0x134c00a86b90f4a)) (q (w 0x73600484cd0d72 0x23b2266c49d1712 0x1e4426687110072 0x1d6c04182cb10fa) (w 0x18bc40180150fea 0xb4c3d2849d039a 0x5343d244d380de 0x1cc426681770e22)))) (q (q (q (w 0x120c18c414d89a6 0xe6c00a862f1006 0x12740e6814d091a 0x53405680b6829b) (w 0x127418b849d0012 0x5de5748452816f 0x216a0e6c4d11005 0x1bbc3c884538086)) (q (w 0x243c3dc44838e62 0x12bc38882570302 0xb0414585ab05be 0x2dc3d282a50906) (w 0x1cc43ee80d3002a 0x64455744838f22 0x1d6405b8461015e 0x118624e848301b6))) (q (q (w 0x9a418889930459 0x1fd43ad88a312f6 0x65c38882d30d9a 0xb84172816d0322) (w 0x11843ee87590f72 0xa54326814d1272 0x120c06d80b70f4a 0x1f72230c791093a)) (q (w 0x1f3a263c4c7028a 0x1184377814d02ee 0x120c02e814d8d9a 0x5b405e84a282ef) (w 0x21c4241849d0336 0x1e943c882a5053a 0x5dc0418015016e 0x1e9423084c7029a))))) (q (q (q (q (w 0xffa0a6c015016e 0x84c11682e10656 0x19341c9818d04da 0x20c3fa875b0c16) (w 0x210c14a82d30d9a 0x17540b781910e22 0x1d643dc814d00be 0x5de3ee879101b6)) (q (w 0x24002819700e5 0x5de06d817702da 0x644451884306ed 0x1bc02e816d02de) (w 0x5de06d814d02ee 0x5dc08f814d1085 0x1f742048014831b 0x5dc0a681010fd2))) (q (q (w 0x2d541094177831a 0xa9400a418d9086 0x2f0c16d421385ba 0x8b607585f50f22) (w 0x514136c4990029 0x5343f487dd15d2 0x8d4568414582ee 0xb4c47341778742)) (q (w 0xe4e169839c846b 0x1862000c2d30001 0xb4c30e439d85a6 0x1186169889c87ff) (w 0x166a241c2d30c3d 0xb4c3b2449d85a6 0x131e16988e28947 0x7e2138c2d304e1)))) (q (q (q (w 0xb4c29341f985a6 0x134e1698b1e899b 0x5a1a1c2d30685 0xb4c19d401785a6) (w 0x8be169822e8677 0x54a232c2d308c9 0xb4c151415385a6 0x1136169844c8547)) (q (w 0xe203bc2d300ed 0x30417b403985a6 0x135e0a084d685a7 0x18ea083c15d020d) (w 0xaa4222401f803e 0x93e182824e8553 0x223c0b18305867e 0xe6407585ab0c22))) (q (q (w 0x1e54062877e888b 0x1e4403c86bc89b3 0xecc004853a89c7 0x90c55d403b8076) (w 0x14b401e82268487 0x89e1d289da807b 0xc2e18480350615 0xc8433088cf01fd)) (q (w 0xb2c14e840f09a2 0x1d6c3fa88031636 0xece3498032874b 0x1baa021c2b10086) (w 0x167a272c6c90316 0x1bc36144e7893a 0x1a42e944eb80ba 0x1e540c0871c89eb))))))) (q (q (q (q (q (q (w 0x2b8419a83088a07 0xa7407588710b5a 0x4040b14507854a 0xdac2e582c08a17) (w 0xef61de87908a4f 0x15415d838509fd 0x182c326833f0386 0xf8c1e18376870b)) (q (w 0xf0e160862b07e6 0xfce3d781170f29 0xd82238c47107c5 0x2cb438e433d867a) (w 0x28ec07282dc86c3 0xa940a340e5854a 0x13fe4808b5c828f 0x1e003800b001d))) (q (q (w 0xbc2007cacb0881 0x184041444183d6 0x14c62d184828a5b 0x14ce36e84c90dd9) (w 0x132439780c102cd 0xb4c38e40c18a66 0x30604185330182 0x223c14a860b0609)) (q (w 0x176c5d442d381d6 0x5b406d8ba88a67 0x48408f86828a6b 0xcea090c0570a6a) (w 0x48438745358672 0x2e745d28ba10312 0x382090c16f0f6e 0x1fca070c01d1752)))) (q (q (q (w 0x4844f6804914a6 0x38404380f48313 0x2d641a287f30166 0x21e09089ed02de) (w 0x2ce1af80f3072d 0x21c1798b610fe5 0xcf2043c12113da 0xbcc3f982890166)) (q (w 0x116413640b393da 0x1f9c06980b301f2 0x47c09480a30e5e 0x21c0578a09076e) (w 0x1e3c1b4816f0312 0x26c0a840878242 0x1cbc0b7811f02da 0x26e04386ed02fa))) (q (q (w 0x26c299826d0fcd 0x31c0b7817d0e5e 0x1bb45b683690f1e 0x2aac565409b810e) (w 0x5f4397809b0092 0x12609080870dda 0x1b2c0bf8acb0e5d 0x1bb417e81210092)) (q (w 0x48402486cb0316 0xf5c5b587f28093 0x1bb2043c9f113fa 0x124387818313a6) (w 0xddc024c16f0242 0x2ea204dc7e7092a 0x21a051c057113e 0x3543ed40878332))))) (q (q (q (q (w 0x1f34041835300ee 0x1a0c047805f00ba 0x264254842d010e 0x26c1c082c10c8a) (w 0x15c3c787f10eae 0x10fc3f380a30f46 0x2ea203bc70f0332 0x1dc043c05702e2)) (q (w 0x21c387849504f2 0x664024843f0fce 0x27c407387f280ef 0x21e0cc816b0f1e) (w 0x12418884051006 0xb72047c0770d96 0xa943fe856509da 0x13e42c180150ad6))) (q (q (w 0xbf44f18259048e 0x11640cc878f0896 0x21c4018405011e 0xa5433f80770d96) (w 0x3ac2fa82ad11d6 0x13e4507409b8fb6 0x96415282470452 0x101417e89e3002a)) (q (w 0x19fc22c80871006 0x1e3c04d8295011e 0x1de03b86cb0332 0x1de03b80310f45) (w 0x12401883e50f45 0x1cbc3c787db01a6 0xbda043c7e700ee 0x1cbc3ed80d30092)))) (q (q (q (w 0x14f2047c78f00ee 0x163412283db034e 0x414387819f02ae 0x1dc397808f0202) (w 0xc9c220408f8f46 0x21c448f809d05ba 0x2f942e085c30bfa 0x12843878105095e)) (q (w 0x1243f88757011e 0x1f6c06980e30662 0xa9404380770e5e 0x20a03bc78f0f46) (w 0xc403b40878292 0x23e08083aa80ef 0x2cc203bc0770029 0x1014598409b893e))) (q (q (w 0x114c397805f0d96 0x1bb43c780490622 0x133204ec07716da 0x2db404d40a3840a) (w 0x2743e680770092 0xd401b802a80ef 0x27610b80828137 0x2ce1f984090f5d)) (q (w 0x1e0c3c3830d0f19 0x38e190833e81c3 0xbfa079c7790105 0x2a4c11e40f58752) (w 0x2c943e240f984ae 0xa7406388870932 0xa0404140c781c2 0x58c01b852681c3)))))) (q (q (q (q (q (w 0x26941fa845108ee 0x34441f88870c52 0xa7416582790622 0xde1b5824101d6) (w 0xf52090c333029d 0xfdc54c412981a6 0x53e25c878c8293 0x53c26584ab0d79)) (q (w 0x54616085ab0c56 0x1e840abcb790f2d 0xdc3c1416b8f4a 0x34c3c480d30e72) (w 0x1cb42ab82568313 0x1f2c24f87fe8317 0x8f60c480f8842f 0xab447583bd0b1d))) (q (q (w 0x9b624e8662848b 0x3e607c8189042d 0x6260d781ad04a5 0xa2003c00d000d) (w 0x20cc1bb400d8d26 0x7862eb81e08053 0xa06129843904a1 0x91e1fb8385048d)) (q (w 0x89626e84df0449 0x182c071867f048d 0x137426f893081c7 0xa261048308848f) (w 0x1d6a047c08f05ed 0x2179c1ad049a 0xc3612b80cf0192 0x1d9a19ec30705b9)))) (q (q (q (w 0x58c182818903f2 0x6e20c801a860b 0x14a219fc8550ff9 0x7e4222867704b6) (w 0x19040154345824a 0x1a6420383030a22 0xc7c19085a30cf6 0x1442181c29d119e)) (q (w 0x90a11cc2090472 0x103c18181f103d2 0x120a1a9c4d105aa 0x12241f9435f86fa) (w 0x18412e437d8202 0x12441ce438587e6 0x2e2400d837c872f 0xfcc08286ff0942))) (q (q (w 0xa7446787950202 0x281a00dc1f71246 0x10aa1bec3f708e2 0xf0c24d439d9202) (w 0xc341d4c4310c92 0x45c3a6831106ee 0xede26b85870226 0x70e172826f0385)) (q (w 0x19dc24e836f07cd 0x248c1fe811502ee 0x44432685ab0c56 0xa5416083a103ee) (w 0x1e843cb85b70f46 0xdf41d941118e7a 0x1e6c3cb87a50efa 0x18ac2d582950c9a))))) (q (q (q (q (w 0xedc0b141158582 0xb042d58bad0f8a 0xe7408a83d902ef 0x14fc088879a84df) (w 0x45c00680328223 0x3616086450b56 0x1084252437d8222 0x8e41dc85690066)) (q (w 0x8bc15284d1044e 0x1f843e287870fce 0x4441be87e50e9a 0x248c14e88cf10e2) (w 0x340bb411183ee 0x541378111022a 0x2d7411f83d0801b 0xd8c1df4111921a))) (q (q (w 0x54c01b41159172 0x18ac0c28256806f 0x1fd401b41538582 0x58c0a980d10946) (w 0xb042d583c304ae 0x14ac1c18ac2806f 0xd4c11c80fe82a7 0x12e43be417789a2)) (q (w 0x13c2117c2c10b56 0x17141b58341056e 0x54c265878d0f1e 0xa7432f8151050e) (w 0x13c22c823c82a3 0xd1211cc15d0f96 0xeb41e18a2d01a2 0x20c088878f0b8a)))) (q (q (q (w 0x8e423581510996 0x197c29f8033045e 0x24040fb8923053a 0x5dc1d2400d801a) (w 0x1e0c39c803682a3 0xcc11784b90f1a 0x3600682c10b56 0x34c0b7896915c1)) (q (w 0x3bc1b4829d10e2 0x9dc1618006806f 0x5bc1a6827d0506 0x3a625080e882ef) (w 0x2dcc003828306e9 0x1e0b7889514a6 0x8141c9865d0519 0xc2c184810f0946))) (q (q (w 0x233c15280c50bfe 0x6b407585ad053a 0x93c0b3410f83b2 0x223c0b789e9021e) (w 0x34c14582df01d6 0xa744388129054a 0xa2a087c0ef06d2 0x2f4437d41679282)) (q (w 0x1e342458521160a 0xb042d5822f841a 0x1b24502853c8473 0x1c3453a84a1160a) (w 0x4145e181db10f2 0x8e426482530202 0x8e6075888f041a 0x1bec36d80c30f09)))))))) (q (q (q (q (q (q (q (w 0x148435e8b050346 0x1e343c8848b14ea 0x223c16085ab041a 0x30e03b823901d6) (w 0x1c3453a81a10d91 0x94c0828bc303b6 0x83411c80c30992 0x30e075888f00ee)) (q (w 0xc3410b83a9140d 0x6b45e181db15da 0x132412981050226 0x193410680c3045e) (w 0x223c16085ab052a 0x30e236807701d6 0x3bc08781db0251 0x57413d410f86d2))) (q (q (w 0xa74438810f0227 0x252c46d8252845f 0x43c061822f054a 0x3ac438888f0b5a) (w 0x5403b820d053a 0x144c24440c38106 0xb6a087c4a1160a 0x171c0ed82591282)) (q (w 0x15ac1148014845f 0x43c2c58419060e 0x41437d84a11712 0x49415689230202) (w 0xca089c11300ee 0x8a616085ab0972 0x101a11ccb730fdd 0x9c415f823d8d22)))) (q (q (q (w 0x13440d782110aca 0x233c06282a5059a 0x2baa108c2f7053a 0x8a4089423f96e6) (w 0x93e1cd838a8227 0xbec17a812715c9 0x49e0ae817705fa 0x30e061811302fa)) (q (w 0xec420283e30f05 0x2ee424486bd0736 0x8a43c886fb0942 0xb0431581050202) (w 0xbe427441058186 0xb7c0bc8ae10e9e 0x101403c80fb091e 0xac40838bb90d8e))) (q (q (w 0x45c02681050f0e 0xa7443882950c9a 0x3ee09280150186 0x9743c1834f140d) (w 0x18ac0b181010b0e 0xa54160864d0b56 0x138a082c7911202 0x8a40824107891e)) (q (w 0x52061c0c301f6 0xfa201bc0c3006e 0x442061c1db067a 0x69c01b40fb9202) (w 0xdc114877c806f 0x12c1b88234820b 0x124c27e82a7053e 0x1e740ed84b105ba))))) (q (q (q (q (w 0x21c43d1877d0f42 0x21c089c29d0cbe 0x70406986bf002a 0x1e94082836902fe) (w 0x69c01b877d02ba 0x8c41c98214810f 0x33c1f4839f006a 0x5ac01940358192)) (q (w 0x7040038360822f 0x107c25f847482f3 0x27fc3cd839b0932 0x21c483817904ba) (w 0xb0432280151202 0x4143be836901a6 0xda40ab803702ba 0x1e94160862b020a))) (q (q (w 0x58a0abc0370f42 0x1c08841038206 0x55c08283610382 0xdc0ae80871202) (w 0xc1c4a082d6800f 0x17d41cf83e904b2 0x20c39681db01d6 0x2f40b6871d14ba)) (q (w 0x20a01bc101000e 0x1c743968a5d0186 0x3ac2fa800700be 0x12d457f4037806e) (w 0x21e45e8a9707e2 0x97426786010e59 0x1c14e865f0106 0x21e043806106ce)))) (q (q (q (w 0xe5a061c05f000e 0x1484301847909f6 0x147c28d832f0736 0x80c10282bb0e62) (w 0x3141668a3b0222 0x1c7439483311202 0x1c396808303b6 0xb043228141002a)) (q (w 0xa5433f80eb0bea 0x112c01940c594ba 0x1bcc254849504f2 0x1c741608645018a) (w 0x30c3938007079e 0x76c1098007006e 0x1c7407585f50e5a 0x17c0038a5d0106))) (q (q (w 0x9644f1807a806f 0x223c39685c7045e 0x1c38e80eb0bea 0x297404140c380ee) (w 0xdc02f80c3018b 0x59c1778920806f 0xa14152803307f6 0x192c03880150142)) (q (w 0xfc44198b011372 0x1224053848f06ee 0x1c38e803b0c5e 0x14ac41940718762) (w 0x106441c848f06ee 0x147c28e84cf0ad2 0x233c15282cd0406 0x2861d8871d053a)))))) (q (q (q (q (q (w 0x1c0388101002a 0x20cc142855a80e3 0x143c1bb852107e2 0x1234243839b091e) (w 0xa7446785690832 0x1cb2053c2ad1246 0x20c05380c3917e 0x29e003871d054a)) (q (w 0x43c379803911d9 0x3ac44780a7041a 0x1c5439482ad1246 0x1dc003871d0202) (w 0x29e07383588073 0xdc03880390029 0xd2413b8aa88073 0x1324082c0830696))) (q (q (w 0x1c403b8039002a 0xe601b80070e3a 0x5b2038c06f0105 0x6ea087c131076a) (w 0x92412e810f00d6 0xba087c03b00e2 0x20c075888f12ce 0xbe01c810f00de)) (q (w 0x4040b688410691 0x72c41940398992 0x4c639386f30712 0x20c0e580070649) (w 0x4c600380830262 0x2b6c1bb89ef0431 0xa5433f88330e62 0xbc0988007034e)))) (q (q (q (w 0x2aa41a44131806e 0x416003810482af 0x1c7410683e90e59 0x4c403b8105000e) (w 0x80c4818218820b 0x28cc3d28679080a 0x20c48087a10222 0x19fc075888f0d7e)) (q (w 0x11740514131852a 0x221421886790432 0x1fa4202807904ce 0x11d2051c7e50d8e) (w 0x28c20f8a351236 0xcc48389ff0736 0x21ac32289010222 0x19fc075888f0582))) (q (q (w 0x20c14e88cf052a 0xdc03781310a1a 0x3da017c02f020a 0x1e8430084ef034e) (w 0x197c44785b70962 0x17d40418039053a 0xbc037807701d6 0xbe00a8105006e)) (q (w 0xde1068967071d 0x28e484805f020d 0x1c6c051806b0e75 0x52051c03b000e) (w 0x28c1cd802b0b8a 0x184c03b82c110d6 0x1c6c087806f0106 0x28e01781a7000e))))) (q (q (q (q (w 0x17c0fd8a0b0531 0x1bec565834b0aee 0x1df44ff839b0132 0x194003871b02ca) (w 0x1c38d87871202 0xc3a04cc2c10c8a 0x16b415084ad08e6 0x134c154410581d6)) (q (w 0xe9c08281bd098e 0x171424585150a4a 0xab449187390f12 0x4163c681dd03aa) (w 0x20c3098037002a 0x1df404c807700de 0x1e443c380070e36 0xbe01780a3034e))) (q (q (w 0xddc247887702ad 0x45a01bc0071762 0x2a7204cc2c10c56 0x2a7406e874714be) (w 0x199a051c46d0c42 0x195206ec14d00d2 0x2de43758a5f00d2 0x92422f80a301ba)) (q (w 0xc4402e88a280d3 0x2404111803300d2 0x1a601782c10c56 0xbf432a800f0fdd) (w 0x21dc23e8a5f13e2 0x127c503848f0b5e 0x20c5768bc303b6 0x17d404c805b00d2)))) (q (q (q (w 0xdc16080eb10d6 0x23439f400f805e 0x69c00740378caa 0x24040b98996801f) (w 0x1e6c46d805a80d3 0xda046c0eb0bea 0x2b2c08f887706e6 0x40401f80ed091e)) (q (w 0x3ac2fa82c10c8a 0x241c0344037811a 0x3e017800f1202 0x1cb43988b790065) (w 0x28e160862b0e46 0x15ac076c8951501 0xe426880830aca 0x17d43cb87cb054a))) (q (q (w 0x41e14e88cf01d6 0x18ac3d08b790f49 0x5640a341178582 0xb04315849f07ee) (w 0x91403180dc823f 0x45c01c8083023e 0x1c0518033020e 0xbc07585f500ee)) (q (w 0x42c041400f801e 0x3e0d3800e81bb 0x8e2083c9f1047d 0x2de4377410b93e2) (w 0x18e4315836b07de 0x3c00a41178582 0xcc5bc878c801f 0x1e443c182c10c56))))))) (q (q (q (q (q (q (w 0x13fa08fc00f005e 0x1c38d88b302ca 0x1e1208fc00f023e 0x1dc45de86bd0956) (w 0x18ac3c1878d01e2 0xddc24788770582 0x3c08f81a70eee 0x684050400f805e)) (q (w 0x1c244813d0202 0x1ada017c3b10076 0xbc2478079010e 0x3c00382c110d6) (w 0x7d2017c0070e62 0x21e0cf81a11066 0x1bcc24a810d0065 0x3c003871d010e))) (q (q (w 0xbe01780070e4e 0x1afc20287990621 0x1bc12e40878f4a 0x632050c02f1202) (w 0x117c06540218042 0xb0443580210066 0x3c0ca819b0332 0x1592010c02f0142)) (q (w 0x123c2c5856b0186 0x1cc40d186b700f2 0xa7446782c110d6 0x184060402f800e) (w 0xeac419810100c3 0xcc03d845f03fe 0x1c74152802f0da6 0x8400382c110d6)))) (q (q (q (w 0x2dd4030402f801e 0x1c38e81a30342 0x1bcc0cf81f480c3 0x1c9c03088330712) (w 0x3c0108007005e 0x2cbc2a185c6805f 0x13440378083145a 0xa7432f80eb111e)) (q (w 0xc42030c2ad1246 0x9e2037c47d1062 0x1594574856b126e 0xa9403784d100c2) (w 0x66c0cc8077010e 0xa74467800f005e 0x1c05180218042 0x1c3413385c8805f))) (q (q (w 0x1ba030c7110d6a 0xcc54e8ae916f2 0x228c18882c10c56 0xbc00781990336) (w 0x860d380150042 0xe7a017c8950215 0x4fc204406f95b6 0x1ee15289d880f3)) (q (w 0x76c02d8a33073d 0x28612481e4810f 0x20a060c2210105 0x924039406d80da) (w 0x30e142808280e7 0xa5a065c2490455 0x174041410b8492 0x43612a808280bb))))) (q (q (q (q (w 0x20a08fc24913fd 0x29a404141319452 0x4fe53d8082827b 0x20a00fc01f0105) (w 0x92412e414795ba 0x4461248110829b 0x20ea0abc8950105 0x924020415d8492)) (q (w 0x5960b280828083 0x20a013c0270105 0x18c041405380a6 0x56e124815a80c7) (w 0x20a0b3c21f0105 0x2dfc041417382f6 0x5ee31d808282f3 0x20a0bfc41b0105))) (q (q (w 0x134041418d89ea 0x6562758082809b 0x3ea083c1070105 0x3b404140fb8492) (w 0x49e093808281db 0x20a0bbc1770105 0x2eac041402f805e 0xb7c23386d28107)) (q (w 0x1c7451d80e500de 0x54003872d03b6 0x8407585f5008e 0x5da023c1a7000e) (w 0x1be0b780c50d62 0x1952017c02f09c9 0x3960288a5f00ae 0x11d40b684bf05b1)))) (q (q (q (w 0x47c20f839b006e 0xab43538071011a 0x19408780151202 0x11c010836902de) (w 0x1e9436c8796806f 0x54480805b023e 0xb0431580eb0bea 0xdc0b781a703b6)) (q (w 0x1baa02dc02106d2 0x2d34072870d0306 0x5bc02880c500b6 0x5a2062c0470042) (w 0x5bc0418aeb020e 0x1340178369139a 0xbe0d388a302de 0x13607585f5010d))) (q (q (w 0x18617e890f00c1 0x13436484e5030e 0x5bc062802f002a 0xb0431580eb111e) (w 0xbe01081a7006e 0x1a60b7806300d1 0x258c47789f10015 0x1e400a400b82de)) (q (w 0x1e843f28b4d1692 0x1f8c5de800b00b6 0x1a41b482ad02de 0x840238037005e) (w 0x139425480608017 0x23402688b50f42 0xbc034800b002a 0x3ac156888f0d4e)))))) (q (q (q (q (q (w 0xda40b781a7006e 0x1fba005c0470042 0x55c07682a50102 0x20c06e80f1002a) (w 0x18ac0b5829d119e 0x1dc1b482c101ba 0x840b7804700e2 0xe43d0402f8016)) (q (w 0xde07585f507a6 0x1e5c0ed805f01ed 0x5401c80370f42 0x3ac2fa888f034e) (w 0x11c0058077005e 0x2e010816f06d2 0x10d40b880630e7d 0x66c0df86bc8043))) (q (q (w 0x3bc00781990db6 0xa5432680070e36 0x16fc29a40078016 0x3e57d86c08017) (w 0x10d40c680db0e85 0x1c7c25c87ac805f 0xde00380eb107e 0xb3411982bb05e1)) (q (w 0x4a41c281eb09b2 0x1e5400a890115c2 0x17d400387b10e82 0x121201cc0d301d6) (w 0x106400a80b301d2 0x9040ba839b097e 0xe45c38845101a 0xda4214845701a6)))) (q (q (q (w 0x1ee4160862b006e 0xde003871f0f6a 0x3ac41f84b90e39 0x256429685048073) (w 0x1c2078039054a 0x4a023c0eb0bea 0x12e400940398072 0x202429684a6809b)) (q (w 0x2c6c19085a30cf6 0x1ca439881210796 0xb8401c804d0e2a 0x1434009804705ca) (w 0x1c0fb85fd006e 0x3ac41f82950cfe 0x3438e4047802a 0x32030c00700b7))) (q (q (w 0x2de43914069800e 0x1a4396873100ef 0xb0431580370026 0x1da023c015008e) (w 0xda401b81810a5a 0x11fc160862b0852 0xde00380471716 0x1c4023cb790f55)) (q (w 0x18ac00387b50f72 0x1c401b40698582 0xb04315816a80ef 0x9cc0c281948103) (w 0x3ac2fa840f15c2 0x265a041c2c10c56 0x64425e816d014a 0x1d1c21e8654810f))))) (q (q (q (q (w 0x10d404380db027e 0x5840908b1a810f 0x23607585ad0f8e 0x296160862b16f1) (w 0x294235812101c5 0x1434043808d048e 0xa5433f890100c6 0xa7432f80eb0b5a)) (q (w 0x23600a80130106 0x23437581170dc1 0x4c00a808305ce 0x51421a86668107) (w 0x18c00380810106 0x4c03480770026 0x1743604069806e 0x2060bc8145010e))) (q (q (w 0x1dc040805d16f9 0x4c4808063000e 0x1c7a01bc069006e 0x1722034c0070972) (w 0x1de075888f04ca 0x62c03b80430e61 0x24040a6801300d2 0x10e01b80eb107e)) (q (w 0x35424e86910ad9 0x46c23a8433057a 0x28d416b82dd0b7e 0xa940ed8079083e) (w 0x1e543a087b50f5e 0x3ac2fa82ad000e 0xa7446782c10c8a 0x2061cf87a080d3)))) (q (q (q (w 0xc842e4875309a9 0x1f415d8081054a 0x182c132892f0386 0x233c075888f052a) (w 0x46c24e4081853a 0x16fc05f80790022 0x2f0c3f486671476 0x2043ad81450f4a)) (q (w 0x158c08f839b00d2 0x24040a6801300ca 0x17d444782ad0a1a 0x5414e88cf01d6) (w 0x4a008c0370086 0x76c24f82dd02b2 0x1ee43d58573054a 0x17d400387950f6a))) (q (q (w 0x10e160862b01d6 0x1e627084db0ac9 0x13743f68aa70f8d 0xa7432f80130102) (w 0x35424e40838086 0x2fc22380130b7e 0x2f0c1de8a3b05ba 0x1d6c3fa87ff0f4a)) (q (w 0x17d444780430106 0x1434008801501d6 0x74c26a4011806e 0xa941908a3b063e) (w 0x52c1cf87a10ea6 0x81426a404384ca 0x1d4c15280838612 0xb9417080770f42))))))))) (q (q (q (q (q (q (q (q (w 0x182c2868043066a 0x3ac2d685f5052a 0x1a414e88cf0ac6 0xda4483811f0736) (w 0xdc480814d0022 0x2f0c0058a3a810f 0x21c3ad800b8f4a 0x158c08f839b00d2)) (q (w 0x17d4480814d120e 0xdc14e88cf01d6 0x1a600a801106d2 0x1c3da80470f71) (w 0x20a023c2c10c56 0x10c19a82e505c2 0x1e843a987ed054a 0x2a03bc50d00ee))) (q (q (w 0x11c03b875b0fea 0x16b42fa82950c16 0xdc14e88cf01d6 0x54034801106d2) (w 0x8141cf84d48017 0xb941708309035e 0x1e41328043066a 0x17435f4011854a)) (q (w 0xde0038795031e 0x1ee2021c0bd1271 0xb04315836916f2 0x1a61ee80f4808f) (w 0xf74005803d05fd 0xe342b883de807b 0x24341488baf17d2 0x2c48083af0a56)))) (q (q (q (w 0xc840eb85a280ef 0xb9c23d82eb1476 0x17d414a860b0546 0xa74467807901d6) (w 0x2bec32a4083854a 0x10aa043c191086a 0x2c480803d00ee 0xf407d800a807b)) (q (w 0x1e8444587968017 0x1de038871e807b 0xbe0318191005d 0xc7c0f481ad03c1) (w 0xb542078a3b0642 0x233c03c80eb0bea 0xcea046c2a5053a 0x24e40808387066e))) (q (q (w 0x33451d8079035a 0xa2c2fa88cf017a 0xa941b480eb053a 0x1c02d8794814b) (w 0x1c01b850280b7 0x1c2658076806f 0x2ce1ae831c80ef 0x11244d4854709e1)) (q (w 0x12841bb82790de6 0x1cc432f89d9091e 0xa7446788bf0ad2 0xe415284cb0e5a) (w 0x1de009800b00ee 0x4c03b84cb0145 0x21ec00d821080ef 0x2c00387b50f6e))))) (q (q (q (q (w 0x3ac41f804c8037 0x1342ef8012809b 0x233c01c82a500ee 0x276201cc00b053a) (w 0xa9458e8b9f01d2 0x2e745c5803709a2 0x233c003803906d2 0x26201cc00b053a)) (q (w 0x276203bc03900e2 0x15cc43d8377091e 0x1ea04cc29d119e 0x4a03dc29d119e) (w 0x200c3e687fd16f2 0x2b82051c2c10c56 0x4c203844b057a 0xf041c083ff0d2e))) (q (q (w 0x10bc247837704f2 0x17d42b4856500f6 0x1e4156892301d6 0x1ee14e88cf054a) (w 0x1bac364819701c9 0x1f2c07182e704e6 0x6cc26887ff011a 0x264051829500f6)) (q (w 0x1c400582a5000e 0x103203dc03900ee 0x139a04cc29d119e 0x77c04a826b063e) (w 0x2b8420782d5035a 0x1e407585f51476 0x70c14e88cf054a 0x1a0a051c2950c16)))) (q (q (q (w 0x18c0c8843515f6 0x20c1a186ed0e1e 0x200c3e687fd0fce 0x233c15280790eae) (w 0x233c1d14083853a 0xffc34b40c5853a 0xb84009840708ba 0x281c11389ad0146)) (q (w 0x159421780c500aa 0xa5432684d10ad2 0xa9403c82ad1246 0xd7a02ac29d119e) (w 0x13141fe808b0922 0x1f9417083f7140e 0x23410b87cb01c6 0xa5432680550ea6))) (q (q (w 0xa7446782a500f2 0x5443ff40558106 0xab4491865f0eb6 0xa7446782a500f2) (w 0x1ec04c808300aa 0xe4005800700e2 0x5e202ac077054a 0x7f203bc16f1232)) (q (w 0x18ac1d1805d1146 0xa9414e88cf0582 0x15401b807100ee 0xe600580070072) (w 0xa0202ac1cd0ffd 0x1c3d0879503b6 0xe400580eb111e 0x171c2a18a2c80ef)))))) (q (q (q (q (q (w 0x1ee43db887b0982 0x204401407b8f6a 0x1ec46782a500f2 0xab4491803900ee) (w 0x3ac447829d0cbe 0x28ea040c0070016 0xb3c0ed85c70666 0x2c1446d4083854a)) (q (w 0x6f40ec852109a6 0x1f40e1824d07d6 0x20c3ff88b904ca 0xb3c179831f0642) (w 0x1ec040820d0992 0x1c03b82a500f2 0x223c14a867f0c16 0x233c32f80eb0bea))) (q (q (w 0x2c1568923053a 0x1ec3ca40778072 0x197c075888f000e 0x2c1568923053a) (w 0xae41b6407b8072 0x93422782350ad2 0x180427e80d5019a 0x1e8c3d2811303b6)) (q (w 0x1e743d085b70962 0x233c32f80eb111e 0x1ec01c800b053a 0x182c00888028103) (w 0x3ac2d685f5052a 0xe4005829d119e 0x1dc1b4808100f6 0x40402185568023)))) (q (q (q (w 0x83426480830a0e 0x1dc1b480810022 0xe407585f5111e 0x3c5be401180f6) (w 0x3e02e816f02f2 0x109a01cc1af05e5 0x2e240aa843b015e 0x4400a40438942)) (q (w 0x82419383088023 0x1eac5918ba280ef 0x10d40388101026a 0x4f203dc02f02da) (w 0x19143db807b01b6 0x1ee003800b0582 0x2060e8825902f5 0x16dc0c788e90079))) (q (q (w 0xf60058369014a 0x123c070897d0f3d 0x1164188827907e2 0x44073800700ce) (w 0x22c02d80148117 0x22e14f832c80b7 0x7440f182d703ce 0x96411b817b003e)) (q (w 0x39c00582d5081e 0x1c3ca879d0e7a 0x5407585f50022 0x16c01086dd05ce) (w 0x860a080070f2a 0x1184138808f0025 0x40c1e08403092e 0x1afc261831104f2))))) (q (q (q (q (w 0x184033852d08b2 0x1e8c3ce873d0b6e 0x4400387950016 0x3ac41f80210dfa) (w 0x16e38e82ad1246 0xdfc030c9af0a01 0x78c2498abb03ce 0x9640bd801f03a2)) (q (w 0xb54207832b0652 0x1e7439e80e70a7e 0x1e8400387950f46 0x2c00a829d0cbe) (w 0x9a435f401f8022 0x3fc195805d1636 0x542db805b003e 0x1e8414e865f119e))) (q (q (w 0x1e7439e853f0016 0x1bf400880070f2a 0x97c045401f8042 0xb5420782d7046e) (w 0x19e2010c0eb0bea 0x12da02dc20704b6 0xb5420780210652 0x4429f85b701fe)) (q (w 0x197c0ed879d0e7a 0x223c02d829d119e 0x1c3ca87a101d6 0x7c00a800b0f46) (w 0x2b841c88012803f 0x472045c007005e 0xb34239809b012e 0x16f42e6820906a2)))) (q (q (q (w 0xba420386910d2a 0xbc36f808b05c6 0x1e407585f50282 0x39c1ac87b70e82) (w 0x2c003887b0ad2 0x4414e88cf054a 0xacc24e823c805f 0x2fa43d58a67044e)) (q (w 0x77c04a817b00e2 0x39c51d8ae103a2 0xab449180eb0bea 0x1c00587b70e82) (w 0xa7446782a50ad2 0x1dc2e6408b8022 0xaf41e484070d2a 0xd6401786ff0116))) (q (q (w 0x6d43da887b0036 0x2c00387410f6e 0x197c07585ad01ce 0xa7446782a500f2) (w 0xd6200dc011003e 0xbe00880e7009a 0x103a03bc28901fd 0x39c0058a3b0102)) (q (w 0x20600880eb0bea 0x1f341fc89cd0025 0x1ff402e86cb00e2 0x22e160862b0016) (w 0x16b4268830300ed 0xab4491865f01d6 0xa7446782a500f2 0x18c043407785ca))))))) (q (q (q (q (q (q (w 0x1f6406a82dc810f 0x5ec2cf81d1093a 0xc2c12c82690212 0x1c3445c89a9123e) (w 0x1bac02e86c9010e 0x39c29f800b00ee 0x1e407585ad0bea 0x4414e88cf054a)) (q (w 0x20417282e705c2 0xd0409d82dc8103 0x2040d6882b0ea6 0xa9400d802f0116) (w 0xa7446780eb0bea 0x1ed200dc015003e 0xeea017c7b70526 0x454521805f06b6))) (q (q (w 0x134c1ac87e500a2 0x92c3b482cd060a 0x764364870d063e 0xb5420781ad03b6) (w 0x39c51d83e1084a 0x20fc44782950c16 0xa9403c80eb0bea 0x6c017829d119e)) (q (w 0x1c005801f0022 0x1274199830a8103 0x4c06a85bf073e 0x20c16e8757017e) (w 0x16b42fa888f03b6 0x233c152807901d6 0xccc42a4083853a 0x20404187fd059e)))) (q (q (q (w 0x2c00382a5005e 0x6c00f80eb111e 0x8ec184401b802a 0x1a542e682090916) (w 0x21ec15e84070792 0x1d043db81b50f6a 0x1e432f80eb0b5a 0x3fa00fc29d119e)) (q (w 0x16dc3d0803d00b6 0x1e743ca80370a06 0x4429f80070e7a 0x3ac447800b0092) (w 0x6c14e88cf0cbe 0x2c017807a806f 0x1c145814302de 0xdc152895906b2))) (q (q (w 0x6c1b480eb0bea 0x3a017c01101ce 0x25641ac802f007a 0x17d400880e7000e) (w 0xda414e865f01d6 0xbe01b82a50036 0x3c0d780771715 0x7c19a82cf0612)) (q (w 0x16b401b82a5005e 0x4429f800701d6 0x5400d800b0092 0x462378be68017) (w 0x1af200dc00b02c9 0x1464290815f0a5a 0x58a00fc7910762 0x16ac33f801f0b0e))))) (q (q (q (q (w 0x1dfc38d85ef052a 0x6c480800b000e 0x26b41308460803f 0x58c27180d103f2) (w 0x82c1bc852d04ae 0x1df43c284110166 0x2c3c787890e72 0x248c160886b0b56)) (q (w 0x7c00585c5055a 0x594005871b04f6 0x2c07780150016 0xbe00580ee803f) (w 0x5400580d7009d 0x7e00f803787ba 0x1c6c07784450ef9 0x1c3bf879104ca))) (q (q (w 0xf601b801f0016 0x2f9a03bc00b0ef9 0x19408f839b05a6 0x99416086450066) (w 0x1c3bf87910f0e 0x53401e80770016 0x1e1a03cc901003e 0x1bec082839b1486)) (q (w 0x9944d4838f0056 0x1e442e286130f1e 0xf400580070efe 0x5403b8079003e) (w 0x7e00580ef006e 0x1c3bf800d0e35 0x3600a801f0016 0x3201bc39b1375)))) (q (q (q (w 0xf2c298403d8036 0x117415d81f30642 0x24bc05d829508b6 0x99401980b900fa) (w 0x1ce43c487910eee 0x2c003877f0efa 0x102201ec01f007a 0xf203bc7af1646)) (q (w 0xd6201ec00b01de 0x3bc0064079882a 0x6e00d800d8016 0x1baa03dc1110079) (w 0x1f637086b30956 0x1b8437281c70dd5 0x1af40c880b08103 0x3439b80330956))) (q (q (w 0x1e0c16586290f1a 0x2c6a041c00b003e 0xc0c28a83c50846 0x17143c78613145a) (w 0x1b6c17682eb0222 0xb2c30586710106 0xbc29f8901052a 0x1ce43be80070efe)) (q (w 0x6c005803d0f12 0x3602b800c8107 0x123c25589ab067d 0xb2c1bb888f0c52) (w 0x98c1fc803301d6 0x1dfc017800d0d7a 0x1e0c01e877d000e 0x20c00d800b003e)))))) (q (q (q (q (q (w 0x144446984f0801b 0x1ec2e2878f0c26 0x240401e878506d6 0x19c4330878d0f06) (w 0xc8c58d82590596 0x1dfc077801f0efa 0x3437d800b000e 0x1e00a800b0036)) (q (w 0x12041aa400b8602 0x3618c83150152 0x147a00dc031000d 0x1c0608901001a) (w 0x7e50f8a80801b 0x49a017c773000d 0xc64003403182fa 0x1e3c265872e8067))) (q (q (w 0x138a01ec6150026 0x1224247852d0972 0x20fc1c5814e80f7 0x1ea041c01301d6) (w 0x1934041839b0a16 0x4c075883f052a 0x123c014407b8c2a 0xe2c1cd89bb0a5a)) (q (w 0x80c01e807b0e5a 0x6c44d861506c6 0x14ea014c007001a 0x1c05b87ff049e) (w 0x1ee1558006807b 0x1a043c21d000d 0x4e4003408b8182 0x23e0968006811b)))) (q (q (q (w 0x1a04bc137000d 0x48c00340998266 0x29609780068147 0x1a054c315000d) (w 0xc5c00340af8636 0x27604e80068163 0x1a059c21b000d 0x1a8c00340b7914a)) (q (w 0x2ee35c80068173 0x1a05fc98d000d 0x4c400340c1942a 0x3365368006818b) (w 0x1a068c8e1000d 0x51c00340d59036 0x38e44d800681c3 0x1a072c1b9000d))) (q (q (w 0x115400340e99706 0x3c65cb800681db 0x1a07ac97f000d 0x3cc00340f7939e) (w 0x106020800681e7 0x1a013c027000d 0xad400340fb8626 0x41620b80068207)) (q (w 0x1a083c76b000d 0x14bc00341098256 0x44647b8006821f 0x1a089c2c7000d) (w 0x2bdc003405380a6 0x45e0b38006822b 0x104a08dc173000d 0x5fc003411d8016))))) (q (q (q (q (w 0xd60058034800f 0x1f6a005c00b0041 0x1cbc3e687fd0292 0x3416586291006) (w 0xb8420740218052 0x1e0c3a28545037a 0x281c1bb83ff0f56 0x3e4247845d08b6)) (q (w 0xdec0f380131376 0x148c292839b1046 0x122c015852109be 0x80c14a864d09a2) (w 0x123c01b808281f3 0x193407c87cb140e 0x274101801b052a 0xde01483630042))) (q (q (w 0x1cb450389ef0915 0xa5432680370e46 0xa601080290406 0x1cc400989850079) (w 0x80c075883f0f22 0x162010c0210052 0x18545c5838b0736 0x3410180210092)) (q (w 0x208c07b40218036 0x1e0a014c411020a 0x20fc34985570292 0xbdc165862901d6) (w 0x2542e28568806f 0x4a01ec0c90126 0xa40198101006e 0x1e4201bc02f0c2a)))) (q (q (q (w 0x3ac41f80370046 0xbc30a80330202 0x123c4be80f68047 0x1cc43918a07006f) (w 0xbc30a80290046 0x6c01082950c9a 0x9a010c015001a 0x2aa011c0211202)) (q (w 0x21e40338961021a 0x9e0108033034e 0x23401d806d036d 0x1fc04f4029804e) (w 0x30c08d835900ce 0x9c080802901c2 0x9e01080150026 0x14b4013806f0851))) (q (q (w 0x235c05680b0804f 0x9c014c0c5086e 0x9fc1ac402f8046 0x4c08d802f0202) (w 0xa2010c0270042 0x840378615011e 0x1e0a010c023004e 0x8e3c68787171e)) (q (w 0x44c060801f0151 0x19145f389de803f 0x9e00982c105ee 0x40401380110e4d) (w 0x22c28f839b01e6 0x2c2008c0131202 0x1e1c31680278536 0x233c00984cb0f1e)))))))) (q (q (q (q (q (q (w 0x9c2ef4029853a 0x233c009818b0052 0xdb2014c011053a 0x22fc20f84091236) (w 0xa408081250e4e 0x5400980110316 0x47438f40118042 0x14b45c34007800e)) (q (w 0x6045c58429008e 0x1e00880070062 0x13c00a804d013d 0x1c08d83dd06b2) (w 0x160c05c80f68053 0x5bc06e8428805f 0xa6003852d0052 0x34c31c81c70029))) (q (q (w 0x10a45c380530582 0x3bc06e8b8b173e 0xa4008816f06d2 0x1022003c021000e) (w 0x12542594011892a 0xa606d81168043 0x1c0a007c01b001d 0x1a008c7c50022)) (q (w 0x2b4088403180e2 0x18c08b88d7000e 0x3400380970066 0x3600384350062) (w 0x7f42b58aef1145 0x1ec1d183cd06f6 0x27408b80b10536 0x1164019800700ba)))) (q (q (q (w 0x18ac00981910886 0x3cc14e88cf0582 0x1740b6800d00e2 0x117c0634031800e) (w 0xc402e807c8077 0x1c401d82c10c56 0xc60038013001a 0x28940408029015d)) (q (w 0x18e40318031017a 0x34038803b0582 0x10d400a80070026 0x1c1c01f4029800e) (w 0x2640518101016e 0xdc1bb4031814a 0x10d401840379146 0x3401482c10c8a))) (q (q (w 0x3c00a80070026 0xc44324007800e 0x3e011878e801b 0x1852011c2030065) (w 0x12ec0034029811e 0x95c01a8162808f 0x1c7c026877e806b 0x5c07540498036)) (q (w 0x894165887d0072 0xa5433f804904ca 0x8c33c4017800e 0x99400b872d0e36) (w 0x1c165887d0092 0xe642d58034802f 0x1ffc3c887310eb6 0x143400d8017000e))))) (q (q (q (q (w 0x33c19482348073 0x8b416a825f007a 0x16c07f800b081e 0x23ac43e86610096) (w 0x15440181f70596 0x1ffc5e187b90072 0x1d6c3fa87310f22 0x2e00d8007002e)) (q (w 0x5e14f82e105ad 0xa6c057820307d1 0x21c41b480d305ba 0xe65c581db053a) (w 0xe438f80230499 0x76c165887d08fe 0x1c0778b8b0073 0x2dea024c01b0016))) (q (q (w 0x10e0b786150086 0x97c12184dd0469 0xe7c01a803d019e 0x233c16085ab04ae) (w 0x6bc14e8871002e 0xb4412c8bae80a7 0x80c17f8291008e 0x37c295842b06b2)) (q (w 0x1c034810f121a 0x3641388662808f 0x12c0f38257041e 0x21ec0ed80e714ce) (w 0x1ed43bf87410f6e 0xb2c330853f0e3e 0x76c02983e880ab 0x1f2c0d283ac80a7)))) (q (q (q (w 0x1fbc22686c911e6 0x39c02987530fda 0x12741ca405381d6 0x122c01581dd078a) (w 0xae165887d04a6 0xd0406c836f04d9 0x97c12d802b0496 0xeb416880910136)) (q (w 0x17143c7804f024a 0x14c39c878d01ae 0xae16586610a7e 0x15401580a70e35) (w 0x240400381a7008e 0x62401a402b8092 0xb2c43e82c10b56 0x83c0008816806b))) (q (q (w 0xfa401e80cf03e2 0xa744678257073e 0xb2c33081db09e6 0x21f40c4803509a2) (w 0x81c03040018596 0xd61cf83e903e2 0x7bc11887b104e9 0x1d41cf83e90672)) (q (w 0xe7c12c834d0852 0xa7c16f816f0a7e 0x76c16d82dd0362 0x21c41b480ef01a6) (w 0x2e2a023c007053a 0x12402380538036 0x43c1ac40478056 0xd202cc90100ab)))))) (q (q (q (w 0xdfc00d871f002e 0x1643978b2f0682 0xb2c14e866110e2 0x1c54394872d03b6) (w 0x1c01580ef008e 0x21ba015c0490a7e 0xe6c5d783f104b2 0xa44101837b178e)) (q (w 0x243429582ff10c2 0x942023c10f000e 0xb141ef404984ca 0x166005802b0162) (w 0x1cb202dc0d1068d 0x41ac404d809a 0x13429f81c9000e 0x602c800b0056))) (q (w 0x83c103803d098d 0x21f40ce825104ae 0xacc14e88cf0596 0x1e3c38d878d0f12) (w 0x17 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,711653411237847072),(3,46),(5,579410648108584601562347069472),(6,856720399509414901175706239091),(7,109416420733248412563456042),(8,65894057930180427984257050),(9,86),(10,114),(11,11437499275394888933414),(13,193),(15,16108044458),(16,12765628834200219263002),(17,1261611),(18,14161445043),(19,1261619),(20,986393882114875425),(21,98966650962035),(22,132505983500321),(23,127557845844138),(24,104580126893239122873180247),(25,1392794),(26,18611362418814954728846699785018007586),(27,1080977171676266528),(28,594269253126188772415339094049),(29,981897976182661145),(30,13651644520081872052243),(31,12765664863547799822362),(32,128654807236655),(33,986393882114867233),(35,8892389113699948396724),(36,1360149214235320358),(37,3154460710),(39,16175005774),(41,10604036129),(42,1085496717980450846),(44,1058432784186368032),(45,106115020226714),(57,927820697337643055),(59,65893541421346364116697114),(60,1085454382152163358),(61,12148170899),(67,15772000427),(75,14698143899),(76,10671579275),(77,58830448975883),(80,11208278063),(81,10671595675),(82,10671579283),(87,11946770586),(88,1458330),(89,11611234443),(90,105563586494497),(91,87421577379930),(93,1728659),(95,87421577379894),(101,1053936882281431087),(102,864778550032515136),(106,1237139),(113,1794205),(114,84672194363526),(115,16174653495),(116,87421443268753),(117,432),(118,87421577379868),(119,442401),(120,1080951332146298992),(122,1515690),(123,1474730),(125,128657558978707),(126,16108044469),(129,15771844747),(131,120410617757855),(132,8117432170432009691169),(133,7084346956007787855919),(138,10738720925),(140,6937123884340047380452213776637977),(146,2147737626),(162,131952066846832),(169,1085496717510836369),(173,11142698190821445197862),(174,128654404575279),(177,157232310509594),(206,3221610538),(210,3691241495),(211,1974465),(212,1053962173398122560),(221,124804368777350),(231,50033148305437),(246,986400482003247251),(299,2147737622),(316,6174736416),(327,106394327545113238296772640),(334,420),(342,416),(343,12081062034),(352,428),(357,424),(379,17594266632214),(383,132506923401294),(416,517972787932479526),(426,14765416594),(427,129757070581915),(434,120410617741466),(436,704545),(445,98967590625448),(456,864774697177841687),(457,1823976541990764550),(462,132506923516110),(463,56628540211247),(465,13651644576718465384498),(469,8080367507011749019670),(471,1085496717980950733),(483,1085495068377948360),(487,50032946708506),(488,16175161520),(489,34760565381070958293868591),(502,50583642456090),(509,132506923425997),(516,517964540790104090),(517,1085487371528036553),(532,105563720646689),(533,1085496717980942542),(545,8043708243432174190624),(561,7018253522754801600073995938955290),(562,30226429398166602210934808),(601,12765628834750780792858),(611,255045873156951779398740230154),(669,120410080493714),(725,3514655),(738,128650578780214),(762,3547447),(772,80273610948709),(778,105563720744993),(796,3514711),(802,3514715),(815,3449191),(816,3481959),(833,1053922586415644778),(864,105563586428961),(899,8043483057952845250653),(931,927821796849270862),(933,1080969473349263407),(948,122105197422654854925770786),(1041,1933493),(1057,1080983767806247005),(1072,132506923581642),(1077,3514721),(1086,3481903),(1095,3547439),(1107,129207314784410),(1127,3449203),(1133,119852807610407),(1151,14765433011),(1152,227),(1154,8892393606303452627088),(1158,132506923581610),(1169,3416427),(1173,35737819283481),(1235,130305953980587),(1237,16175161564),(1283,1585329197416046624),(1298,98416425255046),(1320,12617969311018801094687),(1363,108202698242195238399959087),(1425,981890282352779328),(1431,108203104088588605979025455),(1487,981890282486972449),(1503,79167991635984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2524997 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xe4c263801909ed 0x95c0b1803d0136 0xb2c33082c10b56 0x96c3b4829d119e) (w 0x2c12c805b0efe 0x1e3438d85c50f1e 0x16400087390f12 0x601582b3000e)) (q (w 0x2bc16481090195 0xb44d588ff0b16 0xac0e480070036 0xe4003400b8002) (w 0x14c00d800b01de 0x9640ce40018002 0x1c486820307a2 0x69417b400b9202))) (q (q (w 0xae00080198202 0x10ac295835710c1 0x12402a8730805b 0x6c38f82cb10fa) (w 0x1c015872d03b6 0x404092402b9202 0xac01cc0010e36 0x94413280348057)) (q (w 0x3ac2fa888f002e 0xa7432f8b2f06fe 0x7a00bc1db0682 0x80c00b871f034e) (w 0x1ca439781db0096 0x400c872d0e2a 0x5e01c802b000e 0x6c00b80290085)))) (q (q (q (w 0x40425f803e8033 0x18e4077800114a2 0xda420f82c10c8a 0x5c00c8b9f002e) (w 0xe7c07740018036 0x1c398871f04ca 0x66000872d002e 0x6400080790c29)) (q (w 0x600d80170852 0x281a00bc05101c9 0x45200cc7ab1646 0xabc058401f8326) (w 0x3b2015c0050053 0xd605b80cd039e 0x9940ce820301ed 0x5c0a280fb0032))) (q (q (w 0x7c160886b000e 0xc200bc02b0002 0x5c04b802b80ae 0x5e16086450002) (w 0x802018c073000d 0xdec2c485090aee 0x41c07b8087134e 0x2c403d80b1004a)) (q (w 0x3540b680850112 0x1c05080e503da 0x9645380010206 0x14ec4d388230051) (w 0x9601280050066 0xa6000805701c9 0x99401982030339 0xa40a280190073))))) (q (q (q (q (w 0x40c01282c110d6 0x66000801f000e 0x5e00980fd002d 0x7e16086450055) (w 0x400b8019012e 0x80c01b40178026 0x1c00b874b033a 0xabc0e480ca802f)) (q (w 0x57200cc0b10066 0x39401981030166 0xeac08c4025800e 0xe4436f82db08be) (w 0x3ac2fa82c10c72 0x3a40ad40298efe 0x1ed43bf81db0052 0x4c01c80eb111e))) (q (q (w 0x40038025028a 0x5e00b800100d6 0x9e420e892b08c9 0xf3c13284010812) (w 0xd4304870707da 0x2fc05b80cd01e2 0x29405180990202 0x15c0004025812e)) (q (w 0x10140e7870c8053 0x1245df88db03b6 0x21ac14780eb111e 0x10243f4402b8582) (w 0xa401540359086 0x4c03b8035004a 0x40400080970146 0x39200bc007002e)))) (q (q (q (w 0x1b0405a805101d2 0x5bc0b6801d022a 0x9600b801d8002 0x25c051801f0d81) (w 0x4012801f86d2 0x3a40394017802e 0x7c00e40258012 0x394022853a803b)) (q (w 0xf4c365401f8066 0x67413186c30d92 0x6a4011800f801e 0x248c072810300a2) (w 0x1c00f8013055a 0x2894058401f8002 0x54a014c0090047 0x3ec014816d0112))) (q (q (w 0x5c00480310002 0xf4c3764009803e 0xe8c01d86db0dd6 0x9c009829d119e) (w 0x7c0128009073a 0x2600b8001000e 0x241408581c5008d 0x14ec1d7851700ae)) (q (w 0x140198087000e 0x400b89010012 0x6400b89010856 0x240028003000e) (w 0xf741fd82fe8013 0x8a00fc0170012 0x8e004800100ca 0xd940d58469009d)))))) (q (q (q (w 0x9600b83dd01c6 0x15d420583c70b15 0x941ee804f0af2 0x1940b680e50176) (w 0x24000805f0046 0x1400c4009802e 0x1c00f80090006 0xb425986828007)) (q (w 0x6ec38382c10c8a 0x26408080b70e8e 0x1604b80a50146 0x1eda004c00b002d) (w 0x2e3d587af08c6 0x1bec3c380210f1d 0x10243f240198f06 0xd5427c848f154e))) (q (q (w 0x116402080f5005e 0x197c00880570886 0x80c00c80e7053a 0x248c0098057001e) (w 0xb04322800b055a 0x5c00380050012 0x25c05280a30202 0x32002c0010006)) (q (w 0x1e04b80a50132 0x1914003806b0001 0x1400080030582 0xc00e80008007) (w 0x150036 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h31 h48 h55 h59 h61 h71 h91 h94 h95 h97 h112 h123 h124 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have good : Claims4 f s2524997 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z4155 u115 115) u121 121),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1021,(R u48 Z2028 48),Z3596⟩,⟨(R u71 Z382 71),Z1215,Z2311,Z3829⟩,⟨Z618,Z1447,(R Z2673 u60 60),Z3947⟩,⟨(R u48 Z787 48),(R u34 Z1810 34),(R u124 Z3113 124),(R Z4036 u91 91)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1064,Z2080,Z3661⟩,⟨(R u65 Z441 65),Z1242,(R u126 Z2365 126),Z3868⟩,⟨Z646,Z1502,Z2753,Z3967⟩,⟨Z817,Z1866,Z3327,(R Z4059 u115 115)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1109 82),(R u98 Z2158 98),Z3735⟩,⟨Z518,(R u82 Z1316 82),(R u48 Z2452 48),Z3903⟩,⟨Z671,(R Z1631 u31 31),Z2871,Z3987⟩,⟨(R u82 Z903 82),(R u34 Z1906 34),Z3462,(R Z4097 u121 121)⟩⟩,⟨⟨(R u71 Z336 71),Z1189,(R u48 Z2236 48),Z3789⟩,⟨(R (R Z564 u91 91) u107 107),Z1395,(R u34 (R u18 Z2561 18) 34),Z3928⟩,⟨(R Z747 u31 31),(R u98 Z1739 98),Z2922,(R Z4012 u121 121)⟩,⟨Z940,(R Z1979 u55 55),Z3538,Z4125⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1032,Z2040,Z3613⟩,⟨(R u71 Z387 71),Z1222,(R (R Z2326 u111 111) u125 125),Z3835⟩,⟨Z624,(R (R Z1469 u31 31) u61 61),(R u124 Z2693 124),Z3953⟩,⟨(R u48 Z793 48),(R u34 Z1815 34),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),(R Z4042 u91 91)⟩⟩,⟨⟨Z175,Z1071,(R (R Z2115 u97 97) u121 121),Z3684⟩,⟨(R u65 Z449 65),Z1254,(R u63 (R u48 Z2385 48) 63),Z3882⟩,⟨Z651,Z1512,(R Z2779 u62 62),Z3973⟩,⟨(R Z827 u112 112),Z1875,Z3335,Z4065⟩⟩,⟨⟨Z287,Z1129,Z2172,Z3749⟩,⟨Z524,(R u82 Z1334 82),(R u48 Z2458 48),(R Z3912 u115 115)⟩,⟨Z701,(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z2880 u55 55),(R Z3995 u107 107)⟩,⟨(R u82 Z910 82),(R u34 Z1917 34),Z3467,Z4107⟩⟩,⟨⟨(R u71 Z343 71),Z1196,(R u124 Z2269 124),Z3799⟩,⟨Z584,Z1402,(R u98 (R u82 Z2587 82) 98),Z3933⟩,⟨(R u71 Z752 71),Z1754,(R (R Z2938 u59 59) u61 61),Z4020⟩,⟨(R u18 Z971 18),(R u71 Z1988 71),Z3543,Z4129⟩⟩⟩,⟨⟨⟨Z88,Z1043,Z2047,Z3619⟩,⟨(R u1 Z417 1),Z1226,(R u48 Z2330 48),Z3842⟩,⟨Z631,Z1490,(R (R Z2722 u55 55) u61 61),Z3957⟩,⟨Z804,(R u98 Z1836 98),(R u63 Z3235 63),(R Z4046 u91 91)⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1077 18),(R u34 Z2128 34),Z3716⟩,⟨Z492,(R (R Z1287 u91 91) u121 121),(R u63 Z2394 63),Z3886⟩,⟨Z657,Z1606,(R u126 Z2787 126),Z3977⟩,⟨(R u18 (R u1 Z838 1) 18),Z1892,Z3359,Z4071⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z1154 u7 7) u31 31) u55 55),(R Z2191 u59 59),Z3761⟩,⟨Z530,Z1349,Z2499,Z3918⟩,⟨(R Z718 u94 94),(R u34 (R u1 Z1663 1) 34),Z2897,Z4003⟩,⟨Z917,(R u98 Z1937 98),Z3493,(R Z4111 u121 121)⟩⟩,⟨⟨(R u71 Z347 71),Z1201,Z2285,Z3806⟩,⟨Z606,(R Z1420 u60 60),(R (R Z2615 u55 55) u59 59),(R Z3937 u121 121)⟩,⟨Z778,Z1766,(R u126 (R u124 Z3004 124) 126),Z4026⟩,⟨(R u18 Z983 18),Z2011,Z3577,Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1053,Z2064,Z3635⟩,⟨(R u1 Z426 1),Z1231,(R u48 Z2344 48),Z3849⟩,⟨Z637,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2747 u119 119) u125 125),Z3963⟩,⟨Z809,Z1850,(R u63 (R u48 Z3274 48) 63),(R Z4054 u107 107)⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1089 18),(R u98 Z2151 98),Z3722⟩,⟨(R Z509 u66 66),(R u18 Z1297 18),(R u63 Z2401 63),Z3899⟩,⟨Z663,Z1623,Z2795,(R Z3983 u91 91)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1900 u97 97),Z3422,Z4075⟩⟩,⟨⟨(R u71 Z332 71),Z1182,Z2223,Z3765⟩,⟨Z534,(R (R Z1364 u31 31) u59 59),(R (R (R Z2538 u97 97) u115 115) u121 121),Z3922⟩,⟨(R Z722 u94 94),(R u34 (R Z1729 u2 2) 34),(R (R Z2907 u119 119) u128 128),Z4008⟩,⟨Z934,(R u98 Z1949 98),Z3517,(R (R Z4118 u107 107) u115 115)⟩⟩,⟨⟨(R Z378 u7 7),Z1211,(R Z2300 u61 61),Z3813⟩,⟨Z614,Z1437,Z2647,Z3943⟩,⟨Z782,Z1799,(R u124 (R u123 Z3105 123) 124),Z4030⟩,⟨(R u82 Z1000 82),(R u48 Z2020 48),Z3585,(R Z4147 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4158,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,(R u48 Z2029 48),Z3601⟩,⟨(R u71 Z383 71),Z1216,Z2320,Z3830⟩,⟨Z620,Z1452,(R u124 Z2690 124),Z3949⟩,⟨(R u48 Z790 48),(R u34 Z1811 34),(R (R u124 Z3123 124) u128 128),(R Z4038 u91 91)⟩⟩,⟨⟨(R u65 Z128 65),Z1065,Z2086,Z3680⟩,⟨(R u65 Z443 65),Z1247,(R u126 Z2374 126),Z3875⟩,⟨Z647,Z1503,Z2756,Z3969⟩,⟨Z820,Z1867,Z3328,Z4060⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1115 82),(R u98 Z2160 98),Z3737⟩,⟨Z519,(R u82 Z1322 82),(R u48 Z2453 48),Z3906⟩,⟨Z677,Z1649,Z2872,Z3988⟩,⟨(R u82 Z906 82),(R u34 Z1910 34),Z3463,(R Z4103 u107 107)⟩⟩,⟨⟨(R u71 Z340 71),Z1190,(R u48 Z2241 48),Z3793⟩,⟨Z565,Z1397,(R u98 (R u82 Z2577 82) 98),(R Z3929 u107 107)⟩,⟨(R (R Z748 u7 7) u31 31),(R u98 Z1742 98),(R (R Z2933 u59 59) u61 61),(R Z4017 u91 91)⟩,⟨(R (R Z967 u91 91) u115 115),(R (R Z1982 u7 7) u55 55),Z3539,Z4126⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1037,Z2041,Z3614⟩,⟨Z391,Z1223,(R Z2327 u125 125),Z3837⟩,⟨Z626,(R (R Z1470 u31 31) u61 61),(R Z2696 u115 115),Z3954⟩,⟨(R u48 Z795 48),(R u98 Z1826 98),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),(R Z4043 u91 91)⟩⟩,⟨⟨Z184,Z1072,(R (R (R Z2116 u97 97) u107 107) u121 121),Z3686⟩,⟨(R u65 Z450 65),Z1267,(R u63 (R u48 Z2388 48) 63),Z3883⟩,⟨Z652,Z1514,(R u126 Z2781 126),Z3974⟩,⟨(R Z829 u112 112),Z1880,Z3337,Z4067⟩⟩,⟨⟨Z288,Z1130,Z2174,Z3756⟩,⟨Z525,(R Z1337 u94 94),(R u48 Z2459 48),Z3913⟩,⟨Z702,(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2881 u55 55),(R Z3996 u107 107)⟩,⟨(R u82 Z912 82),(R u34 Z1922 34),Z3488,(R Z4108 u115 115)⟩⟩,⟨⟨(R u71 Z344 71),Z1197,(R (R Z2271 u107 107) u112 112),Z3800⟩,⟨Z588,Z1406,Z2597,(R Z3934 u115 115)⟩,⟨(R u71 Z761 71),Z1763,Z2965,Z4022⟩,⟨(R u18 Z972 18),(R u71 Z1991 71),Z3547,(R Z4130 u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1046,Z2053,Z3620⟩,⟨(R u1 Z420 1),Z1227,(R u48 Z2331 48),Z3843⟩,⟨Z632,(R (R Z1494 u94 94) u95 95),(R (R Z2724 u55 55) u61 61),(R Z3958 u121 121)⟩,⟨Z805,(R u98 Z1837 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R (R Z4047 u91 91) u121 121)⟩⟩,⟨⟨Z194,(R u18 Z1081 18),(R u34 Z2134 34),Z3718⟩,⟨Z497,Z1288,(R u63 Z2396 63),Z3895⟩,⟨Z658,Z1617,(R u126 Z2788 126),(R Z3978 u121 121)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1893,Z3392,Z4072⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z1155 u7 7) u31 31) u55 55),(R Z2193 u59 59),Z3762⟩,⟨Z531,Z1355,Z2511,Z3919⟩,⟨Z719,(R u34 (R u1 Z1666 1) 34),Z2898,(R Z4005 u115 115)⟩,⟨Z922,(R u98 Z1942 98),Z3495,(R Z4114 u107 107)⟩⟩,⟨⟨(R u71 Z349 71),Z1202,Z2294,Z3808⟩,⟨Z611,Z1432,(R (R Z2616 u55 55) u59 59),Z3940⟩,⟨Z779,(R (R Z1795 u97 97) u115 115),(R u124 (R u123 Z3099 123) 124),Z4027⟩,⟨(R u18 Z985 18),(R u48 Z2013 48),Z3578,Z4144⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1057,Z2067,Z3637⟩,⟨(R u65 Z434 65),Z1235,(R Z2354 u62 62),Z3854⟩,⟨Z638,(R (R Z1498 u94 94) u125 125),(R (R Z2748 u119 119) u125 125),(R Z3964 u91 91)⟩,⟨Z811,Z1852,Z3317,Z4055⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u18 Z1094 18),(R u98 Z2152 98),Z3726⟩,⟨(R Z510 u66 66),(R u18 Z1299 18),(R u63 Z2402 63),Z3900⟩,⟨Z664,(R Z1628 u31 31),(R u126 Z2799 126),(R Z3984 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1901 u97 97),Z3437,(R Z4076 u121 121)⟩⟩,⟨⟨(R u71 Z333 71),Z1184,(R u48 Z2224 48),Z3773⟩,⟨Z539,(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),(R Z3923 u91 91)⟩,⟨(R Z723 u94 94),(R u98 Z1735 98),(R (R Z2909 u119 119) u128 128),Z4009⟩,⟨Z935,(R u98 Z1950 98),Z3521,(R Z4119 u107 107)⟩⟩,⟨⟨Z379,Z1212,(R Z2302 u61 61),Z3817⟩,⟨Z615,(R u124 Z1438 124),Z2653,(R Z3944 u91 91)⟩,⟨Z783,(R u34 Z1800 34),(R u124 (R u123 Z3106 123) 124),(R Z4031 u121 121)⟩,⟨(R u82 Z1007 82),Z2021,Z3589,(R Z4148 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4159 u121 121),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1025,(R u48 Z2031 48),Z3602⟩,⟨(R u71 Z384 71),Z1217,(R (R Z2323 u111 111) u125 125),Z3831⟩,⟨Z621,Z1455,(R u124 Z2691 124),(R Z3950 u107 107)⟩,⟨Z791,(R u34 Z1813 34),(R u126 Z3220 126),(R (R Z4039 u91 91) u107 107)⟩⟩,⟨⟨(R Z165 u2 2),Z1069,Z2097,Z3682⟩,⟨(R u65 Z446 65),Z1248,(R u126 Z2375 126),Z3880⟩,⟨Z648,Z1506,Z2757,(R Z3970 u107 107)⟩,⟨(R Z825 u112 112),Z1868,Z3331,Z4061⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1121 82),(R u98 Z2161 98),Z3739⟩,⟨Z520,(R u82 Z1323 82),(R u48 Z2456 48),(R Z3907 u107 107)⟩,⟨Z680,(R (R Z1653 u94 94) u95 95),Z2875,Z3993⟩,⟨(R u82 Z907 82),(R u34 Z1911 34),Z3464,Z4104⟩⟩,⟨⟨(R u71 Z341 71),Z1191,(R Z2247 u60 60),Z3794⟩,⟨Z571,Z1399,(R u98 (R u82 Z2583 82) 98),Z3930⟩,⟨(R (R Z749 u7 7) u31 31),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2934 u59 59) u61 61),Z4018⟩,⟨(R (R Z969 u91 91) u115 115),(R (R Z1983 u7 7) u55 55),Z3540,(R Z4127 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1038,Z2043,Z3617⟩,⟨Z405,Z1224,(R (R Z2328 u111 111) u125 125),Z3840⟩,⟨Z628,(R (R Z1471 u31 31) u61 61),Z2700,(R Z3955 u115 115)⟩,⟨(R u48 Z796 48),(R u98 Z1827 98),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),(R (R Z4044 u91 91) u115 115)⟩⟩,⟨⟨Z185,Z1074,(R u34 Z2119 34),Z3690⟩,⟨(R u65 Z452 65),(R (R Z1283 u91 91) u121 121),(R u63 (R u48 Z2390 48) 63),Z3884⟩,⟨Z654,(R Z1525 u62 62),Z2782,(R Z3975 u115 115)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1881,Z3339,(R Z4068 u107 107)⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1151 u31 31) u55 55),Z2179,Z3758⟩,⟨Z528,Z1343,(R u48 Z2460 48),Z3914⟩,⟨Z704,(R (R Z1657 u95 95) u128 128),(R Z2883 u55 55),Z3997⟩,⟨(R u82 Z914 82),(R u98 Z1932 98),Z3489,Z4109⟩⟩,⟨⟨(R u71 Z345 71),Z1199,Z2276,Z3803⟩,⟨Z594,Z1411,Z2598,Z3935⟩,⟨(R (R Z773 u95 95) u111 111),Z1764,(R (R Z2991 u60 60) u62 62),(R Z4023 u107 107)⟩,⟨(R u18 Z974 18),(R u71 Z1997 71),Z3574,(R Z4141 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1048,Z2056,Z3632⟩,⟨(R u1 Z421 1),Z1228,(R u48 Z2333 48),Z3847⟩,⟨Z633,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z3961⟩,⟨Z806,(R u98 Z1839 98),(R u63 (R u48 Z3272 48) 63),Z4050⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1083 18),(R u98 Z2145 98),Z3719⟩,⟨Z498,(R u18 Z1290 18),(R u63 Z2398 63),Z3896⟩,⟨Z659,Z1618,(R u126 Z2793 126),Z3981⟩,⟨(R u82 (R u65 Z859 65) 82),Z1894,Z3395,(R Z4073 u115 115)⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1158 71),(R Z2195 u59 59),Z3763⟩,⟨Z532,(R Z1362 u31 31),Z2512,Z3920⟩,⟨(R Z720 u94 94),(R u34 (R u1 Z1668 1) 34),Z2901,(R Z4006 u115 115)⟩,⟨Z924,(R u98 Z1943 98),Z3496,(R Z4116 u107 107)⟩⟩,⟨⟨Z353,Z1208,(R Z2297 u61 61),Z3809⟩,⟨Z612,(R u124 Z1433 124),(R (R Z2619 u55 55) u59 59),Z3941⟩,⟨Z780,(R (R (R Z1796 u97 97) u107 107) u115 115),(R u124 (R u123 Z3100 123) 124),(R Z4028 u115 115)⟩,⟨(R u18 Z986 18),(R u48 Z2016 48),Z3579,Z4145⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1058,Z2070,Z3639⟩,⟨(R u65 Z437 65),Z1236,(R u126 Z2361 126),Z3861⟩,⟨Z640,(R (R Z1499 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z3965⟩,⟨Z814,Z1854,Z3318,Z4057⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u18 Z1095 18),(R u98 Z2154 98),Z3730⟩,⟨Z512,(R u18 Z1303 18),(R u48 Z2446 48),(R Z3901 u91 91)⟩,⟨Z665,(R Z1629 u31 31),Z2802,Z3985⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1903 u97 97),Z3441,(R Z4081 u107 107)⟩⟩,⟨⟨(R u71 Z334 71),Z1185,(R u48 Z2228 48),Z3774⟩,⟨Z543,(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3924⟩,⟨Z724,(R u98 Z1736 98),(R (R Z2910 u119 119) u128 128),Z4010⟩,⟨Z936,Z1958,Z3524,(R Z4120 u107 107)⟩⟩,⟨⟨(R u71 Z380 71),Z1213,Z2307,Z3823⟩,⟨Z616,(R u124 Z1439 124),Z2654,Z3945⟩,⟨(R u48 Z784 48),(R u34 Z1801 34),(R u124 Z3111 124),(R Z4034 u91 91)⟩,⟨(R u82 Z1008 82),(R u48 Z2025 48),Z3591,(R Z4153 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4162 u121 121),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1027,Z2034,Z3603⟩,⟨(R u71 Z385 71),Z1218,(R (R Z2325 u111 111) u125 125),Z3832⟩,⟨Z622,Z1464,Z2692,Z3951⟩,⟨(R u48 Z792 48),(R u34 Z1814 34),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R Z4040 u91 91)⟩⟩,⟨⟨Z172,Z1070,(R (R (R Z2114 u97 97) u107 107) u121 121),Z3683⟩,⟨(R u65 Z447 65),Z1251,(R Z2377 u112 112),Z3881⟩,⟨Z650,Z1508,(R Z2778 u62 62),Z3971⟩,⟨(R Z826 u112 112),Z1872,Z3333,(R Z4062 u121 121)⟩⟩,⟨⟨Z275,(R Z1126 u94 94),(R u98 Z2163 98),Z3745⟩,⟨Z522,(R u82 Z1329 82),(R u48 Z2457 48),Z3908⟩,⟨Z691,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2878,Z3994⟩,⟨(R u82 Z909 82),(R u34 Z1916 34),Z3465,Z4106⟩⟩,⟨⟨(R u71 Z342 71),Z1192,(R u124 Z2265 124),Z3797⟩,⟨Z574,Z1400,(R u98 (R u82 Z2586 82) 98),Z3932⟩,⟨(R (R Z750 u7 7) u31 31),Z1746,(R (R Z2935 u59 59) u61 61),Z4019⟩,⟨Z970,(R (R Z1984 u7 7) u55 55),Z3542,Z4128⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1039,Z2044,Z3618⟩,⟨Z406,Z1225,Z2329,Z3841⟩,⟨Z630,(R (R Z1473 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z3956⟩,⟨(R u48 Z797 48),(R u98 Z1828 98),(R (R u126 (R Z3229 u94 94) 126) u128 128),(R Z4045 u91 91)⟩⟩,⟨⟨(R Z188 u66 66),Z1076,(R u34 Z2125 34),Z3697⟩,⟨Z486,(R (R Z1285 u91 91) u121 121),(R u63 (R u48 Z2392 48) 63),Z3885⟩,⟨Z656,(R Z1526 u62 62),Z2783,Z3976⟩,⟨(R u18 (R u1 Z836 1) 18),Z1886,Z3341,Z4069⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R Z1153 u7 7) u31 31) u55 55),Z2185,Z3760⟩,⟨Z529,Z1344,Z2488,(R Z3915 u121 121)⟩,⟨Z712,(R (R Z1658 u94 94) u128 128),(R Z2884 u55 55),Z3998⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1936 98),Z3491,Z4110⟩⟩,⟨⟨(R u71 Z346 71),Z1200,Z2283,Z3805⟩,⟨Z598,(R Z1418 u60 60),Z2604,Z3936⟩,⟨Z777,Z1765,(R u126 (R u124 Z3003 124) 126),Z4024⟩,⟨(R u18 Z981 18),(R (R Z2005 u111 111) u119 119),Z3575,(R Z4142 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1051,(R Z2059 u112 112),Z3633⟩,⟨(R u1 Z424 1),Z1229,(R u48 Z2342 48),Z3848⟩,⟨Z634,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2736,Z3962⟩,⟨Z808,(R u98 Z1840 98),(R u63 Z3273 63),Z4053⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1087 18),(R u98 Z2148 98),Z3721⟩,⟨(R Z507 u66 66),(R u18 Z1293 18),(R u63 Z2399 63),Z3897⟩,⟨Z660,Z1620,(R u126 Z2794 126),Z3982⟩,⟨(R u82 (R u65 Z862 65) 82),Z1898,Z3397,Z4074⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1177 u95 95) u119 119),(R Z2196 u59 59),Z3764⟩,⟨Z533,(R (R Z1363 u31 31) u59 59),Z2513,Z3921⟩,⟨(R Z721 u94 94),(R u34 (R u1 Z1669 1) 34),(R (R Z2906 u119 119) u128 128),Z4007⟩,⟨Z926,(R u98 Z1948 98),Z3498,(R Z4117 u107 107)⟩⟩,⟨⟨(R Z377 u7 7),Z1210,(R Z2299 u61 61),Z3810⟩,⟨Z613,(R u124 Z1436 124),(R (R Z2620 u55 55) u59 59),Z3942⟩,⟨(R u48 Z781 48),(R (R (R Z1798 u97 97) u107 107) u115 115),(R u124 (R u123 Z3101 123) 124),Z4029⟩,⟨(R u82 Z998 82),(R u48 Z2019 48),Z3582,Z4146⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1063,Z2076,Z3641⟩,⟨(R u65 Z440 65),Z1239,(R u126 Z2363 126),Z3866⟩,⟨Z645,Z1501,(R (R Z2752 u119 119) u125 125),Z3966⟩,⟨Z815,Z1860,Z3325,Z4058⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u82 Z1103 82),(R u98 Z2157 98),Z3733⟩,⟨Z515,(R u18 Z1306 18),(R u48 Z2448 48),Z3902⟩,⟨Z666,(R Z1630 u31 31),Z2859,Z3986⟩,⟨(R u82 Z901 82),Z1905,Z3460,(R Z4091 u115 115)⟩⟩,⟨⟨(R u71 Z335 71),Z1187,(R u48 Z2230 48),Z3787⟩,⟨(R (R Z562 u91 91) u107 107),Z1394,(R u34 (R u18 Z2560 18) 34),Z3925⟩,⟨Z725,(R u98 Z1737 98),(R Z2911 u128 128),(R Z4011 u121 121)⟩,⟨Z937,Z1959,Z3536,(R (R Z4121 u107 107) u121 121)⟩⟩,⟨⟨(R u71 Z381 71),Z1214,Z2309,Z3826⟩,⟨Z617,(R u124 Z1440 124),(R Z2671 u60 60),Z3946⟩,⟨(R u48 Z786 48),(R u34 Z1802 34),(R u124 Z3112 124),(R Z4035 u91 91)⟩,⟨(R u82 Z1009 82),(R u48 Z2026 48),Z3595,(R Z4154 u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
