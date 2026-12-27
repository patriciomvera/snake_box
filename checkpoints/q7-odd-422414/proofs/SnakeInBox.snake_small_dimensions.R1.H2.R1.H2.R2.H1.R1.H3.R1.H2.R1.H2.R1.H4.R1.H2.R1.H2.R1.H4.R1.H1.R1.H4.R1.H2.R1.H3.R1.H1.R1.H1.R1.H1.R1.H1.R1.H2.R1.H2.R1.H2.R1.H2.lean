import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2386822 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 117657945423896) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100617059360903) (lf 15638012103) (lf 70926084153393)) (node (node (lf 918828892453707914) (lf 1425522) (lf 918828892453707914) (lf 918828892453707914)) (lf 62126769446953) (lf 14027448521) (lf 8658034801)) (node (node (lf 5838675991) (lf 15435874394) (lf 5838675991) (lf 5838675991)) (lf 1396146674501730326) (lf 48934106603545) (lf 3359035)) (node (lf 6936696433977169445004) (lf 12684992669) (lf 958565) (lf 3506539))) (node (node (node (lf 4764917767) (lf 113260167282716) (lf 4764917767) (lf 4764917767)) (lf 11879653543) (lf 99740291233316286277107722) (lf 1666395641519816786)) (node (node (lf 927820697673220230) (lf 548922) (lf 927820697673220230) (lf 927820697673220230)) (lf 132503030800529) (lf 50033618214931) (lf 3383707)) (node (node (lf 963853893275631750) (lf 131956831289446) (lf 963853893275631750) (lf 963853893275631750)) (lf 66524816023605) (lf 14564368537) (lf 3260741)) (node (lf 2214830105) (lf 106115489988768) (lf 127558852591782) (lf 3277173))) (node (node (node (lf 110511187435657) (lf 12885426211) (lf 110511187435657) (lf 110511187435657)) (lf 95669055742114) (lf 14832771277) (lf 70926621122617)) (node (node (lf 7674638256168252850316) (lf 15369502784) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 92487031301390908245950482) (lf 7852433429) (lf 3391773)) (node (lf 119309428007063) (lf 136901614280857) (lf 1567303803253391388) (lf 3162451)) (node (lf 106113677861009) (lf 47834058006599) (lf 136904835915945) (lf 3473791))) (node (node (node (lf 13624254603) (lf 933923) (lf 13624254603) (lf 13624254603)) (lf 12684992653) (lf 114363102478534) (lf 136905574121656)) (node (node (lf 14161436819) (lf 15369617486) (lf 14161436819) (lf 14161436819)) (lf 12416622771) (lf 47834326425623) (lf 3211559)) (node (lf 3959644171) (lf 1548349) (lf 14832771233) (lf 3514795)) (node (lf 1482915) (lf 118211393151111) (lf 62129722712141) (lf 9664503824)))) (node (node (node (node (lf 1204363) (lf 126454038577176) (lf 1204363) (lf 1204363)) (lf 8486322024707362447522) (lf 14027399305) (lf 13577380161132188794928)) (node (node (lf 43431850270727) (lf 12214362166) (lf 43431850270727) (lf 43431850270727)) (lf 106114751783085) (lf 14027448465) (lf 3162371)) (node (node (lf 3691175943) (lf 16643981402) (lf 3691175943) (lf 3691175943)) (lf 101167352135830) (lf 66526426865689) (lf 3244349)) (node (lf 8117414155484147122316) (lf 35738222010401) (lf 2007269) (lf 3285391))) (node (node (node (lf 13355786375) (lf 15369207836) (lf 13355786375) (lf 13355786375)) (lf 12416589993) (lf 13691871370) (lf 2007157)) (node (node (lf 82209907429036952849072136) (lf 827450) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8855301943827497320592) (lf 14363033811) (lf 3457297)) (node (node (lf 1253401) (lf 933994) (lf 1253401) (lf 1253401)) (lf 66524279021593) (lf 16711884953) (lf 3211591)) (node (lf 4362346521) (lf 614467) (lf 62129454243913) (lf 3375481))) (node (node (node (lf 1138699) (lf 14362001443) (lf 1138699) (lf 1138699)) (lf 3020251149) (lf 15906480269) (lf 70926621024313)) (node (node (lf 1812111379) (lf 12885835840) (lf 1812111379) (lf 1812111379)) (lf 98968060313746) (lf 14295916693) (lf 3408159)) (node (lf 7969714099905612644488) (lf 136901614182553) (lf 14832738461) (lf 3424599)) (node (lf 864779649611399312) (lf 56630687948871) (lf 9150666052579048063144) (lf 3309953))) (node (node (node (lf 11476885643) (lf 12215238710) (lf 11476885643) (lf 11476885643)) (lf 97318524477583) (lf 113813011087502) (lf 2007277)) (node (node (lf 46731190542357) (lf 13825359950) (lf 46731190542357) (lf 46731190542357)) (lf 12685090997) (lf 12617996332616565440534) (lf 3309867)) (node (lf 10470252682) (lf 33539064504349) (lf 14765654176) (lf 3408231)) (node (lf 1482925) (lf 1035941177416278150) (lf 16175177901) (lf 131951059927056)))) (node (node (node (node (lf 1105927) (lf 136349643374616) (lf 1105927) (lf 1105927)) (lf 3288670247) (lf 8560262142083443769480) (lf 132507057660081)) (node (node (lf 9961593089371192508422) (lf 12214640694) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 132503030849705) (lf 14027399313) (lf 3260675)) (node (node (lf 100615582834835) (lf 1876074) (lf 100615582834835) (lf 100615582834835)) (lf 35737953558581) (lf 119311441764505) (lf 3440961)) (node (lf 2214780943) (lf 11806492703664302850080) (lf 1612345848116297766) (lf 3482023))) (node (node (node (lf 11208417415) (lf 10469916700) (lf 11208417415) (lf 11208417415)) (lf 15637881001) (lf 7315497035) (lf 13724904574675183108148)) (node (node (lf 114908697059465) (lf 16107044922) (lf 114908697059465) (lf 114908697059465)) (lf 32439284441139) (lf 1744981) (lf 3490067)) (node (node (lf 84628054144109948558278664) (lf 16643981426) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 136901614297269) (lf 50033349713947) (lf 3359055)) (node (lf 35736342732817) (lf 1679561) (lf 66528037642313) (lf 3539321))) (node (node (node (lf 5033287691) (lf 1876003) (lf 5033287691) (lf 5033287691)) (lf 7315267629) (lf 43435743043599) (lf 13872528070710125068344)) (node (node (lf 5570224147) (lf 1876035) (lf 5570224147) (lf 5570224147)) (lf 3557187605) (lf 16443482325) (lf 3522847)) (node (lf 1269787) (lf 9150449853405299277976) (lf 6376087639) (lf 3391835)) (node (lf 811043) (lf 98530627489893313900199942) (lf 59930565173291) (lf 10939924496))) (node (node (node (lf 15944059559947) (lf 13825851470) (lf 15944059559947) (lf 15944059559947)) (lf 792729753094504590) (lf 44535523123217) (lf 1941693)) (node (node (lf 117110136316053) (lf 15369683030) (lf 117110136316053) (lf 117110136316053)) (lf 9002857885867424759956) (lf 118211661586583) (lf 3309875)) (node (lf 51131384569869) (lf 11658617006051033448476) (lf 63229100089443) (lf 3539303)) (node (lf 1368103) (lf 5973286983) (lf 1974385) (lf 10200834072)))) (node (node (node (node (lf 1543626759) (lf 100066027552796) (lf 1543626759) (lf 1543626759)) (lf 3825606697) (lf 58829979639883) (lf 132506990543024)) (node (node (lf 113811198713999) (lf 131953610063926) (lf 113811198713999) (lf 113811198713999)) (lf 106114751766673) (lf 50033618231379) (lf 3449251)) (node (node (lf 118209782161559) (lf 1876082) (lf 118209782161559) (lf 118209782161559)) (lf 31339772715033) (lf 136903762043081) (lf 3547567)) (node (lf 1288081172622163982) (lf 106115288670369) (lf 127558852821190) (lf 3424627))) (node (node (node (lf 13745036271623) (lf 12214255651) (lf 13745036271623) (lf 13745036271623)) (lf 58827831861259) (lf 14027432139) (lf 16443416757)) (node (node (lf 114909770817677) (lf 113262583201856) (lf 114909770817677) (lf 114909770817677)) (lf 63225878470707) (lf 6241853525) (lf 3375385)) (node (lf 119307280507029) (lf 136901614297257) (lf 12765570287405265141786) (lf 3490127)) (node (lf 10805813401) (lf 1876173) (lf 136905372803303) (lf 3359103))) (node (node (node (lf 80396297311661228071944203) (lf 868387) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 15906218155) (lf 12322848423038629232654) (lf 136905641238713)) (node (node (lf 10134659219) (lf 16643981379) (lf 10134659219) (lf 10134659219)) (lf 4094074901) (lf 1761367) (lf 3260709)) (node (lf 6107144219) (lf 1414163272303001642) (lf 778327) (lf 3539291)) (node (lf 1859747) (lf 118211393167559) (lf 1630362445917470762) (lf 105562780467216))) (node (node (node (lf 112710479093899) (lf 1876142) (lf 112710479093899) (lf 112710479093899)) (lf 1450033) (lf 12396716465226540220488) (lf 16443482301)) (node (node (lf 1237015) (lf 14362230870) (lf 1237015) (lf 1237015)) (lf 31339772698647) (lf 118761685827734) (lf 3473719)) (node (lf 103914386186389) (lf 106115557073053) (lf 15302680738) (lf 3359083)) (node (lf 10847144904496058220550) (lf 5436416009) (lf 70926084186193) (lf 10201022488))))) (node (node (node (node (node (lf 1138823) (lf 10201284632) (lf 1138823) (lf 1138823)) (lf 127005875364007) (lf 13490512009) (lf 13577380161132188991568)) (node (node (lf 1171471) (lf 16644423800) (lf 1171471) (lf 1171471)) (lf 62125695639569) (lf 132505178595529) (lf 8658034753)) (node (node (lf 47832447000599) (lf 868442) (lf 47832447000599) (lf 47832447000599)) (lf 1396146124410372118) (lf 66526426882121) (lf 3391803)) (node (lf 8117288054694580748428) (lf 864795044384964764) (lf 1876195) (lf 3178861))) (node (node (node (lf 4765048839) (lf 117658213859356) (lf 4765048839) (lf 4765048839)) (lf 12416524455) (lf 113813212455051) (lf 1666395641519816754)) (node (node (lf 44531361882121) (lf 13825065018) (lf 44531361882121) (lf 44531361882121)) (lf 132504104607889) (lf 63228026183699) (lf 3424519)) (node (node (lf 963870386017198226) (lf 15435972710) (lf 963870386017198226) (lf 963870386017198226)) (lf 35737953443865) (lf 136903762026649) (lf 3293509)) (node (lf 2214830097) (lf 106115221553312) (lf 127008761233574) (lf 3309941))) (node (node (node (lf 110512261243017) (lf 12886237248) (lf 110512261243017) (lf 110512261243017)) (lf 94569476931722) (lf 15906513101) (lf 66528306077753)) (node (node (lf 7674638256168252850312) (lf 126456722931776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 92487031319405306755432466) (lf 14564368595) (lf 3490077)) (node (lf 119309428007061) (lf 106115288604825) (lf 1810645) (lf 3277139)) (node (lf 10805780625) (lf 56630151028807) (lf 136905372803273) (lf 3506559))) (node (node (node (lf 10403045515) (lf 1335410) (lf 10403045515) (lf 10403045515)) (lf 15906349229) (lf 936862535504150670) (lf 136905573990584)) (node (node (lf 7748434236364146507923) (lf 126457662455886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685058227) (lf 12617996333166656897094) (lf 3309863)) (node (lf 6107127819) (lf 35738222026805) (lf 14564335777) (lf 3162467)) (node (lf 1417385) (lf 127007486173319) (lf 62129722712109) (lf 15369109520)))) (node (node (node (node (lf 1335435) (lf 10201415704) (lf 1335435) (lf 1335435)) (lf 8486285992611741450374) (lf 15638143177) (lf 13577380161131920359472)) (node (node (lf 5301739535) (lf 113261912113206) (lf 5301739535) (lf 5301739535)) (lf 97318524526737) (lf 16174948557) (lf 3187075)) (node (node (lf 5838659591) (lf 15435874405) (lf 5838659591) (lf 5838659591)) (lf 101167352037526) (lf 66526426767385) (lf 3277117)) (node (lf 8117414157133615890572) (lf 11806208974138999439392) (lf 1892455) (lf 3375473))) (node (node (node (lf 10134610055) (lf 126454307012636) (lf 10134610055) (lf 10134610055)) (lf 11879653513) (lf 1679437) (lf 66528306159701)) (node (node (lf 82209907429036952849055752) (lf 1876026) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8855301943827497287824) (lf 117661972979858) (lf 3522833)) (node (node (lf 31337759301641) (lf 16643981418) (lf 31337759301641) (lf 31337759301641)) (lf 94300641436780481776877608) (lf 136903761928345) (lf 3342663)) (node (lf 4362346513) (lf 680003) (lf 62129454243881) (lf 3424633))) (node (node (node (lf 1006739467) (lf 14362632278) (lf 1006739467) (lf 1006739467)) (lf 7315234859) (lf 8707854109071898132620) (lf 66527500640313)) (node (node (lf 3422724115) (lf 136352327729216) (lf 3422724115) (lf 3422724115)) (lf 1482805) (lf 14832836821) (lf 3440927)) (node (lf 7969822186296669536392) (lf 7084382990303170461848) (lf 1810589) (lf 3473751)) (node (lf 319523) (lf 47834057990151) (lf 8855486620552901755048) (lf 83572547584016))) (node (node (node (lf 13624369291) (lf 1425466) (lf 13624369291) (lf 13624369291)) (lf 96218744414351) (lf 1712209) (lf 2007261)) (node (node (lf 10182981059645553156114) (lf 136353267253326) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12416622741) (lf 119311441748167) (lf 3211569)) (node (lf 10403070090) (lf 33539064438813) (lf 14497218720) (lf 3424615)) (node (lf 1876141) (lf 1035945575462789254) (lf 132507057627309) (lf 9664610320)))) (node (node (node (node (lf 1006706695) (lf 10469269532) (lf 1006706695) (lf 1006706695)) (lf 3825541159) (lf 1663051) (lf 132506789224625)) (node (node (lf 96216999387275) (lf 15369420854) (lf 96216999387275) (lf 96216999387275)) (lf 106114751783057) (lf 16174948497) (lf 3293443)) (node (node (lf 118207768879251) (lf 16107044965) (lf 118207768879251) (lf 118207768879251)) (lf 35737953558569) (lf 14564384969) (lf 3473729)) (node (lf 1812127759) (lf 106115557171377) (lf 1612345848116068390) (lf 3539313))) (node (node (node (lf 13355901063) (lf 136349911810076) (lf 13355901063) (lf 13355901063)) (lf 15637749897) (lf 6241787981) (lf 13724918087123332661300)) (node (node (lf 97317584773263) (lf 933946) (lf 97317584773263) (lf 97317584773263)) (lf 63225610018867) (lf 6241820755) (lf 3178773)) (node (lf 84628054252200188107210772) (lf 106115288719529) (lf 12765570287955625001034) (lf 3408207)) (node (lf 35736342700049) (lf 1745097) (lf 66528037642281) (lf 3187075))) (node (node (node (lf 2885902347) (lf 1876131) (lf 2885902347) (lf 2885902347)) (lf 7315365933) (lf 12322848423588720623686) (lf 13872496542763149099064)) (node (node (lf 3422773267) (lf 15435874371) (lf 3422773267) (lf 3422773267)) (lf 7852171315) (lf 14832803989) (lf 3178789)) (node (lf 1946378259) (lf 33539064487979) (lf 6376087631) (lf 3440987)) (node (lf 1368227) (lf 98531217785703672605851654) (lf 59930564976683) (lf 11678122000))) (node (node (node (lf 24740957921293) (lf 14362722390) (lf 24740957921293) (lf 24740957921293)) (lf 96768768688270) (lf 62127843434513) (lf 1810621)) (node (node (lf 117110136348821) (lf 126458199326806) (lf 117110136348821) (lf 117110136348821)) (lf 1499191) (lf 118761685926086) (lf 3506485)) (node (lf 85837127537679366701088780) (lf 11658630518499183001628) (lf 106993846205060452603936802) (lf 3211625)) (node (lf 56628540153895) (lf 7047028807) (lf 70926084186217) (lf 10939990040)))) (node (node (node (node (lf 2617368583) (lf 10469457948) (lf 2617368583) (lf 2617368583)) (lf 3288670217) (lf 50033081278475) (lf 132506722107568)) (node (node (lf 113811198697611) (lf 12214747190) (lf 113811198697611) (lf 113811198697611)) (lf 132504104607917) (lf 63227757764691) (lf 3482023)) (node (node (lf 118209782145171) (lf 16643981413) (lf 118209782145171) (lf 118209782145171)) (lf 66524279136297) (lf 119311441666201) (lf 3178821)) (node (lf 1288081172622131214) (lf 869298094524989600) (lf 127558852821158) (lf 3506547))) (node (node (node (lf 22541666230281) (lf 12215148598) (lf 22541666230281) (lf 22541666230281)) (lf 10994520700901422022666) (lf 14832738507) (lf 1117027413064843444)) (node (node (lf 114910844559497) (lf 117660629778496) (lf 114910844559497) (lf 114910844559497)) (lf 63225610002451) (lf 7852466261) (lf 3424537)) (node (lf 101715631349911) (lf 136901614297241) (lf 1810525) (lf 3539279)) (node (lf 106113677893777) (lf 1876181) (lf 132506789404873) (lf 3383707))) (node (node (node (lf 9597722763) (lf 1335402) (lf 9597722763) (lf 9597722763)) (lf 12685025453) (lf 114912858300615) (lf 136905641107641)) (node (node (lf 12013707411) (lf 117661569302606) (lf 12013707411) (lf 12013707411)) (lf 7852236853) (lf 48934106587207) (lf 3309861)) (node (lf 50031738724379) (lf 1414163272303001626) (lf 778319) (lf 3178845)) (node (lf 10773348927599370633250) (lf 127007486189767) (lf 1630362445917274154) (lf 113259361976336))) (node (node (node (lf 95118293082253) (lf 15436464230) (lf 95118293082253) (lf 95118293082253)) (lf 35737416605713) (lf 14027448525) (lf 134156258083004)) (node (node (lf 1677910035) (lf 136353804124246) (lf 1677910035) (lf 1677910035)) (lf 30239992635415) (lf 118211594469526) (lf 3506487)) (node (lf 103914386186381) (lf 12953559213) (lf 827491) (lf 3391851)) (node (lf 100617059377319) (lf 99135754527527676485877768) (lf 70926084186161) (lf 105563317338136))))) (node (node (node (node (node (lf 1204359) (lf 10201374744) (lf 1204359) (lf 1204359)) (lf 127005338427527) (lf 14564335817) (lf 13577380161132188991536)) (node (node (lf 1140973579) (lf 12214288438) (lf 1140973579) (lf 1140973579)) (lf 62126769446929) (lf 114912858284177) (lf 8657969217)) (node (node (lf 3691175955) (lf 16107044954) (lf 3691175955) (lf 3691175955)) (lf 101717107859607) (lf 48934106505241) (lf 3506491)) (node (lf 8117414157133615939732) (lf 1581121) (lf 1908965) (lf 3244397))) (node (node (node (lf 79187223900077411688054791) (lf 10469720092) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11342766217) (lf 13826097355) (lf 1666395641519685682)) (node (node (lf 82208726765350394861289480) (lf 14362001466) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 7084346957107568115856) (lf 102157552558725185994768402) (lf 3457291)) (node (node (lf 963870386017198214) (lf 136354877866086) (lf 963870386017198214) (lf 963870386017198214)) (lf 66524816023593) (lf 16711885001) (lf 3342661)) (node (lf 4362346525) (lf 869298094524989600) (lf 1908841) (lf 3342709))) (node (node (node (lf 756688309946753158) (lf 13825064995) (lf 756688309946753158) (lf 756688309946753158)) (lf 1417261) (lf 14027432077) (lf 66528305946681)) (node (node (lf 7674638256168252833928) (lf 12885770304) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 100617462112403) (lf 14832804051) (lf 3522845)) (node (lf 101715631349897) (lf 136902151184553) (lf 14832803997) (lf 3359063)) (node (lf 12953329817) (lf 56630687899719) (lf 136905372803241) (lf 3539327))) (node (node (node (lf 11476787339) (lf 16643981347) (lf 11476787339) (lf 11476787339)) (lf 97318524510375) (lf 114363102478478) (lf 136904768684216)) (node (node (lf 15944596496403) (lf 13825294414) (lf 15944596496403) (lf 15944596496403)) (lf 12148170901) (lf 12617996333166656897046) (lf 3162411)) (node (lf 6107389979) (lf 35738222026797) (lf 14765719760) (lf 3309923)) (node (lf 1482921) (lf 127008023044231) (lf 13429734148748914294828) (lf 126453501706256)))) (node (node (node (node (lf 1335443) (lf 131951596797976) (lf 1335443) (lf 1335443)) (lf 8486322021408760414342) (lf 14564270217) (lf 132507057856721)) (node (node (lf 5301723147) (lf 117659958689846) (lf 5301723147) (lf 5301723147)) (lf 132503030849709) (lf 14027432081) (lf 3195139)) (node (node (lf 5838921751) (lf 15436914790) (lf 5838921751) (lf 5838921751)) (lf 100617260679318) (lf 14564384981) (lf 3350935)) (node (lf 2214813719) (lf 11806492703664571351072) (lf 57731273252903) (lf 3441009))) (node (node (node (lf 11208351879) (lf 10469851164) (lf 11208351879) (lf 11208351879)) (lf 15637815465) (lf 5436448843) (lf 66528306159669)) (node (node (lf 114908697059469) (lf 15435874362) (lf 114908697059469) (lf 114908697059469)) (lf 8855301943827363070096) (lf 14228807826) (lf 3391763)) (node (node (lf 48932092846089) (lf 16107061360) (lf 48932092846089) (lf 48932092846089)) (lf 94300641436780481642561560) (lf 9150562459341049888920) (lf 3424585)) (node (lf 18143888220177) (lf 811075) (lf 66527500755017) (lf 3449251))) (node (node (node (lf 1812062219) (lf 737315) (lf 1812062219) (lf 1812062219)) (lf 4094042157) (lf 1695823) (lf 13872528070710125199448)) (node (node (lf 1812127763) (lf 14362001475) (lf 1812127763) (lf 1812127763)) (lf 3825639475) (lf 16443449557) (lf 3473695)) (node (lf 7969822190145161576584) (lf 9150449853405433594024) (lf 14832803997) (lf 3490135)) (node (lf 352291) (lf 56630151012359) (lf 9150634525732254580904) (lf 85771570872336))) (node (node (node (lf 13624500363) (lf 12886327360) (lf 13624500363) (lf 13624500363)) (lf 792729753094504590) (lf 62127843434573) (lf 2007229)) (node (node (lf 86321931657363) (lf 14362034262) (lf 86321931657363) (lf 86321931657363)) (lf 16443187381) (lf 119311441748119) (lf 3162419)) (node (lf 1286173) (lf 35738221977629) (lf 120960776274080) (lf 3457383)) (node (lf 1876149) (lf 1646665) (lf 15906480301) (lf 136349106503696)))) (node (node (node (node (lf 2617319431) (lf 10940022812) (lf 2617319431) (lf 2617319431)) (lf 2751782921) (lf 50033081294923) (lf 132506990739664)) (node (node (lf 113809185431691) (lf 126456051843126) (lf 113809185431691) (lf 113809185431691)) (lf 132504104607919) (lf 8855378520966094717072) (lf 3326211)) (node (node (lf 100615582834823) (lf 16108003440) (lf 100615582834823) (lf 100615582834823)) (lf 35737953558553) (lf 16711885015) (lf 3506497)) (node (lf 10551960966120767406094) (lf 106115557171361) (lf 1612345298024710182) (lf 3359091))) (node (node (node (lf 13356032135) (lf 1425443) (lf 13356032135) (lf 13356032135)) (lf 1400875) (lf 7315529805) (lf 16712114389)) (node (node (lf 114909770817679) (lf 16643981370) (lf 114909770817679) (lf 114909770817679)) (lf 63225878454323) (lf 7852433491) (lf 3277077)) (node (lf 84628054252200188107210760) (lf 106115288719513) (lf 12765570287955625000986) (lf 3440975)) (node (lf 88521223381137) (lf 1876169) (lf 108807751456828358694338600) (lf 3219847))) (node (node (node (lf 5033385995) (lf 15435874339) (lf 5033385995) (lf 5033385995)) (lf 11879686315) (lf 12322848423588720623630) (lf 13872528070709319761976)) (node (node (lf 5570453523) (lf 16107044931) (lf 5570453523) (lf 5570453523)) (lf 4094107701) (lf 16443416725) (lf 3195173)) (node (lf 1946378251) (lf 33539064487963) (lf 778331) (lf 3473755)) (node (lf 1400995) (lf 98531217821732469624815622) (lf 58830516477995) (lf 100065222246416))) (node (node (node (lf 86321394720907) (lf 1425498) (lf 86321394720907) (lf 86321394720907)) (lf 96768768655502) (lf 62127843418129) (lf 16443613405)) (node (node (lf 954848893111279762) (lf 14362165334) (lf 954848893111279762) (lf 954848893111279762)) (lf 31339772796967) (lf 118761685926038) (lf 3359031)) (node (lf 85837127663781805736280084) (lf 106115557138589) (lf 106994141352965631956762658) (lf 3228009)) (node (lf 56628540137479) (lf 5973352521) (lf 62129722695761) (lf 11678187544)))) (node (node (node (node (lf 4764852231) (lf 105563585773596) (lf 4764852231) (lf 4764852231)) (lf 7046832169) (lf 58829174300683) (lf 1085497268139327664)) (node (node (lf 113811198697607) (lf 136351656640566) (lf 113811198697607) (lf 113811198697607)) (lf 106114751733905) (lf 63228026200147) (lf 3514795)) (node (node (lf 118209782145159) (lf 16644874360) (lf 118209782145159) (lf 118209782145159)) (lf 66524279136281) (lf 136903762043033) (lf 3195205)) (node (lf 1288081172219478030) (lf 106115490054320) (lf 1044962122311188646) (lf 3539315))) (node (node (node (lf 40133852274697) (lf 475171) (lf 40133852274697) (lf 40133852274697)) (lf 10994736873683535806474) (lf 15906480331) (lf 2039929)) (node (node (lf 114910844690577) (lf 12885639232) (lf 114910844690577) (lf 114910844690577)) (lf 63225878437907) (lf 5973385237) (lf 3490073)) (node (lf 119307817394327) (lf 106115288703129) (lf 51133398294557) (lf 3211601)) (node (lf 10805813393) (lf 125358554317000) (lf 132506789404841) (lf 3408255))) (node (node (node (lf 10403029131) (lf 16107044899) (lf 10403029131) (lf 10403029131)) (lf 11879686285) (lf 114912858267791) (lf 136904835801273)) (node (node (lf 12013723795) (lf 13825163342) (lf 12013723795) (lf 12013723795)) (lf 7852171285) (lf 48934106587159) (lf 3326245)) (node (lf 3959644179) (lf 1414163272302936090) (lf 14832836817) (lf 3244381)) (node (lf 1384611) (lf 127008023060679) (lf 1630361895557480490) (lf 117657408552976))) (node (node (node (lf 774704907479523466) (lf 1425514) (lf 774704907479523466) (lf 774704907479523466)) (lf 62126769446957) (lf 132505178595533) (lf 1056863)) (node (node (lf 1677910023) (lf 827482) (lf 1677910023) (lf 1677910023)) (lf 1396146674501828646) (lf 1777753) (lf 3522871)) (node (lf 121508719730837) (lf 12953559197) (lf 860261) (lf 3441003)) (node (lf 127005338443943) (lf 14027399367) (lf 62129722499121) (lf 10201096216))))) (node (node (node (node (node (lf 1335431) (lf 15369175064) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 15638077641) (lf 13577312604388730732592)) (node (node (lf 1140973575) (lf 105565330604086) (lf 1140973575) (lf 1140973575)) (lf 11216124826914660876304) (lf 16174948559) (lf 1729453183464243264)) (node (node (lf 5838659603) (lf 933978) (lf 5838659603) (lf 5838659603)) (lf 101167352135846) (lf 66526426882073) (lf 3522875)) (node (lf 8117414157133615939724) (lf 35738222010417) (lf 1941733) (lf 3342701))) (node (node (node (lf 9597689991) (lf 10469810204) (lf 9597689991) (lf 9597689991)) (lf 15637749927) (lf 113263389532298) (lf 1666395090623021106)) (node (node (lf 82209907429036952849072140) (lf 737338) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8855234388183685070992) (lf 118211795902611) (lf 3244303)) (node (node (lf 963870385950048390) (lf 16107044970) (lf 963870385950048390) (lf 963870385950048390)) (lf 66524816023577) (lf 14564270233) (lf 3162439)) (node (lf 2214797329) (lf 581699) (lf 66528037642343) (lf 3252619))) (node (node (node (lf 900812294115631238) (lf 13825761358) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288703019) (lf 15906611405) (lf 70926621024345)) (node (node (lf 1204243) (lf 131954281152576) (lf 1204243) (lf 1204243)) (lf 100067639189666) (lf 16443416787) (lf 3359007)) (node (lf 119309428007049) (lf 136902151184537) (lf 1810637) (lf 3408215)) (node (lf 12953329809) (lf 47833655336967) (lf 136904835670185) (lf 3277185))) (node (node (node (lf 13624270987) (lf 16644333688) (lf 13624270987) (lf 13624270987)) (lf 97318524510351) (lf 114363102445710) (lf 1121530463204868280)) (node (node (lf 29139004497941) (lf 131955220676686) (lf 29139004497941) (lf 29139004497941)) (lf 16443154611) (lf 12617996333166656798742) (lf 3244331)) (node (lf 10470252690) (lf 35738222026781) (lf 14765719712) (lf 3359079)) (node (lf 1876137) (lf 963883583378350214) (lf 16175177933) (lf 9664544784)))) (node (node (node (node (lf 89070240874630) (lf 10201481240) (lf 89070240874630) (lf 89070240874630)) (lf 1384489) (lf 15638012041) (lf 132507057856689)) (node (node (lf 5301723143) (lf 12214550582) (lf 5301723143) (lf 5301723143)) (lf 106114751783081) (lf 16174948553) (lf 3227907)) (node (node (lf 47832446984199) (lf 868453) (lf 47832446984199) (lf 47832446984199)) (lf 1515577) (lf 136903762043093) (lf 3375425)) (node (lf 2214813711) (lf 11806492703664571285536) (lf 1612345848116297798) (lf 3457393))) (node (node (node (lf 13355835527) (lf 131951865233436) (lf 13355835527) (lf 13355835527)) (lf 12416524425) (lf 6241755211) (lf 64329148440629)) (node (node (lf 88520417992841) (lf 868410) (lf 88520417992841) (lf 88520417992841)) (lf 1466419) (lf 14363025554) (lf 3424531)) (node (node (lf 84626873552489231146975240) (lf 136355548954736) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 106115288719541) (lf 51133398278219) (lf 3293515)) (node (lf 35736342732825) (lf 11953940565911115726914) (lf 66527500754985) (lf 3473785))) (node (node (node (lf 2885804043) (lf 1335386) (lf 2885804043) (lf 2885804043)) (lf 3288702989) (lf 44535523139655) (lf 13872528070710125199416)) (node (node (lf 3422740499) (lf 737347) (lf 3422740499) (lf 3422740499)) (lf 4094074931) (lf 14564368533) (lf 3490079)) (node (lf 7969822190145161560200) (lf 9150418326558640242840) (lf 14832738461) (lf 3539287)) (node (lf 417827) (lf 56630687883271) (lf 9150666052578913616040) (lf 9663963152))) (node (node (node (lf 7453250302387237781643) (lf 1425475) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 96768768688294) (lf 62127843434569) (lf 1941725)) (node (node (lf 99516339658901) (lf 14362124374) (lf 99516339658901) (lf 99516339658901)) (lf 12685058197) (lf 119311441649815) (lf 3277107)) (node (lf 51131384602653) (lf 35738221912093) (lf 1859683) (lf 3506535)) (node (lf 1026919682631073954) (lf 5436416071) (lf 1080994217999302828) (lf 85772107743256)))) (node (node (node (node (lf 4764803079) (lf 11678220316) (lf 4764803079) (lf 4764803079)) (lf 7046766631) (lf 58829979623499) (lf 132506990739632)) (node (node (lf 113809185431687) (lf 12214681654) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849681) (lf 1728595) (lf 3350935)) (node (node (lf 118207768879239) (lf 933989) (lf 118207768879239) (lf 118207768879239)) (lf 66524816023607) (lf 14564384921) (lf 3522881)) (node (lf 1288081172622163990) (lf 106115557105825) (lf 128108608413863) (lf 3391859))) (node (node (node (lf 7305658333200028598407) (lf 1425571) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827831877675) (lf 7315628109) (lf 16712114357)) (node (node (lf 114908697043081) (lf 12885450816) (lf 114908697043081) (lf 114908697043081)) (lf 32439284424723) (lf 5704933397) (lf 3293461)) (node (lf 101715094462613) (lf 136902151184567) (lf 12765570287955624935450) (lf 3457359)) (node (lf 106113677893785) (lf 1745101) (lf 108807751488355205353373736) (lf 3416479))) (node (node (node (lf 5033517067) (lf 15436374118) (lf 5033517067) (lf 5033517067)) (lf 12684992683) (lf 12322848423588720590862) (lf 136905641238745)) (node (node (lf 82814444134824463330082835) (lf 933955) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7852204085) (lf 9003002018649834406036) (lf 3227941)) (node (lf 3959660571) (lf 33539064422427) (lf 6376054863) (lf 3490139)) (node (lf 1466531) (lf 98531217821735768159698950) (lf 1630362445917470794) (lf 9664151568))) (node (node (node (lf 95118293049483) (lf 1425509) (lf 95118293049483) (lf 95118293049483)) (lf 96218677297294) (lf 62127843385361) (lf 16443613373)) (node (node (lf 954862087519248530) (lf 131955757547606) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772796951) (lf 972895731106496662) (lf 3424567)) (node (lf 85837127663781805736280076) (lf 12953559221) (lf 126459139874978) (lf 3342697)) (node (lf 10846928731713944436742) (lf 7047094345) (lf 62129722695729) (lf 100065759117336)))) (node (node (node (node (lf 2617434119) (lf 10469531676) (lf 2617434119) (lf 2617434119)) (lf 7046897705) (lf 58829979607051) (lf 64329148424243)) (node (node (lf 783705509597364358) (lf 12885426234) (lf 783705509597364358) (lf 783705509597364358)) (lf 132504104607913) (lf 63228026216531) (lf 3547567)) (node (node (lf 819738705199775878) (lf 15435907174) (lf 819738705199775878) (lf 819738705199775878)) (lf 35737953542169) (lf 16711885013) (lf 3227973)) (node (lf 1318945) (lf 106115490054304) (lf 1044962122311188646) (lf 3178869))) (node (node (node (lf 84122371432583) (lf 1335354) (lf 84122371432583) (lf 84122371432583)) (lf 96218878664843) (lf 13758980237) (lf 70926621122665)) (node (node (lf 6493974569610265067656) (lf 12885729344) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 92484965266054652776169490) (lf 7852499029) (lf 3522841)) (node (lf 101715094462601) (lf 136902151184565) (lf 51133398229021) (lf 3293521)) (node (lf 12953329821) (lf 1630279) (lf 136904835915977) (lf 3441023))) (node (node (node (lf 11476770955) (lf 16107462768) (lf 11476770955) (lf 11476770955)) (lf 15906250925) (lf 113813078204559) (lf 136905574121688)) (node (node (lf 14161207443) (lf 13825253454) (lf 14161207443) (lf 14161207443)) (lf 93091568025198314593337364) (lf 48934106488855) (lf 3162407)) (node (lf 6107127827) (lf 1414162721943142426) (lf 14832836769) (lf 3318163)) (node (lf 1417379) (lf 127008023109831) (lf 1941613) (lf 9664413712))) (node (node (node (lf 918828891648401546) (lf 16107552880) (lf 918828891648401546) (lf 918828891648401546)) (lf 35737416572945) (lf 114912858316945) (lf 25636634718)) (node (node (lf 3691192343) (lf 1876058) (lf 3691192343) (lf 3691192343)) (lf 1396146674501828630) (lf 66526426882133) (lf 3211577)) (node (lf 121508719730829) (lf 12685058205) (lf 893029) (lf 3457387)) (node (lf 127005875314855) (lf 14564270279) (lf 70926084153425) (lf 113259898847256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24ce3e9828510d9 0x24d61d383ad0b1d 0x24de0e581d10b21 0x119249cc4050779) (w 0x182a49dc46907fa 0x1eec3b3493d9266 0x1b1e3dd86c6927f 0x1eec38749418e1e)) (q (w 0x25160b281969287 0x1c5238bc69f0e2d 0x1c5636783910d3a 0x1c444a3c7ad0f55) (w 0x1e32388c3910c9e 0x1eae30587ab0f5a 0x193228dc51b0779 0x59445649498b4e))) (q (q (w 0x1ee433f494b9202 0x1eec3d446a18d42 0x253e3dd87b8929b 0x163c4a8c93f0f51) (w 0x1c024a9c5a71292 0x1d7c36d47018f76 0x25561d781db0e46 0x16544abc69b0ed9)) (q (w 0x253e4a787a892b3 0x25764a4895b8cfe 0x173a4a6c94d0de9 0xac233495f844e) (w 0x258e21c893892c3 0x1eec3c5496588ce 0x182c4b4c7b912cf 0x12141de496b8cfe)))) (q (q (q (w 0x1a7c368447f88fe 0x25b63e1867e890b 0x25be33f869f0f89 0xd9c41746d18da2) (w 0xe341b3882492e3 0x25d607c830892e7 0x11a24bbc1650331 0x169c49e496592ca)) (q (w 0x1f741ef87e4927b 0x25ee244846692f3 0xb0436987b30dd9 0xc5c17e42c183b6) (w 0x25f621184608ddb 0x25fe1fe840509f1 0x1d9e30189670ecd 0x185a4c0c7010e1d))) (q (q (w 0x130c4b149838b72 0x1d743d3871e92c7 0x80c2cd4985875e 0x221c46185b9130f) (w 0x262646588c710da 0x15aa4c5c5290cc9 0x1e4439b498d890e 0xd1c2948666931f)) (q (w 0x26462c28589123a 0x15aa4c9c29f0745 0x1d8439c4995891e 0x1a6634c86f68e73) (w 0x1b2437bc7b70e05 0x213e427800e8e07 0x3a421c843001d 0x12041de483f907e))))) (q (q (q (q (w 0x159c2b585470a86 0x26661ef8460932f 0x15a23dfc7bf0cfd 0x14841de854708f6) (w 0x1bf24cdc9970a4e 0x150c1de496f92de 0x146a4cfc547133b 0x80c137451b8a22)) (q (w 0x23fc4cd88dc9343 0x5a400481669347 0x5a6180888682cf 0x22e44d2c47b0779) (w 0x156446d49a79182 0x214c00749a98ab6 0x1eec37a4853877a 0x26ae34e86fa8deb))) (q (q (w 0x1d224d6c6cf0602 0x26be36587498f5a 0x1eec3a249b189ce 0x1a6436549b38f52) (w 0x1b3c4d58302936b 0x20ee41d800e936f 0x1cd24dcc7910f81 0x8fc13949bb8e92)) (q (w 0x26fe14483a0937b 0xc5c47d49c186f6 0xc324e1c8bb111a 0x1a7436749c58406) (w 0x1b3e28e86628d3b 0x1b523a2c9430e89 0x271e0ed86ff0f6a 0x2726449899b1115)))) (q (q (q (w 0x7ba4e5c28903dd 0xeba425c8f11096 0x1a5c36e49cd8e36 0xa3c4e5469783b6) (w 0x74c0eb830c8dbb 0x273e14a839c9397 0x267a4e8c7bb0e61 0x1edc3a849d3891e)) (q (w 0x15924ebc74713ab 0x170c4cf83bd0916 0x276633186650c6a 0x23ea4edc3d908cd) (w 0x1a1446549dd8d06 0x263c36649df8d02 0x18624f1c45713c3 0x16f42d049e58bce))) (q (q (w 0x255c3a549e783fa 0xe824f5c59313d3 0x3da4f6c37b0536 0x5f617784d302fa) (w 0xbbe43889e30335 0x119c2308067013d 0x27c64d8819a93df 0x1cd20bec0d902f9)) (q (w 0x156c43849f38f5a 0x15642aa88ec93eb 0x27e6101827693ef 0x119c23283eb00da) (w 0x127c48049fb8136 0x250c3dc49fd9246 0x20aa3dcc67f071e 0x22ca4a1c8ad06ce)))))) (q (q (q (q (q (w 0x24224ffc83106ce 0x169c2c94a018aaa 0x1c5638a819a9407 0x3a41bc837001d) (w 0x211c00749cb9396 0xb9617280f6908f 0x1444502c4a709e9 0x82e0e9820a8a23)) (q (w 0x186430b84070b99 0x282617382c8940f 0x282e0fd828f04e9 0x22b4506c1571055) (w 0x1f0e3b087c2941f 0x1982508c6d10335 0x186a509c5850b12 0x1e3a50ac4050816))) (q (q (w 0x1eec3bc4a178d36 0x78c0f4834e9433 0x1e663d687989437 0x119c23484390851) (w 0x17c03280be943b 0x1de64b38778943f 0xd323cac7bb0f29 0x1e723ddc1e303d2)) (q (w 0x88c1044a218d3e 0x288e387838c8413 0xe34512c98106b5 0x28a63d98688944f) (w 0x28ae0ed80010da6 0x1e5a516c62b0ca1 0x1a2400047978f6e 0xff41f546898d16)))) (q (q (q (w 0xc044a686548d17 0x11a43458464945f 0x28c612a82428d17 0x9da519c27704ea) (w 0x28ce51981d303aa 0x28d618a83171021 0x1c1a51bc4830779 0x160c2bb469f8d3e)) (q (w 0x1a6c37c457783b2 0x1c1e2d386548df3 0x1c4a398c9670e61 0x8d413b469b8d36) (w 0x1a6c3c7471383e2 0x1e3e266863a8d37 0x9ca3bfc7910efd 0x9ca4b3c25704b6))) (q (q (w 0x1be43b64a398442 0xd6a37cc59505fa 0x1edc3bd4a3b8572 0x28f614e80be8ef7) (w 0x1852308c6110bdd 0x1ecc3a04a3f8b76 0x290624385648e83 0x21fa521c27904e9)) (q (w 0x19f43834a459266 0x291e18e88ca8e0f 0x13d41ec850d0779 0x155445e4a4989f6) (w 0x13d41ff83e89497 0xf6427c4a4d89f6 0x116c27c4a4f8a26 0xef426184c50aca))))) (q (q (q (q (w 0x1daa22dca4f1492 0xf7c2344a518f5a 0x22e424089a694a7 0x29560e48566934f) (w 0x189a52bc4cb0779 0xab2510c6fd1442 0x258c27c4a5983d2 0x186411685cc92c7)) (q (w 0x13341de4a5b8c2a 0x143428983bc94bb 0x29861f084fa94bf 0xc32531c5250779) (w 0x78c1a84a65855e 0x1c1c4a8859094cf 0x29a626283bc92a3 0xaa2521ca430c15))) (q (q (w 0x2312154c2ab03c6 0xd2a155c8c30ae2 0x18a432f4a6b8452 0x29be2d2866494db) (w 0x197c33182310b95 0x29ce3bf85da94e3 0x11824d2c4811349 0x88c1054a75890e)) (q (w 0x3a53bc30d0612 0xba41d047f38fe6 0x28a438d4a798746 0xe438dc3af0002) (w 0x4d407480e5007a 0x28aa514c1ad0266 0x602158c2b1056e 0x159a03bc07706f2)))) (q (q (q (w 0x3a53dc4f5098a 0x123c1de41dd83ba 0x15ac220856694fb 0xec41db852d14ff) (w 0x2a0e2d585909503 0x2a162b484050acd 0x2a1e476815b1045 0x198a544c3ff07cd)) (q (w 0x1392545c65f0462 0x4040cb4a8d935e 0xcbc36e4a8f8ab2 0x2a4416283089523) (w 0x1edc36446dd8dba 0x71c24685689523 0x19fc4a786509527 0x2a564ea87bc929f))) (q (q (w 0x4d254bc67f0a66 0x1c6a54cc03b0652 0xd7254dc4150836 0x1c0e0ab8a8f0e06) (w 0x66a54ec51509e9 0x125254fc2ff136a 0xecc2b28567037a 0xa7c30b4aa1876e)) (q (w 0x2a962dc861a9547 0x1d42553c1b7073d 0x14dc4a287519522 0x126438d4a9182ca) (w 0x14841de4aa98942 0x169430d4aab8a4e 0xc9c1c8865504f2 0x298e28f8a62955b))))))) (q (q (q (q (q (q (w 0x14da53ec48b14f9 0x7ba557c41902b2 0x8140fe800f047e 0x185c2f583bc9563) (w 0x55c0cb4ab3942a 0x1f2c0d187ee956b 0x2ae61ef84fa956f 0x27ba51cca3904ed)) (q (w 0x195255dc467005a 0xbfa55ec7f5064e 0x26ac3a6496f92de 0x19fa55fc2ff1357) (w 0x1cdc3c887c18f82 0x1b440cb473788b2 0x2b0e4da82fe9583 0x22c5084ac5832e))) (q (q (w 0x13944d7819a958f 0x26c64d881969593 0x16f42cd4acb821a 0x1f0c3a64acd83fe) (w 0x2b3e27387c38cfe 0xeba3dec7bd0cfd 0x43456747258e4a 0x19fc4dc876c959f)) (q (w 0x1db643f85a70b1e 0x266a4dcc46b0ac9 0x1d9c2c74ad1838a 0x2b4e306865e8ecf) (w 0x15aa3a6c7610e99 0x11ac2294ad58386 0x2b6634f87c495af 0x1bf256dc67f06be)))) (q (q (q (w 0x56440b46fd8e32 0x13cc01984f495bb 0x1194017846095bf 0xf84015846895c3) (w 0x8c41d14ae394c2 0x2b9e2438ae095cb 0xe72574c1c5073d 0xfa42794aeb853e)) (q (w 0x2b841f54aed95be 0xcc1854ae188c2 0xce43324aef806a 0x2bce28a8a7095e3) (w 0x65a57ac5150ac9 0x110c2b24af7821a 0x2b4c2b24af9888e 0x25a64b4867e95f7))) (q (q (w 0x24cc19381c30fe9 0x1e2c3d486050caa 0x169c2c74afd90da 0x2c063a484e495ff) (w 0x1992581c0df0611 0x2c162e0859b0446 0xeba583c1ff0b35 0xd41f3471f8e3e)) (q (w 0x168a584c5990b36 0x197a4afc59912be 0x67c2b54b0b8b72 0x2c3e11385ca961b) (w 0x14da588c1bd0fa5 0x2c442b64b1382ca 0xeba588c46b08e6 0x85c2db47238e46))))) (q (q (q (q (w 0x2bb258ac58f0b2a 0x5944354b178a2a 0x1d5e3b087569633 0xbfa56ccad90cfd) (w 0x1db443d4b1b821a 0x2c7656c835a8edb 0x2c7e43d8aff10fd 0xe723b5c9f30ed5)) (q (w 0x2a5429a49f386c2 0x132c2b54a958cfe 0xf242294b218ad2 0x2c961ef84f29647) (w 0x1642593c5b90c29 0x26cc2714b2983e2 0x2cb604581989657 0x278c0cc4b2f82b2))) (q (q (w 0x22c3e949e38116 0x11ac244893c9663 0x36e06d82e49667 0x81a164c1d70591) (w 0x162431d420783a6 0x15e60ec857885cb 0x90a120c1d50481 0x74c106424383aa)) (q (w 0xb1e0eb82c6841b 0x17222f7c5870bdd 0x16142e545c98b0a 0x173e2c285ce8b97) (w 0x28222e6c5850b99 0xe14522463b83ae 0x8260e982089413 0x28c23c7c5890f1d)))) (q (q (q (w 0x73411e4a3183aa 0x25263408948847b 0xf52318c5810c61 0xe9c1eb43d5874e) (w 0x10861d4842087af 0x16da2dac57d0b69 0x160431945b78afa 0xb0e0e782c28c67)) (q (w 0x7da15fc1cf057d 0x15fc2f241f78396 0x12961d584a48bcb 0x7e211dc1cd0475) (w 0xe9c1e941f98396 0xf461d383d087a7 0x15ca2bac1d10ae9 0x44c288457383a2))) (q (q (w 0x18462c386108a23 0x254a4a2c5551289 0x73c16049538d02 0x1b7600686dc8583) (w 0x2ac2522c5451541 0xea454d4aa183aa 0x2aa61d58aa89537 0x27624f1c55b13c5)) (q (w 0x27d417749d99426 0x2ac60d3894485df 0x2349c6930001 0x1a3400046958d2a) (w 0x1a3e34780008d1b 0x92000c6910001 0x1a9402c40258d46 0x1a4635880d680b3)))))) (q (q (q (q (q (w 0x35a351c6ad01ad 0x1b4c0ed40d78d5e 0x1ab636a81da8d4b 0x76a357c6d703b5) (w 0x1b6c0ed46b18db2 0xb7e37982de83b7 0xeba369c71d075d 0x1cb41fd43af8e42)) (q (w 0x19fe3e2867e87f7 0x1a1a36ac7c70d0d 0x1edc36046878f92 0x1a8e3db86a28d83) (w 0x9235dc7ad0d75 0x1eb406b40258f5a 0xfee3d683fa81af 0x162354c7910d51))) (q (q (w 0x1d8435e40598f22 0x1b0e3b086c28d7b 0x1aaa348c7610d21 0x1c6435f46ab8e32) (w 0x1b1638c86c48d7f 0x1c9a36bc7b30ec5 0x1ecc36f46d98f66 0x1b7e3d986e48db7)) (q (w 0x1ab2346c7b50d19 0x1ed436946ad8f6a 0x1b963d387748da7 0x1aba347c7a70d1d) (w 0x1e9c38f46af8f4e 0x63c480008de7 0xeba358c7890d61 0x1d7c35b43af8f12)))) (q (q (q (w 0x1c663af872e8d6f 0x1a4a38ec75f0e7d 0x1d7c39146938ebe 0x1a5638686948e3f) (w 0x3a0e9c1d3001d 0x76400741e183c2 0x7560ea800e83b3 0x3a0ebc1d7001d)) (q (w 0x215c00741df83be 0x1c86431800e8e1b 0x3a391c85f001d 0x219c0074727902a) (w 0x1cbe42d800e8e5b 0x7ba007c7d1001d 0x2c0f74007800e 0x3600681ee8017))) (q (q (w 0x15ca0f7c3ad0ae9 0x15ec0f74573875a 0x15ce2bd857283df 0x18422bac5830af1) (w 0x156457b45798886 0x1cfe2aa8a908c23 0x27ea3afc6811279 0x68438147618006)) (q (w 0x1d8e2ac8ace8e07 0x1c7a3bac9e90b1d 0x1d7a3c4c50309fe 0x2af23afc46b091a) (w 0x11823c8c4fd0a2e 0x64c22c47a7877e 0x1d244c7853909d2 0x1ef43df87c113aa))))) (q (q (q (q (w 0x1ece59589488f5b 0xd6a3dac4191645 0x1c0eb47b78dee 0xd9c1c647c58016) (w 0x1f2620c8a968f8f 0xe423e8c4470c31 0x179c52d4815864e 0x16b42d7895490af)) (q (w 0x1406f8a768b5b 0x217e350870e90b7 0x1392378c6930de1 0x1b22328c6511366) (w 0x56430847b78f6e 0x219e4f0819890c7 0x22c0ac893d88b2 0x71c0df87d3102e))) (q (q (w 0x1d5c55749b3833e 0x19c21449fb92da 0x2a46233846114ef 0x11ac24489330c11) (w 0x124c5988454952f 0x37c2554abd88d6 0x2bde0de8568959f 0xe42591c549091a)) (q (w 0x1c3c1c74b2b90be 0x2cde0a88186966b 0xb0259cc2190581 0x1c41b4b3b846e) (w 0x115259ec00b001a 0x2c64045886790ce 0x22c23988669633 0x2cfe041819890cf)))) (q (q (q (w 0x205c5a0c159151d 0x67c0e281bf0fea 0x2d160d388669687 0x2c0636585071601) (w 0x1ee24f9c30f13e5 0x155443a4b479412 0x2d2e0d189e29693 0x22604483cd08ad)) (q (w 0x14d25a6c3bf08a5 0x40c3284b4f82b2 0x2d46187839e8ca3 0x2d3e3de89d5169d) (w 0x21e419f83451679 0x217e42f838c96a7 0x2a3c5aac7510a69 0x67c0e287f502b2))) (q (q (w 0x267643c899c96af 0x19c00183eb08cd 0x2b845adc42916b3 0x13943a2839096bb) (w 0x1fd428383270202 0x6fc0dc893310da 0x138a3a2c19f037a 0x42c2288a9b0a06)) (q (w 0x1a745608199020e 0x275429c896d0e9a 0x26bc0ca4b5f8f7a 0x2b125b1c4e516c3) (w 0x3e45604ac58572 0x3e427c4b6589ea 0x2d0c0808b0096cf 0x2c060e287f5093e)))))))) (q (q (q (q (q (q (q (w 0x13925b4c2af12e9 0x2dae080896d0e9a 0x1392328c31d0ca1 0xf0454d4b6d8202) (w 0x69c5644b6f8796 0x18825b8c5070202 0x5645b14b738f2e 0x205c3e981010116)) (q (w 0x2d8e0cf81bf038e 0x6e440b815916bd 0x2dd60cf883510ee 0x138c2eb877f0e95) (w 0x127c20c83c90ae2 0x2de62b8887a96ef 0x2af25bdc08b16e1 0x217a55ec96d0e72))) (q (q (w 0x69c547485f86ce 0x1fd42838b6296fb 0x2a345474b63838a 0x217c4354a8d8202) (w 0x2dec3e94b7f833e 0xc9c5bf8817037a 0x2d8c4368b750fea 0x106443e4b63893e)) (q (w 0x6f459882ee96ff 0x67c5608159102e 0x13d41df80f910e2 0x21c45b1887309e6) (w 0x2d1c1b3886a85df 0x1d1440b8b0110da 0x1d1643f819f093e 0x6fc40b815916c9)))) (q (q (q (w 0x25a45994b31833e 0x21cc592887b1662 0x2904244887f0e8a 0x1594235856705de) (w 0x2904244874485df 0x15942b38b6310e2 0x291456e85388e8b 0x10644b68abd0eae)) (q (w 0x125c2b2887110fa 0x12c44ce888305de 0x25a64408879077a 0xefc1ef8b79163d) (w 0x2b0452880f909f2 0x205c0ac887d0f7e 0x19ea55ec19f037e 0xd843c58a970bbe))) (q (q (w 0x159c0cf8b470d42 0x21fc2b2848910da 0x25a45208abd1482 0xbbc263874510e6) (w 0x220c43c83bd0962 0xbbe4ce85671102 0x1f4c40b81571659 0x1d160cf81c7037e)) (q (w 0x2db2177c2ef10e9 0x13f43e18873093e 0xbbc28685210fea 0xbbe4408879077a) (w 0x190c1d182790c15 0x1e2c3d48655061e 0x21d2321c7a90c9a 0x56454642ef85de))))) (q (q (q (q (w 0x2d241774969902e 0x2a3624f887285df 0x71c40b885f10d9 0x15940cf8495148a) (w 0xc3c435899d0ace 0xef428f86350cc6 0x21b242fc2ef10f2 0xd841ca86a11446)) (q (w 0xc3c42f8ad30cf6 0x67c2b286350cc6 0x21e41de851f0ace 0x25ba42fc2ef133a) (w 0x1fd443480ff0572 0x2a5e18781c5066e 0x1a6e1c8869b0c15 0x169454b886d1266))) (q (q (w 0x21ac331865f061e 0x2904244887f0c6a 0x159c0cf888110be 0x147c4ce856508d6) (w 0x2d241778879077a 0x216a42fca7f05df 0x2cbc3e9485b81c2 0x24cc40a87f4933b)) (q (w 0x67c0df81b910da 0x1f4c5bd87f4902b 0x14d254bc1bd0372 0x1ef45af89d50a7a) (w 0x6f440a4abd82b2 0x21b41b38b46963f 0x121440a8745102e 0x122c43f867f0e2e)))) (q (q (q (w 0x151c2b2886b091a 0x21c4177885f033e 0xbc27d48159106 0x2cbe2d2861490bf) (w 0x21ec2d386430ebd 0x1e2c22983bf12be 0x21fc4b686a10e72 0x15d4235848b0832)) (q (w 0x220c43c856910fa 0x21d443882ef0a8e 0x2cf23afc81509fa 0x15c42eb4b3190f2) (w 0x2cf634a872a9667 0x15362a6854f0779 0x153e1df849709e5 0x13e427980df0959))) (q (q (w 0x2d7e2dd8598968f 0x18525b1c3dd0b31 0x185a5b2c40107fa 0x114a5bcc619080e) (w 0x1662219c433085e 0x10f42134b7b877e 0x2e061ba800a884f 0x13e25c1c2a30745)) (q (w 0x10bc2eb4b85877e 0x1b943c24b87886e 0x1e1634b87768dcb 0x166a06dc0db0295) (w 0x163a5c4c5a30802 0xf9427c4b2f965e 0x2e2e387839087cb 0x2a6a5c6ca7d0ad1)))))) (q (q (q (q (q (w 0xf242714b8f8216 0x2e4e13e81da9723 0xe7c0a6817d029d 0x2e34286856682fb) (w 0x2e5e1fe8b46972b 0xf745a34b998766 0x125c3124b9b8766 0x2e7e5cc856a973b)) (q (w 0x2d3a3afca850ebd 0x144c5cf4b4f893e 0x205c43a8b4f10e6 0x1d7c29d899f0a96) (w 0x1d7e440844d10f2 0xe4438f862d1725 0x16cc2d88a2d129e 0x21dc4368afd064e))) (q (q (w 0x1a840cf883510de 0x19fc38b87bf128e 0x5645aa8b2c8b67 0x70c40b853d0fa6) (w 0x14b424f81b916ea 0xedc0cf888310e6 0x1d144364a2d85de 0x25b44a3869d0f22)) (q (w 0x18542d2886b0f7e 0x1d162b188830bce 0xc9c3c885f70721 0x13f40cf886d0b66) (w 0x1efc4a385170fea 0x26722d9c67f0e2e 0x2c7c40b85b3038e 0x25b433f869d0e2e)))) (q (q (q (w 0x2054516874510fe 0x1134177842b10ea 0x1d7c0cf88831102 0x2a5c55e88168b67) (w 0x21dc4398875093e 0x67c4418881106a 0x2e642b247458ebe 0x16ce2d987450a26)) (q (w 0x152c40b853b13f5 0x16ce43e85b310ea 0x5340a780d901ed 0x1d7e4f084548e8b) (w 0x1e4635786e70479 0x166c2cc8035040d 0xc2c17082c8902b 0x13f4331486b861a))) (q (q (w 0x170c1de499d861e 0x146428783bc93f7 0x2a5e2df8598945b 0xf9255ec5bf16c5) (w 0xffc5844afd823a 0x148c1de4b558b32 0x110449c4b638a56 0xc1410349398996)) (q (w 0x13e42cf80310446 0x18dc19886608b3f 0x2e4e34986e296eb 0x1b7e35286df0475) (w 0x2e7e3df87990c41 0x2cc25d0c08b0e29 0x18dc5984ba3960a 0xecc1db82ee974b))))) (q (q (q (q (w 0x10e421d8af4974f 0xdfc1c08b309753 0x2e8e2f48ba29757 0x16645a6c46b1699) (w 0x2d1c4394bad8c2a 0x2b725d7c3bf0792 0x12344994add9622 0x182c2b385651686)) (q (w 0x220424f853915ba 0xbbc43a887d0832 0x2d1a588c879133e 0x2c444398af5169a) (w 0x1e2c34e87390eae 0x10642d986a112da 0x267c5d3887510fa 0x16e42df887f10f2))) (q (q (w 0x2eb2588c5b30b4a 0x2d3632f86371746 0x14ec56e8b7b08a5 0x1d5c24f87c90a72) (w 0x25b439c8b4d10fe 0x21d420c8b111102 0x1f262d9857510fa 0x267c1df8ad715e9)) (q (w 0x1f244398abd0b3e 0x15d443c896d0e72 0x199443a887d0832 0x17922cfc5b31622) (w 0x17d41258b150dca 0x175c2ee83f7086a 0x29443bd84530b1e 0x25b43df87bd0e72)))) (q (q (q (w 0x167c43d8571175e 0x21dc43e8419174e 0x220443a85b30c7a 0x17d624f8b908b3f) (w 0x14a43fa84fd16d5 0x1b9628a8873093e 0x21d4440859f0b66 0x16ce3e185f48b3f)) (q (w 0x65a3e1c46b0c31 0x104c3d347c981fe 0x2b760c6853495af 0x2b82588c3df0b31) (w 0x14d25a6c46107fe 0x1ab43754b6b82ca 0x258427c4287850e 0x18d453846eb87c2))) (q (q (w 0x25441b49618766 0xb4c3194097812e 0xef241bc6210c4e 0xa40a54b7b8c6a) (w 0x2d1a014c3eb0066 0x2e8e1d98b9187b2 0x1ca25d6c06508c9 0xddc5984baf8da6)) (q (w 0xa0434b4bb186f6 0x7cc2c84bb384fa 0x4340cd4bb58b5e 0x2ee61df858e976f) (w 0x2eee19b802d040d 0xe742d282790c09 0x6ec1cf4bbd8cc2 0x2f0619b839e977f))))))) (q (q (q (q (q (q (w 0x118252bc43b14ad 0x11f451b4bc38802 0x266453b8466946f 0x4344a24a7787be) (w 0xe961b083a4978b 0x29a25e3c41308d1 0x256c32a4bc98876 0xafe37782be92b7)) (q (w 0x12b2377c3f70b1d 0x37c5924bcb8986 0x257a5e6c3df09f2 0x2cc25e7c5990816) (w 0x1d343cd4bd185da 0x17041a4866497a7 0x2a5e1ed8a9697ab 0x1392103c221040d))) (q (q (w 0x2a3429c4bd7893e 0x1194233841307be 0x2f6624f84e2951b 0x2b225edc5a70c15) (w 0x13a2564c101093e 0x27ba5eec53313ae 0x2aea4f7c3d90dd6 0x1db25efc5a30166)) (q (w 0x2a341df887b0ae2 0x21c45d389a508ce 0x66404188790b3e 0x67c58f881702b2) (w 0x2e9c4d2899f0ad2 0x21fc43c859f10e2 0x1d5c33f84850e2e 0x1b96372888312da)))) (q (q (q (w 0xec43b6c3ff1521 0x269443e86e5151b 0x21e42cf8871174e 0xc1a372c88110ea) (w 0x1ee44364b1f855e 0x195c33d83611762 0x18540cf8279045a 0x267c2f385690c32)) (q (w 0x2e9c4d2852514c6 0x2f862cf887110f2 0x18641ef8bdf08cd 0x2f7e43c8ba7134a) (w 0x7a412d82e50cf5 0x14b458081c3054a 0x296c1168bdf10e6 0x15a42ba86190c2a))) (q (q (w 0x2694177899f0bce 0x167c4388879174e 0x2a344408be11106 0x21c45d389a50dca) (w 0xbbe43a88790b3e 0x170c372c66f0c29 0x21ca5efc565133e 0x205c54883d9169e)) (q (w 0x14ec4cf85470a96 0x269444082ef0aca 0x21e42cf8871174e 0x18dc33142ef90ea) (w 0x2d3e31b86668b3f 0x2d5a5f0c4d10779 0x5645a24b57893e 0x71c3fa88170fa6))))) (q (q (q (q (w 0x1a1443681c5037e 0x14944cf4be385de 0x2f8a5f2c56b0ad2 0x21e45f28b7f96fe) (w 0x1a04441887110ea 0x8b41d14be785de 0x197432b867b1762 0x17d44dd87b497d3)) (q (w 0x21f42ba8b0910f6 0x2fae440887310e2 0x24e42b1844317d2 0x13f42028a630a2a) (w 0x159a5f4c46b10f2 0x21c443c899f16fe 0x220c342886d17d2 0x2dfe177887f0d02))) (q (q (w 0x19ac20c8be30acd 0x1a04441865f10fa 0x3fc54f4be385de 0x2dfc2038be297db) (w 0x220c4368be717d2 0x21d443f86810d0a 0x1dd25bfc2ef10e2 0x21f41e485f50ae2)) (q (w 0x18542d285b910f6 0x14542f388731102 0x1dd643c84fd14c6 0x185443dc6750cbd) (w 0x2f9e4cf8be38b86 0x21d443c877517bd 0x5c052477590e2 0x1ca434b83d500e6)))) (q (q (q (w 0x194c36987250652 0xb2c314853d08e2 0x2cc433d853708aa 0x251c354898f1366) (w 0xa6c1cb858b13aa 0x1b3420c8279045a 0x186452d86c90d96 0x10ac2f38b2d10fa)) (q (w 0x1f4c52f808b02b2 0x71c43987f5102e 0x67c58081c5037e 0x102c4cf88810ad2) (w 0x21bc43b88790b4a 0x220c341886d106a 0x22021eac4fd05de 0x1a0c43685691602))) (q (q (w 0x297c439866f05de 0x21e41ea86150bce 0x2abc43e43d59106 0x56459686c913aa) (w 0x71c29d88170fa6 0x15ac2b2819f037e 0x220c341886d07aa 0xbbc43888750eea)) (q (w 0x2b945d843d596fe 0x2fac309860d0cf6 0x1434441868310da 0x13f45318563099a) (w 0x150c245846b05de 0x1336247887914fa 0x21c443e84191631 0x67c24987d308d6)))))) (q (q (q (q (q (w 0x21e453e85430ace 0x21d45bf83d5099a 0x133634f835c87ab 0x1dd61de84470c29) (w 0x20d60df8b57102d 0x2d0c365874916d9 0x19ec5d5896890fb 0x186430a822d0cae)) (q (w 0x21b4342887f0bce 0x15a424f819f10fa 0x11ec43987f51102 0x298c28a8529133e) (w 0x21d417788790a4a 0x168a4b4c4fd07aa 0x15d452d83df1576 0x2c044398a5f0bce))) (q (q (w 0x71c43a88791102 0x1a0443f84870ad2 0x220c341886d07aa 0x2a344cf82ef12d2) (w 0x220c340887f090e 0xf54177887912d2 0x2e8c41a887292d3 0x25a44cb88751102)) (q (w 0x21e44cf853b07aa 0x21fa4d9c9690aca 0x26cc436868517c6 0x25a42b28879133e) (w 0x2b5c27349b385de 0x1b2c4ea87490a6e 0x141c5a181010d92 0x1fd40ac89ef10e6)))) (q (q (q (w 0x1a0c43681c5038e 0x152c40b89b31106 0xbbc2b2853b133e 0x21e44b4899710ea) (w 0xc408f49b387aa 0xcdc2ba84f90b46 0x25843318bcd07be 0x168a4f7c63510f2)) (q (w 0x25843318a8b1776 0x11a441b856f0c6a 0xebc20983bf0f42 0x1d24282853909d2) (w 0x14fc43e89d50f2e 0x40424f86c90d96 0x27bc4398b43106a 0x2204258886f10ee))) (q (q (w 0x1fd44d286811106 0x205c43a8159038a 0x21fc342886d037e 0x265c17789b3090e) (w 0xbbe1ea887912d2 0x1a221eac47b14c5 0xd143324817857a 0x20de34987a2906b)) (q (w 0x173a437c6570c29 0x14d243ac40b045a 0x37c0e9487782b6 0xf8427c48798062) (w 0x220e28b84f890fb 0x9ca4b4c3271139 0x130c4b249b3846a 0x27be53083e109f2))))) (q (q (q (q (w 0x1a52572c09b08c9 0x1a4a580c15d02c2 0x159258cc15f02c6 0x10d42f24b438a9a) (w 0xd8c18f838c96af 0x1a841b38b3496db 0x34005883a966b 0x9a4103483b9126)) (q (w 0xa541374207805a 0x20ee003883a96ff 0x9ca5d5c29704e5 0x26c2344bb1851a) (w 0x28e410682769777 0x2fa601a827697bf 0x27c25f5c24304dd 0x130c56749f18202))) (q (q (w 0x14e44eb84e2959f 0x20ee449883a97df 0xe8a5f8c4890ad1 0xe7a5f9c29d0686) (w 0x2fde1ba8bf5867a 0x8325fcc375073d 0x7f41374bfb844e 0x2ffe12d861897fb)) (q (w 0x30060ac85550331 0x2cba601c1f104ed 0x29442c84b2f92ae 0x1f612e807c980b) (w 0x976279887909f1 0x301e0f1828d140d 0x13e2604c61304e5 0x3740eb4c0b9796)))) (q (q (q (w 0x258e4b18466981b 0x9da607c2030615 0x2f7a608c1d503a6 0x119c23283df00da) (w 0x298426184f89827 0xf7c2d14c1587c2 0x88c1648308982f 0x3066435820b03ca)) (q (w 0x247260dc2b90c49 0x2ebc1e84c1d9426 0x1e5c3124baf874e 0x308615c82fc983f) (w 0x160c2c28b111219 0x294c4b18ab89847 0x13ac4b2496387be 0x15ec51544eb8986))) (q (q (w 0x185448a43ad875a 0x13e2529c5850b0e 0xd2a55cc40b0802 0x198c54582e9072a) (w 0x2e1627e8b84984b 0x309e016802f0b45 0x166a58fc1f1163d 0x15144d24c298b72)) (q (w 0x1cf423c4c2b8ad6 0xf545f2473d8da6 0x30be1ed899e985b 0x10a2618c1f114c9) (w 0x10041f54c338876 0x30de1ff83ea986b 0x1ce03880731455 0x185261cc5710c45))))))))) (q (q (q (q (q (q (q (q (w 0x27d41774c3b8b86 0x30f6239860a93eb 0x208261fc10d09c9 0x20ba620c8a302ae) (w 0x1ba2621c8b102ae 0x2322622c23b0d26 0x1c82623c7eb0526 0x312648c800b000e)) (q (w 0x312e1478289000d 0x313614782890f89 0x2c00381d504dd 0x313e005800703a6) (w 0x22ac0058007107d 0x346274c51801a 0x314e3988454989f 0x1c005800d1085))) (q (q (w 0x106445e4c559182 0x31665c483e698af 0x316e46183c91175 0x3176114822304dd) (w 0x9b262fc5e9180d 0x9da630c2290446 0x29f430d4c638402 0x319e1cc827498cb)) (q (w 0x1ca629c41918a5 0x10642294c698072 0x15a4222818a98d7 0xd140034c6d8a92) (w 0x19745884c6f867e 0x15c444a4c71979a 0x30c222808098e7 0x6b43ea4c75817e)))) (q (q (q (w 0x106c20a8aa898ef 0xed42c28b0898f3 0xd141d14c7b8b06 0x13d456f811e98fb) (w 0x309c102827498ff 0x320e2ba859a9903 0xef2642c5290acd 0x9d2643c48d0922)) (q (w 0x3034644c02b0062 0x198c2058b0e9917 0x1941214c8d8cc2 0x78c62e8c8f84ea) (w 0x181262ec2290446 0x26ec2294c918b4e 0x20c1394c9389c6 0x325e53e8564992b))) (q (q (w 0x18dc32f4c998c6a 0x267c57d867a9937 0x19ec1748660993b 0x106429b4c9f8c6e) (w 0x328e3b5858e9943 0x12b45a3800507d1 0x329e20585ce994b 0x166a654c65d0462)) (q (w 0x141c3284cab8b82 0x32b62df83bc8ca3 0x32be244809908c9 0x2b841f5843b1521) (w 0x15341c0867a9963 0x32d619b83069967 0x25662b889590f81 0x32de45a85070ff1))))) (q (q (q (q (w 0x32e644e85070fed 0x173a65dc49f10ed 0xddc1cf4cbd880e 0xccc1d14cbf865e) (w 0x172a661c28f1983 0x1252604c4071812 0xc1a662c3b3076e 0x10045764cc785ce)) (q (w 0xdec1ce4cc989e6 0x1941374ccb8512 0xc1c06e82c8999b 0x17bc33d4ccf8616) (w 0x334e1db854319a3 0x33562b285790cf5 0x9d2609c09b1825 0x2aac4ca4ccd999a))) (q (q (w 0x2f4c3134cd78762 0x9d25e9c49f17ae 0x119a66cc22d044e 0x24ea604cc351812) (w 0x1f2266dc3b10852 0xd1c57447c98342 0x2c006872e99bb 0xd1419f891118de)) (q (w 0x337e200866498df 0x2252670c0610101 0x14344d24ce38b4e 0x297c2b54ce58ad2) (w 0x29f464382a699cf 0x102c207814e99d3 0x13644fb4ceb8b9a 0x15e612f857899db)))) (q (q (q (w 0x2c3a567c4ed159d 0x26404b4b0f8b0a 0x2fde0db8bf6812f 0x2c4a5f9c1c117e5) (w 0x343e24b138aaa 0x33be2418c3a8f8b 0x2f5a61fc559187d 0x7ac62f4bd78aa2)) (q (w 0x2abe2a98aae98bf 0x2cb23dac5530f69 0x10145cc4b2d8ab6 0x25de2aa89769733) (w 0x2d022fac5530be9 0x10145464b418342 0x2ede2ac8bb6951b 0x25821d6c1d10759))) (q (q (w 0x154c2d949618776 0x304e0018c128b67 0x3232622c1cd1889 0x7ac6594c8d9426) (w 0x2576340895c9967 0x219a559c1eb1565 0x15645b848678ab6 0x2fbe2a88bee96e3)) (q (w 0x2b225eec55117b9 0x15f42d64ac98aaa 0x27c62ac89f08b5b 0x1eb2649c5571925) (w 0x1a0432147ad8ab6 0x2ab63418aac8c87 0x48e09180050249 0x2e8a092c55117b1)))))) (q (q (q (q (q (w 0x7ac60345198a32 0x2d162ad8b4497b3 0x30225bbc55716ed 0x9642f74c079472) (w 0x1a3c35380909813 0x1a3e4558c508123 0x21aa353c02b10bd 0xa5c632485f8402)) (q (w 0x33c629e887698a3 0x2552679c5710b21 0x165c5fd4cf58bc2 0x313c5984597806a) (w 0xcbc1bb839c99ef 0x90a67dcc4f19f3 0x33f61378ccd04b2 0x313a67fc32f0739))) (q (q (w 0x164a680c333065e 0x7c413a4d038792 0xcbc5984d058106 0x161c30b4d078666) (w 0xf246494d098b0a 0x343622e85a29a17 0x2f62687c3e909f1 0x268613182571342)) (q (w 0x344610181fb140d 0x3232689c02b0615 0x336c1f54c8d8406 0x345e036868a9a2b) (w 0x2fba68ccc8d0615 0x346e23283bf0826 0x34762cd8b890b9d 0x12542b24d1f8aea)))) (q (q (q (w 0x34861d983b7098a 0x2aa691c09908cd 0x1b840fb40ab80e6 0xda407382de9a4b) (w 0x1e142da42df856a 0x303660683068b6b 0xc1a22dc42308b5 0x80c6414d27858a)) (q (w 0x347e1018d1e9907 0xe7c2b1856119a9 0x169c4984cd586ee 0x346084d299246) (w 0xa3c625800b1a57 0x343864d2d8512 0xa3c1448c4b0016 0x2c006872c9a5f))) (q (q (w 0x168a396c91d000e 0x106429c4c5998b2 0x34ce20c85dc9a63 0x13d269ac45d0141) (w 0xac0504d37898e 0x186269cc275199a 0x10643af4d3b99fa 0x333441f475f832a)) (q (w 0x4641844d3d860a 0x350624f86209a7f 0x4826a1c54914bd 0x2846964d458066) (w 0x340ec4d478526 0x35262c180070016 0x74a6a5c2031a39 0x353e0058d4d801a))))) (q (q (q (q (w 0x35463f5847311d1 0xe72385c6b10e15 0x2f0a6a9c345051e 0x193a5e1c5cb080e) (w 0x13bc0904d558b4e 0x35662838bd69aaf 0x1992689c02d1a25 0x34926adc407080a)) (q (w 0x8b468e4d5d8d5a 0x358608d83089abf 0x2aa6b1c203060d 0x193432a862d0256) (w 0x1e4c3c686ab128e 0x121c30d40ab8c16 0x159c115817c8257 0xe8a6b2c1c50746))) (q (q (w 0x28ba6b3c343038a 0x28be18e85070206 0x200a6b4c2b905fd 0x343f94d6b8aaa) (w 0x201c00388070016 0x2c003872e8fe7 0x25da6b6c911001a 0x7526b7c08b0da2)) (q (w 0x211a6b8c00d000e 0x2384006800b000e 0x35ce0ab8824908f 0x198a6bac19912ee) (w 0x35de1cf867b0abe 0x179c3078a630ccd 0x35de1ce8d770b0e 0x35da6bcc5b91029)))) (q (q (q (w 0xa6c57589cf174a 0x2dfc5984aeb873a 0x2c00381d303aa 0xdec31e8c1d001a) (w 0x1b2a5d2caeb06ee 0x19dc5514d778f32 0x35ee2b889008cef 0x2e942e2867715d5)) (q (w 0x19de5d285c50cc2 0x2d4a575c1651ae5 0x1c0e981d516fe 0x161c2f4800b001a) (w 0x159a5a9c345067e 0x170c32e8b7f933e 0xe4c1ca86170b0a 0x197464e4ba58cee))) (q (q (w 0x32762c286590b86 0x197c33d855d0c29 0x185c1cc85669ae7 0x32746b9865b0cd6) (w 0x19dc5a98677174a 0x2d4e20c873e8cef 0x9ba5d2cd09189d 0x29a456f4c9d846a)) (q (w 0x43407f880094d3 0xa5414d8bd09ae7 0x2f4655186170cf6 0x62c0c2805d00fd) (w 0xe642bc856880bb 0xb4121827280ff 0x26d43e44d7d8006 0x23a46bfc1651842))))))) (q (q (q (q (q (q (w 0x1ffc44588211146 0x115a6c0c55518d6 0x23740458d838ab6 0x223a6c0cd810fbe) (w 0x361648388a71842 0x1ffc44587c91041 0x361e2aa85390832 0x5946c4c1591035)) (q (w 0x27546c28d871b17 0x1cec39984850dfa 0x15546bf4d819b02 0x225c41689031aff) (w 0x360449488af1016 0xef417584d7092e 0x7c411183bf069e 0xc3c2ba859b0b32))) (q (q (w 0x36066be820c89af 0x2292104c2230412 0x22326c2c7f90202 0x361e6b987f70202) (w 0x135c1048cfd13e9 0x123c243846b0b0e 0x340468342098926 0x7140df85630412)) (q (w 0x19a403f861b0742 0x2f442c385e90bce 0x19c430b407f8cee 0x3a26bc3930413) (w 0x1c38649f58016 0x1c36486800b001a 0xa6c59881ed13a5 0x2a8c30b8615052a)))) (q (q (q (w 0x1fe26b807f0cde 0x1fe03f82090739 0x3122104cb4905dd 0xa5410444d7801a) (w 0x128c351407f80fe 0x1a8e07280fb057a 0xc0249ec55b1279 0x55c3e44aa3821a)) (q (w 0xde1df803697a3 0x312618a81a90719 0x306a41ac5c11069 0x55c58e4c1b893e) (w 0x2c40234d019352 0x161432f40b18812 0x1a0c4974d078b12 0x6a44044d8d8d0a))) (q (q (w 0x2cae18b8b2a9b1f 0x211a6c8c2930741 0xe826c9c3410692 0xf2422b4d958532) (w 0x299e0f48a6688af 0x2b164468d871589 0x357a6cbc5b10e49 0x7e26afc9870406)) (q (w 0x336468e4d99803e 0x104c5894cd98b36 0x367636d81f89b37 0x367e1a985f70bb1) (w 0x9ca6d0c77f0bb1 0x309c62c4da38136 0x369e04e8a329b4b 0x198a6d4c1610d11))))) (q (q (q (q (w 0x7f46554dab8a52 0x36b624986189957 0x212a266c4cd0cfd 0x15aa6d7c291051a) (w 0xa143ee4db18912 0x159c2a28c869b67 0x2c8c5558db58ad6 0x6943ee88231b6f)) (q (w 0x2004478819f0356 0x1cc0534db98352 0x36f61428c3c9b77 0x3e46dfc1f10605) (w 0x370e1bc884a9b83 0xd744d9c0831365 0xd0c4254dc58332 0x2fdc1d083a306f2))) (q (q (w 0x20c13a4dc7836e 0x7f46478bfc9b93 0x1b4456c8dc4991f 0x2a04175805c95b3) (w 0x31f46e14dc597f2 0x370e0df83a114f2 0x2fdc14782891095 0x7c41364dc79b8e)) (q (w 0x2fdc4114dcb8106 0x212c0d381a31002 0xa3c14982890fba 0x373e19f86629b9b) (w 0x1a226e8cc870ad5 0x11ec5554dd38212 0xdfc1c0884a9bab 0x376659688da9baf)))) (q (q (q (w 0x2fea6edc751155d 0x26942b24bfb805a 0x37666ec87dc9bbb 0x1a0c6efcc8511f5) (w 0x378e25a86329bc3 0x377a6f2c6db0d49 0x266c4d48de11656 0x22ec44688f10372)) (q (w 0x6e44cd4ddf84f2 0x32124d4c8f11352 0x321634188fb0372 0x1a7411a8c9512ed) (w 0x32140b2896d15b6 0x23e415c88bb11da 0x26a46ef88a5111a 0x70c6d988f69353))) (q (q (w 0x270c294899b1482 0x23c4680838d071e 0x55c1ad87010e1e 0xd9c44688f90572) (w 0x124c2b64c859176 0x236c59687dd0386 0x23ec47b85291482 0x1a7464286830d0a)) (q (w 0xd9c0ab835b0e0a 0xae445d89a91046 0x26a6452888d11f2 0x223445282b911f1) (w 0x2e763148b9c990b 0x1bec34e894511d9 0x361c18a88f91ad2 0x223445289a91002)))))) (q (q (q (q (q (w 0x55c51249a99176 0x170c5a7884a944b 0x267c294828d0522 0x1a1418789c311ee) (w 0x23c413c838f0716 0x12c34449c39176 0x2ad40cc81050212 0x5dc12786a502ae)) (q (w 0xd6c38286c30d3a 0xe3c1c683130622 0x223442488ef119a 0x12e0ab853b1176) (w 0x150c127c5c318c9 0x1a1447d88f7133e 0x28944e1804b0d06 0x22ec478854b1046))) (q (q (w 0x152c411404b93ee 0x12e45d804b06ce 0xd9c0ab87b717a1 0x12c400854b1046) (w 0x229464289a913ee 0x22ec6dc88bb111a 0x2e3428f85668097 0x62e267818a8d87)) (q (w 0x159c2b48521190d 0x1c3c3808a3a8f6f 0x371c0df8dc49353 0xe7c0e28ac49387) (w 0x28961bb82ed11f2 0x15e456281c50ad1 0xddc512867b11f2 0xe7c0e28800944b)))) (q (q (q (w 0x28925a7c30f063a 0x270c411815713ee 0xddc5a78dcd0526 0x23ec144828f1096) (w 0xcf457449c3911a 0x2ba656288f8944b 0x27dc2a58a87144a 0x22346e68b4f1386)) (q (w 0xa3c425837711f6 0x15e433d49c38512 0x270c4524c858ad2 0x27dc56249c38096) (w 0x68418e8c9591f2 0x208c6b381571002 0xddc1bd837d1096 0x23ec025888d114a))) (q (q (w 0x1a046aa4d019386 0x23ec5a78ae89b67 0x55c0e2819f111a 0x34041d081bf1046) (w 0x27dc452804b1386 0x1b463688b2c9387 0x1a5c392849d19e1 0x28ec303836b08ee)) (q (w 0x1b3437b89d5142e 0x2b145e883190d92 0x27dc0b288011046 0x16942158cdd037e) (w 0x23b40cf86610bde 0x19ec1cf88f90bbe 0xb2c1bb8637067e 0xa4c14487dd1096))))) (q (q (q (q (w 0x23bc4668279051e 0x19dc47b888d1092 0x229451d88f8958b 0x2f425a7c361111a) (w 0x2d3c382869d13ee 0x370c4118157111a 0xdec4258d671002 0x22944e18ac506ee)) (q (w 0xc3c64a488d8096 0xe841ce8cdd033e 0x370c4118157111a 0x12c45289c3158a) (w 0x2b161bd884a911b 0x212c1a285c70ccd 0x14941bb837b0cf2 0x373a5a7c8f1133e))) (q (q (w 0x267c2928c958c6e 0xc3c5744cf191e2 0x684678884b1996 0x2d3c6a98cdd1002) (w 0x27dc2a58823150e 0x22344e1804b114a 0x16541f985b68097 0x111c1de488d8b22)) (q (w 0x36a24e1c619142a 0x2d3e3528ae982ba 0x15aa082c1051ba5 0x15142a489a514c6) (w 0x15ac2a48a6299e3 0x12c4394d018ad2 0x36a631a8a368097 0x370e3118de30c4d)))) (q (q (q (w 0x2bda562c3771589 0x71c5f84af78926 0x270e26589c29b8b 0x373619883391095) (w 0x186430d85eb13f5 0xc1c6668c8a8bd7 0x189a4fdc203181e 0x33345f54c8b8ae2)) (q (w 0x19ea6e7c1fb17d7 0x317468f4dd386c2 0x102c3314d1f8096 0x377e5ba86370b96) (w 0x18c2583c231160d 0x12ee32786550976 0x370a218c4310bc9 0x14ac3324de18f4a))) (q (q (w 0x1772295c33b0b7e 0x378e2b887bd0ef6 0x379e17182e9060d 0x6e44cd8db71bb1) (w 0x2cd419388231002 0x376634188f10722 0x104c20c868b11b5 0x9cc10082351bc6)) (q (w 0x20c6ec827904ea 0x23cc4b6869d12ee 0x59445d88fb0d06 0x376602588f9114a) (w 0x357c30782e70cf5 0xc3c4fd8307199e 0x80c1c7839106c2 0x121c62c4d5f930e)))))))) (q (q (q (q (q (q (q (w 0x33f468f8c270c32 0x357c13c89fb04ea 0x15d41018b89133e 0x23d4350870f1bb2) (w 0x1a0c476804b11e2 0x347e43988bb11f6 0x3e4519800910d5 0x357e4bb89450106)) (q (w 0x36bc42585e90c2d 0x15c42c885a516ea 0x7c410181fb11e6 0x12c47c8d5f1bb3) (w 0x23d4452893f0d8e 0x1a1447b887311da 0x37a668f88bb0d42 0x22941c7827915b1))) (q (q (w 0x10641a98de295b3 0x1b643d283d11b86 0x16ac1f986a50d2e 0x23dc2b889590b22) (w 0x7c41018dd911e6 0x29444bb8d5f0032 0x1efc56084850f2e 0x2124477867f0f7a)) (q (w 0x12c47a88f90c7a 0xd941b188a502ca 0x229445d816515b2 0x23b468f8de90e1e) (w 0x7246eb867a9093 0x185414b82910cae 0x179c2458b8d0c32 0x298c294851f0a8e)))) (q (q (q (w 0x32cc52a4ad991e2 0x2de432c8493133e 0x36bc2f486170c32 0x2764198833b1b9a) (w 0x347c47b88f115b2 0x22ec42486850096 0x7ec667484990e6 0x21264fb884894ab)) (q (w 0xc2a56cca630acd 0x12444cf4d1f81f2 0x1ede0e187b69abf 0x212645d8db91091) (w 0xccc4258ac51b29 0x36be0258849065e 0xe7c1d1829d1589 0xb0a6d7c8491b5e))) (q (q (w 0x171444c42c38de2 0xeac27446f19076 0x9d41774db9874e 0x373613c808303e2) (w 0x34e0e780d30585 0x1842161c27f0721 0xdc26ebc10d1586 0x26c51c43718e16)) (q (w 0x376618886a48e17 0x260a6f1c5c70cc9 0x11a131c26304b6 0x19e4331440f881e) (w 0x28d44b487f69bd3 0x28d452387fa92d3 0x291e26c8d86946b 0xf4a6b8c00b1ae1))))) (q (q (q (q (w 0x246426b4deb8e52 0x1fb418b87d489af 0x109e03684269bdb 0x230a6f7c1d3060d) (w 0x22e445e88c50f6a 0x37ce20c893c9be3 0x30026fac6890f05 0x5945604ddb9bb6)) (q (w 0x340e0f88d029bef 0x19926fcc1ff199d 0x4344474dfb8b72 0x1a746004dfd91da) (w 0x1c00689f49bff 0x380631a866293eb 0x1f320ebc1d71bdd 0xea449e4def86ce))) (q (q (w 0x94c1b84e03874e 0x381e15c8b1c9c0b 0x1a4a704c3c90b29 0xc5c4754e0b809e) (w 0x343934e0d9116 0x1a3a707c00b000e 0x1c8a708c38106fe 0x384e0058007001a)) (q (w 0x385615c849f0c4d 0x23f442688cf12a9 0x244c46a89549c2f 0x271c1964e1990ba) (w 0x271e2f38b26865b 0x2b7624f8add17ad 0x386e0b1841f0a71 0x24aa70ec2551ae1)))) (q (q (q (w 0x219a70fc9270cee 0x22d2710c41902b2 0x388e45688b11aaa 0x38961bd83771a91) (w 0x389e1bd83770e59 0x34fa5fac37717e9 0xa9a06dc11901b6 0x2cb2153c1e503d2)) (q (w 0x2a1c4524d3f82ae 0x38a620f8058950f 0x213a715c29b0739 0x38b6006800b000e) (w 0x2482709c9151c25 0x59445a4e2f8792 0x23fc7164e319212 0x38ce198859e9c5b))) (q (q (w 0x264a4fac7e313e9 0x379c66749938666 0x38de60e87c49c6b 0x168a5dfc37d177d) (w 0x2e0271cc30509e2 0x2e6c4af4b8186f2 0x162c1ef8c23179e 0x21ac01a8c189c77)) (q (w 0x7946fc485b90b6 0x38f62c285989bf3 0x2d1a71fc3331bf1 0x39061ef8b25098e) (w 0x38aa721c3df09f1 0x1c6a64e2b86f6 0x169c4ad4d4d8016 0x391e1ef89649c8b)))))) (q (q (q (q (q (w 0x33460f4837719a1 0x34de3c78d3705c9 0x2a420c2c1bb0309 0xf7c4cc8619087a) (w 0x2aee55d8c168377 0x2a2601984ef1511 0x206c724c159114d 0x82e01a820a9c97)) (q (w 0x393655a89451049 0x7fc727c22d0b35 0x383e4148e0e83ff 0x2c2728c4c90295) (w 0xbcc52340b1804e 0x34be4868d2e948f 0x31aa22bc55708ad 0x1a146de45578aa6))) (q (q (w 0x36f62aa8e1a98d7 0x32426b2c3431ac9 0x34245034c918d02 0x16d62be85b4940f) (w 0x1b7a690c4c31a41 0xecc12746df839a 0x6d60da8db6849f 0x38822acc5591595)) (q (w 0x7a466a4acb8346 0xac60e782b099ab 0x1cda2f5c1eb0bd5 0x156c36847378aa6) (w 0x2b762a88adc8da3 0x328266bc3b519ad 0x15445e94ca18aa6 0x2cae3418b2a8aa3)))) (q (q (q (w 0x35ba4e1cd091385 0x1a0405545538aa6 0x235c09288cc8157 0xbc60543a7874e) (w 0x324448246a78d4e 0x302e12c8d7097a7 0x33fa6b7c5e90c31 0x3302153c377054e)) (q (w 0x40455a4cc1853a 0x15ac590852c99ff 0x229665b88a49643 0x62e2a2818b0acd) (w 0x32de3ef81a71005 0x30026dbc1a70f99 0x14ec3db4e1b8346 0x394e0d0882e9c43))) (q (q (w 0x15aa72ac1a11569 0x6846db4e579556 0x14845c64ab7956e 0x240272cc5671b6f) (w 0x396e2738bd70792 0x39764b6869d1ae9 0x397e2b3878f1909 0x1db62b5876d1641)) (q (w 0x1db2730c47308ad 0x36e4466476d9502 0x23d4283880a919b 0x2d860ac8b609503) (w 0x2bfa15fc001057d 0x203c55a857109be 0x20ba6dcc5070fde 0x2e92731c80d19fe))))) (q (q (q (q (w 0x264c177829514f2 0x202467f882a9327 0x22c2479c8f3115a 0x20ca731c8f71cc6) (w 0x23ec40888b519fe 0x399e23b871e9ccb 0x2faa4dfc379137d 0x2ca41834227844e)) (q (w 0x16440118bae9653 0x193c096864c9cd3 0x1e3435589470152 0x4b62398c3d0f26) (w 0x29c044815300e5 0x121435589d1032a 0x4b43c9878b0c5a 0x4b604584730c16))) (q (q (w 0x2d9a0a9c1590ebd 0x15c36f4195877e 0x11d623a8e668d57 0x71c6218b2d0fd1) (w 0x79452a475f833e 0x1e4e0ab835a8f1b 0x2d9e40781a11061 0x12346438a5f14f5)) (q (w 0x2fe61978bf894f7 0x2aee1ef84871575 0x282733c3330f19 0x2f4c4844e6b984e) (w 0xa3c6e74bd39202 0xabc4ab8b289cdb 0x229c6ac85510e96 0x169c45788b30ae2)))) (q (q (q (w 0x11dc4aa45519162 0x15466c2855092ab 0x1544080869d1c99 0x25522a8c69d11e6) (w 0x23d43ee862b0bc6 0x24d4194855111f2 0x23cc73185a7126e 0x154621a82d70d3a)) (q (w 0x1fe44078cbb1005 0x14ec2a888010fde 0x324430585df0cf6 0x71c3ab8279072e) (w 0x6fc73188f30b4e 0x18a40cf81c50d3a 0x1a3c67f87f28aa3 0x23d61bb8ac51c1e))) (q (q (w 0x251c4a485511c89 0x32442bf87bf14a2 0x39b447a839d04f2 0x1f0450b8e631996) (w 0x67c0e281bf11e6 0x2eba2a8c96d0d3a 0x30f42848aff01fa 0x1f744008571156a)) (q (w 0xfd46dc88f91046 0x10d42a888a51502 0x9e4648860b0afe 0x23cc2d388f5073a) (w 0x7140e38e631cca 0xbbc6658e6d037e 0x29444b6869d033e 0x14263e08a170f7e))))))) (q (q (q (q (q (q (w 0x398c7328e4511e5 0x21459e83d08aa3 0x2bfc36880fd01f6 0x2a1c55a8d750a16) (w 0x208c3ee88010ae2 0x24d449b8db911f2 0x15442d388a51502 0x71c7318e6511e6)) (q (w 0x14241878335037e 0x25b43df869d14a2 0x2d846ac4509833e 0x154614783a28a17) (w 0x383c29d8cbb1c59 0xe7c235837d0ad2 0x1a8418787570c86 0x1a3c26b8e4512da))) (q (q (w 0x32fc661884b0b4e 0x9e44b548a59382 0x1fcc23583350746 0x229427e85070ad6) (w 0x212c396870d0b4e 0x32fc4e08cc31c26 0x1652284c2ef0a12 0x125c1df86271862)) (q (w 0x1f12452c4f509f2 0x1245c948f39996 0x4cc41f81f701ca 0x3e408e811b1532) (w 0x2bfc2c888a50046 0x1ea435f893f0f2a 0x169c17986550f62 0x26923cac83d1142)))) (q (q (q (w 0x267c2b28cd50c72 0x3f4055483f9746 0x228c239812d01f6 0x1a3c67c8279107e) (w 0x1e5418783291996 0x22a445585a71cce 0x22cc2b8883d1142 0x17b433d40ab915e)) (q (w 0x1e3c194c37b025b 0x25f40eb45ed8d1e 0x1e5608e811b09de 0x11cc0458c531879) (w 0x1efc0f88c0491eb 0x23d445187950616 0xcbc67c8279114e 0x158c2af8a5f0bda))) (q (q (w 0x206c3eb85710156 0x22ac45988af0ff2 0x71c0e281bf033e 0x33ca055c5a71cce) (w 0x333c6b684d703e2 0x7c468f8e4c8bdb 0x157c5a347959406 0x177c3ca867b077e)) (q (w 0x33e466982791922 0x18a466585ed06ee 0x1a745288a17061e 0x1efc3e08e4512ba) (w 0x67c2d380ab12da 0x1c32055ce67037e 0x74c6688d2f137a 0x269425384c710d6))))) (q (q (q (q (w 0x399c2b284f508f6 0x24344f78a4f133e 0x11dc01e83fa91eb 0x14e424e89cd0b62) (w 0x297c232842b0826 0x1ca41eb88f50ac6 0x214480868d0d12 0x1a743ab81990106)) (q (w 0x3e407d80fd11c6 0x2b04368896d0f7e 0x248c4048a0f0fca 0x2154469890b121a) (w 0x6fc0cf84d90156 0xbbc28481c7038a 0x16540f88a328157 0x259423283bf0846))) (q (q (w 0x20c2b1850d14be 0x3e40cc83d7914a 0x23ac34e879714a2 0x25b43de87bf1582) (w 0x1fb42b881570da2 0x24c449588b51066 0x1424055891d124a 0x71c0df819f05de)) (q (w 0x47408d8d3c8157 0xefc2ef876687f7 0xfec69b84f90cf6 0x1a3c1bd8ccb0512) (w 0x22bc45985711cce 0xcbc41f8cf887f7 0x267c2b2846b07f6 0x229a1fdc8ab1746)))) (q (q (q (w 0x1f5c1fd88a31596 0x71c0df88af1036 0xbbc28480ab09fa 0x1e540f88c6687f7) (w 0x3e427c83bf1406 0x67c72e8e4d0106 0x1efc528896d0d3a 0x13f40df85a707f6)) (q (w 0xfee17785090156 0x238c34e8b3f11e9 0x2b04368896d01f2 0x229223bca0f0fca) (w 0x2b043cb8a5101f2 0x15c40ab87bd0f7e 0x24c449588b51066 0xbbc284847707f6))) (q (q (w 0x13f40e381bf033e 0x150c25640ab8156 0x13e427985670236 0x2bfc4ad83bf09fa) (w 0x135c2f68571061e 0x1efc52885a71ada 0x2704661870d0e5a 0xbbc28480ab197e)) (q (w 0x239c07c83d68157 0x310c3af8ab50332 0x24540cf81bf105e 0xf5e49385711162) (w 0xf5c65f89c11c25 0x1e5c5288e67125a 0x25b43de87bf0d3a 0xbbc28480ab1242)))))) (q (q (q (q (q (w 0x313c1998a548157 0x317c68483d799f2 0x2ae05582ef052a 0x152c1be8e5f0741) (w 0x11de1bd8d9487f7 0xbbc2ba8e671a95 0x2d469a45098156 0x9d44f68d6f005e)) (q (w 0x33e462785a3199a 0x161417782950406 0x142403f8e3f0aea 0xefc57f40ab8156) (w 0xc34070886a85df 0x16c6193880e8a13 0x17b64518df711b9 0x231445e8d311171))) (q (q (w 0x76c00c8e0a8ebf 0x20fe1e488e88f2b 0x12b41d984c31a1d 0x73c0e88626914b) (w 0x23d60368bac839f 0x2312486c49f1915 0x24d646188c912b2 0x2f5c273883f1245)) (q (w 0x22964528a4c907f 0xef2161c3250585 0x10f452d485790ae 0x2a4423083b10772) (w 0xedc23e885692ab 0xb9c171867a92d7 0x38458142c98592 0x283e62d88b8937b)))) (q (q (q (w 0x19ea52aca9111b9 0x15c46994a8186fe 0x2372562c8b9150f 0x369a2adc5550ab6) (w 0x6a43ff4b038402 0x2cf62ba85a29653 0x298259fc5551201 0x156c60a8005095a)) (q (w 0x23fa530c9f7023a 0x143534b618aaa 0x2e4e2aa884e8d4f 0x119a5d6c5551209) (w 0x267c2b24baf80ce 0x30562aa8902980b 0x3332618c5151a0d 0x144c5d14c5383e2))) (q (q (w 0x319e2aa890698b7 0x322e4b089a51809 0xc240f8830f12a1 0x2b3c25680e10a12) (w 0x38628684fd0b4e 0x25f427d811b1725 0x25462ad89f714c2 0x25f61cb82731691)) (q (w 0x117c2ee867b046a 0x2b3e2ad8413087a 0xb1404f878d11e5 0x3062479c3091396) (w 0x1194479809b0012 0xc9c5258dc5159e 0x1dec3d48707061e 0x2bfc3148769127e))))) (q (q (q (q (w 0x25441df84ef12a6 0x298452f89a50ad2 0x143427e8b610ab6 0x15c407085171ad6) (w 0x27dc59f8c67182a 0x175c3bc860281c3 0x9cc50447798cfa 0x292c193869b04f2)) (q (w 0x1de42ef867b12fa 0x19f4209806700da 0x67c244846b0b4e 0x319c60a85710ace) (w 0x269427984c7167e 0x2e4c5b0855b0aca 0x4646b58a610236 0x27dc5d680e109f2))) (q (q (w 0x1a6c5dd8b488d37 0x27dc27c811b1726 0x2eb40708a610ab6 0xc24174800a8d37) (w 0xb2433d81fb12ce 0x131c42d85091726 0x27dc53084a709e2 0x2a040e4477996c2)) (q (w 0x8fc0058cf90c72 0x2e9c666827303f6 0x13d408d81191726 0x1e2c30582790ef2) (w 0x2bfc3b3893f0bbe 0x15c434d83bf08ba 0x319c4fb867d182a 0x12242358b3f0b4e)))) (q (q (q (w 0x29842ad8565134a 0x2eb4070856716c2 0x156c62d8b61133e 0x145464540e193ee) (w 0x2d8462d80e11402 0x215a070c9f70ab6 0x145434dc50d0a26 0x2e8c6024767890e)) (q (w 0x27dc07084870ece 0x161c30a40e196c2 0x3842ad47798b0a 0x216e71e8bce81c3) (w 0x2f3412e81d9182d 0x2cc55d41d987be 0x2e5460b82030376 0x144c52b857512be))) (q (q (w 0x119c03381d90a2a 0x2984611899907be 0x156c4fb80e10b16 0x974243855a84bb) (w 0x38ec71c866291e7 0x13e42ba8951964a 0x308c1ef8a5f1c82 0x11ec07088f30b16)) (q (w 0x3864fb825d0ab6 0x292a12ecb071bf1 0x81c30c48f3838a 0x305c7238a77087a) (w 0x155444749539332 0x9e4137497d81c2 0x15562aa88a69413 0xc7418b88f31ad5)))))))))) (q (q (q (q (q (w 0x4ec08f48f392fa 0x13e4331803114c3 0xf7c7208bcd182e 0x27dc28a855b01c2) (w 0x15d44a98e3a9577 0x3416586ac92a7 0xf44144828f0e52 0x182c1c883ef1496)) (q (w 0x178c11a826f04f2 0x175c2ee8b930afe 0x119c2098423013a 0xefc5a48a9108c2) (w 0x2bfc5da81f103ea 0x286450b89370b22 0x1ea43d78717127e 0x2eb438385a70f62))) (q (q (w 0x254c59f85710ece 0x13f4286819f11e6 0x38433e85650ad2 0x319c5b089f719da) (w 0x30544be855b089a 0x3864fb8af51402 0x7c43c58a431691 0x117457f86f9127e)) (q (w 0x11ac4be867d077e 0x156c2438bad0b4e 0x125c51082fe87a3 0xf4427c84f301f2) (w 0x23cc4be85550572 0x27dc23d8a5f132e 0x30542b8855b16c2 0x27dc71d8b3f18ce)))) (q (q (q (w 0x3842438a010aea 0x2aec64543d18ab6 0x11ec52f899707a2 0x15d407084870902) (w 0x3865b0855b13ee 0x3841e8cc5b133d 0x3865b0855b13ee 0x1ffa2aac3d9133d)) (q (w 0xc214455b8a0e 0x39e07381328aff 0x222c3ea8c6b1131 0x1be62dc8b548cfb) (w 0x2bca383c5170acd 0x341c26284d1164a 0xff427947298a2a 0x1ec648a83bc8f5f))) (q (q (w 0x221a479cb99133d 0x6943e64937946a 0x22c3ef493f8356 0x17b40708df71422) (w 0x3845b545ed81c2 0x3fc18a8ba092a7 0x227c3fc87d7050a 0x67c0df81b9037a)) (q (w 0x1d444a9497d81c2 0x69441249f7928a 0x20740d087fa9403 0x28860d487ee9433) (w 0x1f42521c7511941 0x3844c947d18882 0x292e2e28af09327 0x29c255dc4910ad5))))) (q (q (w 0x3843504a719a0e 0x2b3e0df8d008d43 0x1542510c1a51441 0x124456a45518686) (w 0x22e40d587da95ab 0x22e434188ea95e3 0x242434188bc960f 0x277c6c688c6967f)) (w 0x288e1b38a2293bf 0x2d2607089ad032d 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(18,127242025229758921382625287),(20,569517707961641409315949715604),(27,6124994650490130194503),(37,14362787926),(44,128451098641342737766514699),(46,544755279439118145865691332752),(57,16616688715103144019930474951534026758),(59,58337054090517623562469515),(62,797222905616375946),(63,16175136961),(68,100949106390483070995275783),(72,193138594659002634868287946758),(75,113809252556943),(85,1116998822741934174),(88,114910240563337),(105,282270278373146871828672757766),(107,127242468005662085500534803),(109,534855084556336815274632355976),(112,95),(115,693273020434118520415205924886),(130,14351864157160289263626),(145,117659959230615),(146,12618090910408166268998),(149,132506722099376),(150,1098999269116313773),(169,2170450587824128617940608870432782),(179,1278107),(180,93698835389548385819475990),(190,66801121396443998319747208),(194,66498041368780108440174737),(197,959370085461631116),(202,118761684787223),(218,125354862911633),(221,8892371093253386789040),(231,203417369329699),(233,91819019944070),(234,94018043199622),(235,828762946549137542),(236,8523368657784717525126),(237,14905419600110310195234),(238,92918531571846),(239,95117554827398),(240,99515601338502),(247,194621209362531),(251,1324087979945549830),(252,1324114368224616454),(255,1040455771018895529),(259,100067437764751),(260,174),(261,1035937327380496551),(262,1035927981128999046),(275,1049435481946030249),(285,1342104577746755594),(286,1342130966025822218),(288,11678351531),(289,11544125578),(295,1121528813668868272),(302,127008761110697),(305,1121528813870096557),(323,277328793864097631546246447120),(339,8855306450726129352848),(340,1080969475564880016),(341,1035933475129811008),(344,2028404386284037923462673126735878),(351,1338782651207984607975840436797446),(352,282280554095039643588122443794),(353,96718788480624495413166097),(355,12215287987),(356,129757137494162),(367,1059711736720071219680811130905),(370,136355885252788),(375,13208765039629923311714),(404,1098999269116354733),(406,2434136759790973803798492227059736),(440,247606446115881701997610811420),(466,869295894964731965),(467,1540348726412509251),(470,29922832695026112912244742),(471,14794739153262386675778),(488,125359158386895),(489,12027736546106405347334),(490,1121521666105155791),(491,8412584592956764577964),(498,1040450275608019079),(509,1116998822540869789),(519,1049431081818857606),(528,12175328519691929477130),(531,130305953980587),(536,1639371844329496620),(537,12322848430735546228806),(555,12322888959833724805134),(557,8412683685344517996683),(570,122407908650548009959440401),(571,106114483224721),(575,1026937277300465809),(578,3547423),(594,12470404365078758055954),(605,931043344366741608341088698420),(614,4722789854223926640666),(619,98967590600818),(629,8412692696942356586638),(644,116010759012502),(645,20106906146111506177694160173532364814),(648,118211795427475),(652,136903627759817),(653,1026940026482163865),(661,1121523314298642585),(678,125359158263965),(679,118761684885575),(680,869290946692645017),(681,4722776353870404911121),(682,1026942225505444039),(683,12322906976431257542726),(684,3247018808627060539418),(685,7600743172038122463310),(697,194620672491619),(698,227),(699,1884387),(700,15906513073),(703,13691871367),(715,128106460790951),(719,136903694680245),(726,2454431560583041301546289728946210),(728,684613671464738873),(729,38689869442725882091987023),(730,297137347494716228791800496162),(731,13282196226605859799080),(740,1117024664621465768),(741,1080992019110232232),(742,1117020816129196200),(743,1117024664621220008),(754,1639371844329504812),(757,9187564032779745624237),(758,7600707147087380480022),(759,131957301805228),(762,103367400792108542938767439),(776,1288077325875019802),(792,1675403390463148084),(793,1675405039931916340),(797,16443138194),(801,1020120928945452853645913292880),(808,316949224343168704206558650393),(827,16712081601),(830,911196412064095052748571549750),(831,28992077918),(835,1819525176011653184),(836,14351864145614343323654),(837,8486466158039661658246),(838,14499438098204019736582),(839,98967590600762),(840,129660319644891343849947155),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,3449143),(845,74962293182703810020827344),(846,3514655),(847,3547451),(848,3383424),(849,1032476752738894219592459296787),(850,14315123789751604543522),(851,118207567487111),(852,3481873),(853,30225912763214154443350056),(854,14499591230488700059682),(855,14647165183078376472610),(856,14794739135668052885538),(859,3318037),(861,3449113),(862,3514649),(863,3547417),(864,3416349),(865,1121528813669023904),(866,3547421),(867,3383583),(871,1121530462063755417),(872,576504185160417297),(873,14499591248083033849922),(874,1801510777502171200),(875,3187043),(876,3187015),(877,3186983),(878,68915892985502365178314899),(879,30225285546889652440727562),(882,132506722214096),(885,972895730972352647),(886,11437526296992653131814),(887,13208332681419164295238),(888,75264229273503114548084790),(889,14647165200672710262850),(890,3383607),(891,3416379),(892,75264524642109967430238414),(894,3547447),(896,3383611),(897,3210003717241516040217),(899,120960708771993),(901,932341341543014539),(902,1035926881885814886),(904,316949224343213728106459562016),(905,96216797241383),(906,316941062212147251711582584846),(907,3547457),(908,3318091),(909,2028448957264014187361744988487686),(910,3318097),(911,14942313105852063088706),(912,80273610948722),(913,1080944184179867760),(914,15052993570294320398402),(915,702641815480746012),(916,75264487703579776154984648),(918,1116991675178483832),(919,80273610948714),(920,3023183),(923,4722776353871411855374),(924,3514703),(926,277328795044833386145847509058),(927,3394610777814538125334),(928,3187027),(930,534854176828936409132123234440),(932,3449175),(934,3514711),(936,2842911),(939,3514715),(943,104579684319966602952441882),(944,64685206127272410331078795),(945,576509136654090295),(947,8892366596801189044431),(949,2941263),(950,9150548945243297022104),(954,72846340947973834312122568),(956,16175112400),(957,3416427),(959,3481963),(962,13318999609771288756258),(964,122408203798455938494070850),(966,101167352111273),(967,136355885293748),(968,262473513392650549699564290058),(969,1414163272303001629),(970,16616688715104353277841031299877453839),(971,3416435),(972,3449203),(979,114363102478407),(981,13909421554458692288560),(982,38688983926947801589170246),(983,972895731106586825),(984,1080980472493310064),(985,2454458798286921186300601679102022),(986,100949254004974105169363023),(987,125359090770065),(988,4722789856972772868128),(989,1116998273120780461),(990,27918336094),(991,28186771550),(992,28455207006),(993,132506990280785),(994,1026919683100868776),(995,96718788228419618752167965),(996,10551960978765352484889),(1000,132505983885488),(1017,810742502202212376),(1034,8560329705972183711912),(1035,963152109616575732607795412998),(1050,1121523315305357481),(1051,13761568335255637671942),(1053,819754099772031030),(1055,846820507706309895975540023318),(1057,864771402066083904),(1059,927840490828922958),(1060,14362869846),(1061,963869287847886934),(1063,80273610948698),(1065,7822338331537795268742),(1067,74962293182703809685225672),(1069,9150666051479267909830),(1071,824254949143756935),(1073,10551947485560401297437),(1075,4169319985712998858769),(1077,100616455241874),(1079,9187582063123053093072),(1082,1117024664621359281),(1083,104575551798932480008347677),(1084,116009685147786),(1085,1121526614914212056),(1086,972895730904776839),(1089,118210788794518),(1094,891425031574052344718489354278),(1106,8486470661086043586694),(1126,1540348726613663766),(1145,125359158386897),(1146,114363102224523),(1158,111829881547431942942285874),(1177,864786795631353905),(1178,69520318754077916061499430),(1179,9150449851754151936057),(1180,125359158403281),(1181,113813011112078),(1182,2914918868503589240846),(1183,85771571175457),(1184,2629919),(1185,1035913683047817277),(1186,1288079525166710806),(1187,3449209),(1188,13872496542763753201752),(1189,15435874331),(1190,3088695),(1191,4722911482202540408888),(1192,4949502224333669549936963355074711),(1193,1558296054712647739),(1194,9150670554527931424966),(1195,3481959),(1196,38689869460746878073749542),(1197,4722911475605470642232),(1198,4464634545523806421080),(1199,74962256293719262832951494),(1200,1121528264047395029),(1201,8523422700980246069390),(1202,8412692695292820635790),(1203,103915594293390),(1204,1116992773347090489),(1205,74962293182703809349656776),(1206,28723642462),(1207,4722789852024635015190),(1208,8855139778499468304443),(1209,792328777972380189047449387040),(1210,101167352135703),(1211,1288079525166710798),(1212,7637848342013284106256),(1213,113812742217870),(1214,48665057093650849093599287),(1215,118211527385238),(1216,2629947),(1217,1121528814205984944),(1218,12876277769596593307714),(1219,1044962122311065775),(1220,68311392898444387619962934),(1221,136904768422041),(1222,132505648357536),(1223,3481935),(1224,125907034644600),(1225,1085473625350701216),(1226,132505648308384),(1227,125358822776992),(1228,1040449725382910154),(1229,125358218412185),(1230,136905572950073),(1231,15302631624),(1232,74962292998031483535220909),(1233,87971198615630),(1234,125358554357967),(1235,954878032853188672),(1236,11843327642267988451354),(1237,2810167),(1238,1292563883072208918),(1239,2810143),(1240,28413003779752411122581526),(1241,96768767647759),(1242,2547999),(1243,1292563332980850710),(1244,14765719633),(1245,2810191),(1246,116010826260627),(1247,869290946961080477),(1248,106114617548960),(1249,1085489020795486384),(1250,1040432131183337622),(1251,1121528813870252237),(1252,819743103379947574),(1253,824241204979908742),(1254,14315123807345938333762),(1255,1085473625686343855),(1256,3383631),(1257,132506453778641),(1258,3416411),(1259,2842967),(1260,136905372663992),(1261,968388282987126926),(1262,1117010363989803073),(1263,136355549544577),(1264,2744607),(1265,2951834874649145196561),(1266,132505111470256),(1267,1085494517078286505),(1268,2941271),(1269,1544791853705510950),(1270,132504104575136),(1271,8412683685340961161351),(1272,3247018808625516978190),(1273,106114683740217),(1274,810742502202146832),(1275,3394610782212584636438),(1276,1040432130981970062),(1277,1040432681274704047),(1278,126450683011155),(1279,85769557909565),(1280,85767947296801),(1281,13208413754460270542886),(1282,972895731307430035),(1283,9150670557827942449320),(1284,96218677297201),(1285,869295345141883022),(1286,1035913683047768091),(1287,8486466157489234174016),(1288,576512431497592846),(1289,16711983288),(1290,132505715417264),(1291,3481969),(1292,864776900563173409),(1293,1116994424628682904),(1294,113812742193290),(1295,6494024117452704669832),(1296,85772108046369),(1297,124524082079556089770410013),(1298,106115490029721),(1299,316932297315501120111107112986),(1300,3122240455364105195389349438561857214248787978),(1301,2028404384168011861222355525255174),(1302,1121521666105204940),(1303,38690090808156164995727385),(1304,11879669898),(1305,96218408665226),(1306,1116998270905163831),(1307,1085492868750647503),(1308,96218677321870),(1309,11585073225236054728730),(1310,58336906516558436010918024),(1311,1085497268072218825),(1312,132505916866767),(1313,10588913034053053702170),(1314,1080982672120594589),(1315,83568722632727),(1316,8412683686994054316182),(1317,1121528812863414441),(1318,8486470663288824971398),(1319,118211393167510),(1320,3449191),(1321,15369633904),(1322,936860885967388750),(1323,1026942225639629000),(1324,8855301946026721869968),(1325,74962293209726508034818248),(1326,1103507267595632840),(1327,125358889951436),(1328,6826115050925536198790),(1329,136904500256972),(1330,100616455241779),(1331,1116998273120706712),(1332,68916926151810173283926151),(1333,7084382990303170535576),(1334,136904768684149),(1335,136903694680169),(1336,9187577558973267247304),(1337,1914089222441615402),(1338,132505044336838),(1339,1040449725382910156),(1340,106115020226720),(1341,8412683686441143943313),(1342,132506453704913),(1343,14497194144),(1344,1099008066215911581),(1345,13208377720165357658150),(1346,14765596832),(1347,109412029908202684592807978),(1348,119310837670039),(1349,136905573990569),(1350,14564319433),(1351,1288077324331466777),(1352,114363102494918),(1353,120960037953681),(1354,4722789871818260496410),(1355,1121523315976560841),(1356,693282995252667918627511648273),(1357,2028466290842674116885172300431366),(1358,136903627784342),(1359,28411823044005510519111694),(1360,69823878608786598065922194),(1361,1396163716999208998),(1362,1121528813870252208),(1363,869298094524833945),(1364,2028466291749516060052333485178886),(1365,125358889861273),(1366,7626978365443625745080110658355225),(1367,12765628834750780792861),(1368,10551947470165225160721),(1369,8892375597952793968813),(1370,10551960980964577091606),(1371,85772108693537),(1372,128107534688406),(1373,118760745992337),(1374,1121523315976626377),(1375,1544765462205054998),(1376,576512431497625622),(1377,1292563883072307222),(1378,7342742365850772844723108072390698),(1379,4722789864667475001361),(1380,34759975017706602023297038),(1381,4169446095851568209937),(1382,1085494518957400233),(1383,1121521665501044893),(1384,125358218682521),(1385,9187577559523492823249),(1386,118760745934993),(1387,114363101438023),(1388,1121521666306441376),(1389,4722789853673566847002),(1390,856757874586225719177231654945),(1391,118761685926023),(1392,8486466158589753508040),(1393,968389382498762887),(1394,936862535503962251),(1395,132505044336775),(1396,14351864159359312551942),(1397,10469466139),(1398,8486475169637500305608),(1399,109413756493959),(1400,927847086018904097),(1401,75264635363109006095343816),(1402,136903963369680),(1403,132505916383377),(1404,15906570445),(1405,9187577559523492856024),(1406,1040450275608289415),(1407,13208413754460270772294),(1408,15089733922307694616582),(1409,932345739924816007),(1410,1121523315976634537),(1411,1117005970171502670),(1412,8560329705974331457736),(1413,1121530463808970968),(1414,14497218593),(1415,1080992019110232231),(1416,1044962122311327951),(1417,1558296054712582203),(1418,7302553858654636807934968194465862),(1419,9187514494833246453960),(1420,14942272563556993163270),(1421,1396163716999209010),(1422,4722789854223926706202),(1423,101167351095335),(1424,9150548945242827260056),(1425,13758603409),(1426,1040450275608510671),(1427,1121528814205984976),(1428,927825091357057057),(1429,4464535439940503601184),(1430,1288072926284955665),(1431,128457260727661745998151750),(1432,98967724851368),(1433,13355960682703672369226),(1434,38689094508320405579890717),(1435,8117414157133615824923),(1436,2312442300053332916468614301057042),(1437,18943669405368483423012558906721632274),(1438,15503769766),(1439,136352327802970),(1440,1288079527045734425),(1441,1026939476256555165),(1442,4169319985712596197393),(1443,118761685942470),(1444,2066283055127843782678),(1445,2951834874648943869969),(1446,8486479672687237652682),(1447,2028404386283927211470834052063238),(1448,106115489857593),(1449,32342160285471893740584982),(1450,8560329705974532849870),(1451,1639371844329545772),(1452,69521130771167260804972683),(1453,69521130771167260872106184),(1454,8486466158589753524424),(1455,1085494518957547718),(1457,1121521666105114777),(1458,132506990485703),(1459,85772108447777),(1460,101167351095319),(1462,96718788228419618550841369),(1463,2028466291749552967052931537059858),(1464,4464503924086947323918),(1465,1878064824006230098),(1466,136904768413877),(1467,284758853980834210783664201807),(1468,132506990485680),(1469,1121531012692148424),(1470,1288077323928805393),(1471,125358822719648),(1472,8412584596254762442891),(1473,1085473625417711761),(1474,118207567044679),(1475,1630361895557636173),(1476,127008761258150),(1477,15200693613226860347424),(1478,1085492869287542944),(1479,16617195862012337906097615701350211602),(1480,972895731240788169),(1482,1085492869287567520),(1483,972895731240804553),(1484,14430118089),(1485,127008090284233),(1486,1666466566462398514),(1487,4722888963654916227154),(1489,118761685901513),(1490,8892141388229699272872),(1492,136903627743435),(1493,1085463728873414798),(1495,936862535571259531),(1496,1085463729074946190),(1497,123616834470152191827386402),(1498,13208413748962376736809),(1499,1288077325875019790),(1500,1612398074985767010),(1501,932356186829086859),(1502,7464543302034975121872213387386988),(1503,106115221397649),(1504,1121502422705299616),(1505,8855486620551492485288),(1506,10551947485560669921312),(1507,113812742193227),(1508,1026942225236975816),(1509,14564352146),(1510,1040450275608486035),(1512,10551960980966120595481),(1513,111230326070596805665177648),(1514,1121523315305160857),(1515,12618090910408166268950),(1516,9150670557827942441133),(1517,111225898316026437949849648),(1518,27808651550416138681237526),(1519,8486322025257252274310),(1520,1103507267864068296),(1521,9187564037728085082313),(1522,136904500183200),(1523,9187564041576711389392),(1524,896312544523829383),(1525,96768768704678),(1526,28411823044005510519136270),(1527,27506309415048039130251290),(1528,120960171901073),(1529,106114214731921),(1530,106115020095641),(1531,106115020071065),(1532,869295345544462493),(1533,1049465169229701263),(1534,1040428282691272873),(1535,1085497266528559277),(1536,1288079523354746894),(1537,96218677100583),(1538,125358822785224),(1539,576949579437753854169768378502),(1540,131957301805227),(1541,1067478468093370536),(1542,6789226069126523469958),(1543,1040432681274695830),(1544,788210208669253766),(1545,7933036814229268979851),(1547,1040455773166624934),(1549,111829918476942290041921591),(1550,15369437304),(1551,1878064824006098994),(1552,11437499272096421175334),(1554,75264635255000071962632344),(1555,127008760782983),(1556,1121528813870399654),(1557,8412710711890353062045),(1558,1121521666105139360),(1559,1040456873080905927),(1560,16711983319),(1561,14832722058),(1562,1049465171377447046),(1563,1035947225669755014),(1564,13651113095330943262770),(1565,1121528814205796553),(1566,111225898279992691517685777),(1567,1540279456911474743),(1568,113260167282715),(1569,131951865233435),(1570,19949416044135956002979846),(1571,797233348962942992),(1572,11806492703664571342873),(1573,8412584591307564245127),(1574,68915892971992665942253714),(1575,8412526042313250930856),(1576,8892375604000107913361),(1577,96768768434215),(1578,864790096045736000),(1579,864749957629435968),(1580,8523413693231168536710),(1581,14430101705),(1582,12416573609),(1583,1117025214175502509),(1584,833262149740863630),(1585,824254950485901447),(1586,1085495068847669424),(1588,136123913954124955811270482328714163101705),(1589,13577312602188029632529),(1590,923341288442667156),(1591,1121502422503882858),(1592,75264155684704447117074579),(1593,8486321992267675230262),(1594,435806883542358030672054009992),(1595,6715263390865646919705),(1596,2028466291749516073564784185065478),(1597,127008962691278),(1598,1121502421899878560),(1599,7969961829223346929810),(1600,1040455770549117063),(1601,127558852468911),(1602,1098999267975372960),(1603,125358554357905),(1604,96768768532615),(1606,75264635363083714307678375),(1607,1040428282691289257),(1608,13577348635934797389872),(1609,26599578134329822517215302),(1610,136903694753973),(1611,1085492869287575764),(1612,9187582063122516246744),(1613,136904768684213),(1614,96768768655403),(1615,1121526065158389941),(1616,12765628834750780792858),(1617,1508763056686776390),(1618,69521204589671502350762184),(1619,1117024664621359272),(1620,131957033476281),(1621,1121523315976298665),(1622,9187528014429429596364),(1623,113813010899089),(1624,69521389052606440527167622),(1625,1099008064873668765),(1626,1121502422369714342),(1627,83572548124705),(1628,9150404799260976144438),(1630,1117024664621293736),(1631,106115154485408),(1632,869295344739156113),(1633,869295345141883040),(1634,1080981022584717456),(1635,1103483076057931942),(1636,8597218685024632193230),(1637,106115221545133),(1638,96768768655499),(1639,101167352152230),(1641,1099010264769462444),(1642,9002952466407603216561),(1643,132504641339545),(1644,74962256293718159898493070),(1645,113812943519882),(1646,136902151209113),(1647,1121515067961565368),(1648,918845935957803149),(1649,8486321995566612815926),(1650,8412706208841018761376),(1651,1026938926500774048),(1652,68916594078870756385980584),(1653,614088687900872197106937569428),(1655,1121528814205788361),(1656,9187505490932324892829),(1657,13208386729564038815782),(1658,153825742750172195952898288667683769876514),(1659,1026919682899542184),(1660,106115154485424),(1661,68915892985501815422681256),(1662,130303940485286),(1663,86441664482177448709169177),(1664,1121521665500774557),(1665,13208620915095327400015),(1666,96768767614991),(1667,16711983320),(1668,16175112368),(1669,31133086873891927057096778),(1670,8523413690482456576143),(1672,614091105974070521880817033383),(1673,101167351849095),(1674,69521130766659259036942470),(1675,69521130766643865874161798),(1676,75264635363083714307678358),(1677,4219253764885110406635521900691482),(1678,9150666051479267508390),(1680,1080981022718935184),(1681,936862535235526801),(1682,1765440743427858438),(1683,828762948898177171),(1684,1117019159076413545),(1685,564555066033151200969620537478),(1686,8412584591307564245134),(1689,13355924648408021327914),(1691,1117027412192166038),(1692,7600851288121161212048),(1693,1085481871218172070),(1695,10551893426970166534161),(1696,13651113095330339184727),(1697,1026942225639727261),(1698,963879731866034322),(1699,564562924715097516459835867270),(1700,124806650757288),(1701,74962256293718160435437736),(1702,1026919682631073959),(1703,8412526040113757872262),(1704,927820695726858321),(1705,1121502422705234089),(1706,113643749955257346237980728),(1707,8006783227888810475654),(1708,103367622207080622914215958),(1709,136903225057464),(1710,247604330274300416515931127814),(1711,125359158337681),(1712,968375087236792467),(1713,1040432681274720431),(1714,118760209195161),(1715,106114684625049),(1716,11437499272096421175318),(1718,98967590600810),(1719,132505111232685),(1720,1026919682631098536),(1721,117657945169943),(1722,10552240223384739512334),(1723,3039519),(1724,75264524642109965081100456),(1725,1035891143395270746),(1726,792729753228730503),(1727,284753714275001728556503113753),(1728,69519950035413761051132071),(1729,1504246261309030414),(1730,117657945194519),(1731,117659959230487),(1732,85768014348315),(1733,10469728283),(1735,1035911484024561697),(1736,869298093920878737),(1737,9187406391946964574286),(1739,1010195646232350740450671951938),(1740,1324114368224616471),(1741,1558357077675171899),(1742,1751956332824813574),(1743,7342512083313423121744144143638577),(1744,1914089222441812010),(1745,932341891634380939),(1746,8523413693231168536719),(1748,9187582063122516156623),(1749,136905573728409),(1750,132506990280849),(1751,117658482778198),(1752,118761148645521),(1753,13872496542763753201720),(1754,1026939473034977425),(1755,8892357585203887341721),(1757,203543699298603833271004418297796624095009789440016390),(1758,1558304301049856011),(1759,1396207697397170198),(1760,1396207703839662130),(1761,112443752355270242096021554),(1762,120960172171409),(1763,7896075754493575372886),(1764,96768768655375),(1765,792729753093464079),(1766,51680335159311),(1767,824255500577505449),(1768,1026939476524662929),(1769,134156258082877),(1770,1026940026079535257),(1771,3209985700644520198170),(1772,960671696029278924051612762146),(1773,32342160285471891928621070),(1774,1026941675816779983),(1775,75264487744095128357609640),(1776,123324084731801904668377138),(1777,1121515067961442473),(1778,10884029392041627942946),(1779,103916131229862),(1780,1121517817747185848),(1781,14462706763836066160646),(1782,9150404794861318774800),(1783,5756032705081943482384),(1784,100953792367942524675424320),(1785,32342123337935601178722318),(1786,13466420430076284846086),(1787,4722789871266356789270),(1789,1121528813870317752),(1790,117659958722583),(1791,1932094270068727822),(1792,136903694917816),(1793,355821206349496334),(1794,269901153960467280018316476444),(1795,38689869402176441069002778),(1796,13208332681419566997542),(1798,9150512902143969075257),(1799,810742502202245148),(1800,103915124400186),(1801,1080962878159519856),(1802,111829881506892948957519927),(1803,27203930336646697224339496),(1804,594245071879327059109264850984),(1805,1288079523153321998),(1806,1026919682966642856),(1807,106110926061674),(1808,125354594410589),(1809,931005871798895127404382470200),(1810,124807523311784),(1811,1116998823144915064),(1812,1052281375515744511888757719051),(1813,132504104665261),(1814,98967590600794),(1815,8855473044873370263623),(1816,16643981339),(1817,136903694672053),(1818,103916198355110),(1819,6789212565475876470904),(1821,9150666051479267893455),(1825,1040450275608486038),(1826,38690090848697360352739384),(1827,69823878775441777262977166),(1828,3892551707),(1829,10469457947),(1830,10552240223384739512342),(1831,1040455770616176806),(1832,65289853522526062416937096),(1833,1080949679992348697),(1834,10551960980964375732246),(1835,1026935077941280921),(1836,1085492869287116953),(1837,846820504349002472911067013142),(1838,5755960663430689718286),(1840,100949475365900790123339790),(1841,708174245916323503652739989536),(1844,487301631484064890391735115939970007236679),(1845,8523413688828961087626)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2386822,get4 s2386822 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2386822 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b607681130291 0x1a925b0c3bf13c5 0x1a044734b6b8642 0x1a044934b9391d6) (w 0x1a044824ba19256 0x71c55d4ba79212 0x249434089209577 0x19243238a28975b)) (q (w 0xa4c5f98c4e979f 0xd6a5f9cbf51382 0x144c4cf4bf582ca 0x25c64b888c6982b) (w 0x286260cc9690721 0x290c0cc4a199442 0x6dc1a74a4381c2 0x13142658aec9847))) (q (q (w 0x322e0d58b2c98cf 0x231265dc08b0fad 0x2a52668c81d1bb6 0x124c49f4a9581c2) (w 0x3292676c19f0ad6 0x2e6a633caed18ce 0x372a687c54d1a86 0xe440cd830104f2)) (q (w 0x38438b84850dfa 0xc3c1578a269a3f 0x289e1018c0f061a 0x66a0cbc0e1032d) (w 0x384271419b81c2 0x666070819889c7 0x14da0cec0e10339 0x38429a453781c2)))) (q (q (q (w 0x14ce07085328a6b 0x13a2273c0e109cd 0x38427244e981c2 0x14e6070853889cb) (w 0x114a22ac0e108a9 0x38422c445381c2 0x28460708a1088b3 0x2a7a38ac0e10e29)) (q (w 0x38455a4a9f81c2 0x25be070896e956b 0x253a3d9c0e10f65 0x38433f494f81c2) (w 0x1efe07087be8cff 0x25b23dec0e10f79 0x3843e0496d81c2 0x194607086508f83))) (q (q (w 0x2b0256dc0e115b5 0x3840444ac181c2 0x10ce07084328113 0x256243bc0e110ed) (w 0x3845cf495981c2 0x2cd60708b34973f 0x1f224aec0e112b9 0x3846ba47c981c2)) (q (w 0x2c760708b1c9a5f 0x2caa5e8c0e117a1 0x3843dc4b2b81c2 0x34c60708dcc8f73) (w 0x2b1a266c0e10999 0x3845f64ac781c2 0x34d60708e0697db 0x54a69ec0e11c89))))) (q (q (q (q (w 0x38472e415381c2 0x35ae0708e5a9a87 0x398a6bac0e11c99 0x38472a4d8d81c2) (w 0x33fe0708cfe9b2b 0x23324adc0e112b5 0x38405548cd81c2 0x24d607089348157)) (q (w 0x20fa3afc0e10ebd 0x384285483f81c2 0x26c607089b08a17 0x318a070c0e11bed) (w 0x37fc4b64c638056 0x14942478be29b4f 0x2d6a5f1c919133e 0x121c30c8ae1087a))) (q (q (w 0x372e14a88809b73 0x2d0420987510a6d 0x376e48c899e9b9b 0x11941df808313e1) (w 0x121c21e8df788c2 0x2eac4404df9833e 0x135c1bf81c90166 0x19dc33d825b1462)) (q (w 0x171432b8b4d16b2 0x37e430a8619164e 0x298c29488f9101e 0x29042b48af509fa) (w 0x28c624389191bb6 0x30ec2e1887b1481 0x21ee2438a310a4a 0x28c62928be30ac9)))) (q (q (q (w 0x26c25f1c9191809 0x84c59d4c058202 0xd6c1ae8593062a 0x1c5c34f89570716) (w 0x226a2c9c74f0e96 0x3e40818b3b8612 0x2fbc2508593107e 0xdfc171883102b6)) (q (w 0xd8412d84d70596 0x67c20c867b0792 0x195c32e82791246 0x24a445985a50b8a) (w 0x18645938be5120e 0x14a42f3880f0c2a 0x23e45f184fd14c6 0x2324518899f15ea))) (q (q (w 0x23a448b89190cee 0xdfc26b459390f6 0x2a2c5698cb30cf6 0x147c247854d0c6a) (w 0x822518c91914fa 0x23e26fcc08304e6 0x824664826f1a06 0x27545288539092e)) (q (w 0x37e422a87330e6a 0x22cc26b815b04ae 0x19ec48382e90832 0x198c56985a50c26) (w 0x248c494865f1516 0x23a44cf86351616 0x147c247846b10f6 0x28c4418891914fa)))))) (q (q (q (q (q (w 0x1d3427345938b26 0x21ee55f84e48e6b 0x29f24f5c9eb09c5 0x69c4f84a318b06) (w 0x340e6838a7c957f 0x11626ffc28d0411 0x1f62651c3c91946 0x29ac30e4e07834e)) (q (w 0x2b840018c328c3b 0x26bc2744a6b9962 0x9c61388208935f 0x66a658c10310f5) (w 0xb41064e0b93c2 0x275429a402d84e6 0x2fec1394e398d92 0x37a42b24bfb84de))) (q (q (w 0x65c4a28d889bd3 0x22c70584569b13 0x24b447489231aa2 0x66a705c7eb11f2) (w 0x2dcc3644e3d8116 0x1a9e01586a696e7 0xd2a0cac1951b05 0x311c4404e3f85da)) (q (w 0x271e24589c69c83 0x1ca624087291349 0xc3c13c89fb0411 0x1592722c38f071a) (w 0x198a726cca908ba 0x333a72ac331198e 0x270c2b54e5b8406 0x35861628d609cbb)))) (q (q (q (w 0x1822502c11b1409 0x47443e4e5f886e 0x398e4f08d8290fb 0x1faa55ccab90b95) (w 0x55c0cc4e65850a 0x39b6114878c9ccf 0x39be00180090241 0x2c2a5ffc5e917fd)) (q (w 0x97c5524e718c6a 0x87c2da4e73964e 0x4cc06481968b6b 0x28f426b40c981f6) (w 0x5ee1bc837502f6 0x135a51ec2931101 0x31273ac343067a 0x220273bc1491272))) (q (q (w 0x2aec2a64e799b22 0x67c73c4e7b8ace 0x5ec11784d69cfb 0x5ee0cf8e7d06ea) (w 0x38c3b180370e41 0xdd426b82c70446 0x60c0c28075016e 0x15a464384cf0986)) (q (w 0x226c52f88f909fa 0x298c49886810156 0x2464591819f1cf6 0x103451e80c2806f) (w 0x5ec01b855d0a9a 0x1a0405581231436 0x39ec531893114be 0xde48c8b23033e))))) (q (q (q (q (w 0x124c061840d1641 0x297c01b892d0546 0x2c8c0cf8e7b14c6 0x270c2b440379232) (w 0x39e203ac2a30926 0x103451e80c502fe 0x298c52f8b210ad2 0x2464591819f1cf6)) (q (w 0x48e242867e816f 0x60c0a8817b833a 0x321c0568939099e 0x40401b8083016e) (w 0x24b4340880f11f2 0x298c4988a5f00ea 0x67c48c8b231cf6 0xa3c4404037977e))) (q (q (w 0x1faa056c4d700eb 0x2d9c4078037034e 0x111c6e58618806f 0x24642b585691556) (w 0x20c205bc037033e 0x159c2a681518346 0x124c53e87eb0a42 0x67c48c8cd7016e)) (q (w 0xa2444040b7806e 0xe8a0c2c3a102ff 0x390203ac19f00ea 0xdd4206c8310346) (w 0xe7c12d807509ae 0x1d61c2819f0746 0xa6463681510fd5 0x2aac73a819f0726)))) (q (q (q (w 0x54601b81431232 0x68c3f58e770f6d 0xe8413083791062 0x24640a1814702a2) (w 0xdc03a8e75033e 0x1d5c6cd806e828f 0x25b4058803f0e42 0x241c0b3814901c6)) (q (w 0x1fac64384d3098a 0x22cc16388310346 0x2464130825706f2 0x15ac0c2853b033e) (w 0x24c434081470ace 0xd0c1a3833d1cea 0xdc0cf8075066a 0x39d201fc0b7125a))) (q (q (w 0x5ea03ac03702fe 0x68c3f580bf0106 0xde4459883102ae 0x1a0403a83a104c2) (w 0xd1c73a813f1262 0x2dc4968037033e 0x103201fc03f01f2 0x67c01f83a3070a)) (q (w 0x1d45fb80ac80eb 0xfc1d1839f04b6 0x232201bc037033e 0xfe3f580370356) (w 0x24640d281b51061 0xfe01f80371192 0x203a03ac7170cfd 0xdc464803f0352))))))) (q (q (q (q (q (q (w 0xfe3d18630806f 0x482056c1a70ff5 0x26ec2fa40b198c6 0x80c2d140b788ae) (w 0x38e24f8a94817f 0x375a0a3c9af0339 0x375a0a8c2b902ae 0x127c29c417f8572)) (q (w 0x9862398b4a830b 0xb1e29c82391551 0x532206c7510a71 0x1fa40e180410676) (w 0x2cb407c880d1132 0x1060cb8b4110c6 0x53629c8419124d 0x1ec40e1848d0ad9))) (q (q (w 0x10440687e9133e 0x10648a8b41165a 0x1792223c57516a9 0x12140cc44c39bea) (w 0x1c69544d38e76 0x398c71e45e58016 0xcec0e446318116 0x29043bc83d08e43)) (q (w 0xf4452047a3890e 0x1a1442143d19a0e 0x119c23080670e46 0x13cc27c80df0dd6) (w 0x15544ef8d07134a 0x277c68389a50aca 0x7a466945558f46 0x25444ddc34b184a)))) (q (q (q (w 0x198c09d8a8b0aea 0x390c1dd89970c6a 0x15543d189df12c2 0x1e8e5ff82a48aab) (w 0x2cf24a8c5150aa9 0x1e3c33d4a3d84d2 0xa9615281e917fe 0x186430a85bd147a)) (q (w 0xef41ef8e470bce 0x144c3bc8857133e 0x25444ef84870a1a 0x1a0c44f45558aaa) (w 0x28fc4aa4951916a 0x121c3bc899f16ca 0x24925a5c9df1482 0x2cce49589311666))) (q (q (w 0x2d9e46486831261 0x277c520866f1695 0x269c34287b09697 0x318e31a865e934f) (w 0x35c2695c8f50485 0x198c1748a8b04ae 0x345a6cdcc090cf6 0x90412180030136)) (q (w 0x17a412b867a9a2f 0x24b434288c89b97 0x22ec24f88bc9beb 0x30be6178a909c83) (w 0x398e1a483411ae1 0x82273ac4870ef1 0x5fc4434e7797f6 0xb4137417f9192))))) (q (q (q (q (w 0x179c2e18b5c805b 0x39e630c8aa50c36 0x183c32c8a6b0cf5 0x29ae73c85c30b72) (w 0x29044cf866f19dd 0x267a677cb4b1cea 0x15942a38a9119be 0x315266fcb4b03d6)) (q (w 0x267a73dce130d0a 0x337c73d81e71bc6 0x167c67785651696 0x152c2b587211696) (w 0x37d266fcb4b0aca 0x1b244ea85351c82 0x337c443886302b2 0x155445d88bd103a))) (q (q (w 0x67c2b2854b0a76 0x2a4266fccef0ad6 0x2d2c6f1c65f0802 0x151c66f86850f62) (w 0x19ac67785650a86 0x1c843314cdf8aca 0xeec4cb8b4b0c6a 0x337c240847b134e)) (q (w 0x198a720ccef089a 0x26ee31a8a8b1376 0x37d473ec2b91161 0x67c331830f1bae) (w 0x18d444c83bb132e 0x269c5a58e411886 0x113466f848108f6 0x33bc342855511ee)))) (q (q (q (w 0x39fe0dc89ba9c83 0x14144c2c9850a81 0x1d2429c8bd7085e 0x2ac436486cb13aa) (w 0x22c424f816513ee 0x6e440681011bea 0x1fa44828e4102da 0x1a1447b88d51226)) (q (w 0x265c0cf84b10aaa 0x120423d89a70776 0x27de677844d19be 0x181c1df80bf1265) (w 0x1b343a48a1709d2 0x227c24f8ab10d96 0x32cc2ba85df1bea 0x39fc2d283311cf6))) (q (q (w 0x258454586630cbe 0x1f645a5863508d6 0x22ec08088bd118e 0x265c0dc87fb0aaa) (w 0x120423d89a70776 0x27dc677844d19be 0x39064fc82089267 0x82273fc49f1be9)) (q (w 0x67c0bf4e818406 0xeec4cb889f0e42 0x22ec331830f1266 0x2d2c31a855513ee) (w 0x11ec2268481134e 0x227a0bfccef19be 0x24cc40e817f02b6 0x277a0bfc9f7117a)))))) (q (q (q (q (q (w 0x1a0c46247218a4a 0x1a0c62a49339256 0x2a340bf49f78e5a 0x337e13b82089697) (w 0x77c0ee81e113ed 0x204434187fa83bb 0x3a0e24f8cb099df 0x1862742c9f11021)) (q (w 0x179c22581b900fa 0x1f64cf83bd0a5a 0x67c04189f10ff5 0x112c3418e848897) (w 0x13f4004807d0a42 0x20c53a83bf02fe 0x267c2b4819f08ca 0x21242438e751696))) (q (q (w 0x26c104407d8aaa 0x119403e81dd0897 0xef203ec48715ce 0x121c28f8ae1138e) (w 0x15540bf8b4b1cea 0x11ec4d3407d80fa 0xef24d3c44d03bb 0x1ec63d886851182)) (q (w 0x1a1445d8df70ff5 0x67c29484fd0aaa 0x1ec44d383b917ca 0x2d2c4ef817f0a3e) (w 0x67c6fb4ae780fa 0x2f9457388f7101a 0x14a44d387b10772 0x155403e89df0a3e)))) (q (q (q (w 0x1f65a5817f09fa 0x195c2e287a30cf5 0x11f42f38e790c2a 0x2d6a3d1c17f0aaa) (w 0x277c4d3c96b090e 0x163c2f985d695cf 0x28744ab877f077e 0x2b2427280830e96)) (q (w 0x37d424f85710202 0x15a43fd8b59033e 0x13f4463852907aa 0x22f42aa88bb0826) (w 0x5fc03e8a571186 0x2d6e46088c51696 0x31540e486571501 0x179c14682910c2a))) (q (q (w 0x14a453185691b72 0x1f452b8555090e 0x23041048b4b02fe 0x15544608ae716b6) (w 0x269a540c07d1696 0x2d2c2aa89df123a 0x269e540868300fa 0x17943f980831591)) (q (w 0x67c27e81c906fe 0x39e414682911092 0x2b9e2aa89a702fe 0x38b45adc37f0391) (w 0xa4432b867b15ce 0x39e43d18615051a 0x295c2aa85290b26 0x298c21e8be51696))))) (q (q (q (q (w 0x1e8e03e89a702fe 0x1d3c24289451161 0x20346fa810117ae 0x67c3d188f7120a) (w 0x1a1427e855517ca 0x269c0bf85291502 0x1e8e540868514a6 0x1e8c0eec48703b9)) (q (w 0x2d2c0bf844d0a3e 0x5945f747a3934e 0x1a0c40e49a7893e 0x269c4a84a539066) (w 0x119c1df8b671092 0x277c59f8067090e 0x15541db851f0852 0x1f4209817f09fa))) (q (q (w 0x16f415286189503 0x168a152c9df0c2a 0x2fbc1df8a1d04d2 0x15d45b3849f02ca) (w 0x1864152884912a2 0x2aac52b843d0846 0x2cfc2968e75090e 0x5fc27e855513be)) (q (w 0x1e8c03e84131696 0x1a1444f42a59502 0xe040e445bd9162 0x74c33d8b5b001a) (w 0x16642d186570b82 0x15d4294845f184e 0x5fc5318423087a 0x2b9e15287a300fa)))) (q (q (q (w 0x2d6e41786851039 0x2fbe45e86851209 0x2b9c4b283bf134e 0x298c4e38df50b7a) (w 0x1f4209817f09fa 0x21241528a810f46 0x39ea152c5690aaa 0x7b40f381eb0ef2)) (q (w 0x11340ee42a5854a 0x1ec20eeca811696 0xa9452b85470ef2 0x2d2c03e8a8103ba) (w 0x1a143fd407d82fe 0x5645f7417f901a 0x22ec34288f683bb 0x2fbc5648df4854b))) (q (q (w 0x30141df89650106 0x2d6c0bf81dd054a 0x145428f8a63138e 0x6f40cf856509fa) (w 0x155603e85690386 0x186429680b31c8d 0x14b61d883b70bce 0x1e8e1df8c0519dd)) (q (w 0x1d242728e7f17dd 0x7740cf8a8f0d96 0x5fc08081bd16b6 0x1454152807d0386) (w 0x122403e41dd89fa 0x2a0614b8208934f 0x314410449c39386 0x27764ee88ba95cf)))))))) (q (q (q (q (q (q (q (w 0x1ec41dc81dd17c9 0x277c4d387210a3e 0x151c6f1899e83bb 0x7742b28d070cd6) (w 0x18620eec9a713be 0x269c03e866f1502 0x1c864d3856503ba 0x28b461b857f1699)) (q (w 0x12146c4457f9522 0x2bac3a788a70f63 0x21ac6c389b109ce 0x30dc10580050066) (w 0xa5c0598467077e 0x1d9c4248db90542 0x1edc3908a8d09fa 0x6f40cf81dd1cea))) (q (q (w 0x2ce03e89a70ad2 0x2a4442481650f45 0x14b453b8b3f12a2 0x15a40cf80b30aaa) (w 0x39d44d3807d0f6e 0x270c39084fd03ba 0x1f44d381dd0e42 0x177c597874a80fb)) (q (w 0x15c41e48b770bea 0x8e411b84c28167 0x11543b5859083bb 0x9cc137808303e2) (w 0x164468284548417 0x1df43c08a510e72 0x24ca150c5711a66 0x106415044c394c6)))) (q (q (q (w 0x1f45318b068543 0xa8411a820a8a5b 0x2d9a105c4190ae2 0x298c49242a18b26) (w 0x2cfa2aac8c30d06 0x130c150820b14c6 0x122c684852d08d6 0x1d2e15c8cb08e43)) (q (w 0x1a0c4b4889d1022 0x1fec49b874a8efb 0x168c688877d110e 0x212424f8c93077e) (w 0x254420c8a5f1556 0xa842aa85b9167e 0x14b439085750986 0x13f468486170b4a))) (q (q (w 0x1552390c48b08d6 0x10645aa8c930792 0x2cfc1508575093e 0x7b452f84c31092) (w 0x13f403e8b0713ee 0x342a3a5c48b08d6 0x38b43868419093e 0x28c442386f91ada)) (q (w 0x145428f8c9f1092 0xa34148874b0b26 0x13f403e87210c26 0x298a390c55d08d6) (w 0x1d2e24587210b0e 0x297c306807d088d 0x111e24587210b0e 0x15541508b7713b9))))) (q (q (q (q (w 0x1d2c52f8b3f088e 0x161c2ef852d0986 0x82424584fd0e42 0x1fec0818886888f) (w 0x2044081889c8917 0x2542245c48b0d06 0x1d1c4ea853902ca 0x127c261852d0832)) (q (w 0x2cfc28689dd0542 0x130e28f83b70776 0xefc390ce810b45 0x2f5c09285550916) (w 0xa842ba84c30bea 0x148429689dd167e 0xeec1db850d0a3e 0xbb4663448b89fa))) (q (q (w 0x130e1018de70cf6 0x1f543ec8b2b0fd9 0x7240b685408a5b 0x212437985170eba) (w 0x115424e849f07de 0x380c4ea898f0a72 0x1b24366893d1486 0x67c20c8b2d0116)) (q (w 0x94c125835c893b 0x1df64b489368e97 0x1f458388bf0939 0x246c24e47819266) (w 0x1f458387810d06 0x28fc1de842b1266 0xa5c29687790916 0x15a40cf861904f2)))) (q (q (q (w 0xa344fb84c3088e 0x186430a822d0412 0x2d5224ec447167e 0x130e1de8a5f0816) (w 0x151c2f381650939 0x1de4245807d0986 0x127659f8951088e 0x144c2aa80b313b9)) (q (w 0x2cfc24e88570762 0x13f43bc89330aea 0x2c1c150848b088e 0x7ac4fb448b80fa) (w 0x122a24ec1ed03ce 0xc541c544c394c6 0x14b64618809112a 0x1d242968975107d))) (q (q (w 0x14e43ac87530e2e 0x10641bf82e3141a 0x240448f88ad13fa 0xd8403e88e30e1a) (w 0x379c51d88968a5b 0x1d3c0ad81f10d3e 0x17d4457882d13d6 0xf241b080b3093e)) (q (w 0x3e4184888e8aab 0x1d341c584e7062a 0x163c3b8876f0e2e 0x240c45e88030ae2) (w 0xdfc1b083c90aaa 0x27a441f438b85c6 0xc240f880f90b22 0x21ea2aac2e31bce)))))) (q (q (q (q (q (w 0x40c18a85f58572 0x127c2b885551116 0x237447287ff1146 0xe2e03e838b1172) (w 0x211c6b680b31c59 0x19ec5ff852d0716 0x169411686570cba 0x186430a819f04f2)) (q (w 0x1be42a385e717ca 0x1de442485750986 0xa8424585150a52 0x2ce22384fd00fa) (w 0x2cc150c1650b79 0x111e34289208717 0x1d1c4ea838b0a71 0x37d424f84fd09ca))) (q (q (w 0x277c28a82a50832 0x111c461438b8166 0xa94080838a888f 0x277c294817f0a2a) (w 0xe2e0598bef0166 0x1f445c868511cd 0xe2c34289268917 0x2312261c0b30916)) (q (w 0x130c059848b0716 0x152c0de85668167 0x1fec71085348717 0x1d1c24289d51682) (w 0x230424f8bd70e9e 0xe2c5ad8df502b2 0x31e422a44c38166 0xf043a4898f09ca)))) (q (q (q (w 0x18c436586cd0796 0x2d6a296c08b0336 0x67c0d185670a96 0x130c3ec84730a5a) (w 0x231c42088bf0166 0x155656588c48987 0x267c2b381b916b6 0x22c05b84470a56)) (q (w 0x37d446388c108e6 0x221c05981010ff6 0x2de4ef84c3021a 0x1f643db8ad5133d) (w 0x130c08087fb016e 0x231205bc8c10166 0x286408085bd16a6 0x14ec4cf8ad502fe))) (q (q (w 0x111e059838b1182 0x275403e8e7f0ebd 0x1edc0bf8b410d92 0xe2c5ad8159088e) (w 0x231a223c8c10166 0x130e22387d90aaa 0x57c3ae85410a69 0x115420a8a9b0de6)) (q (w 0xf2c20ac9d5131e 0x18c436486cd09b6 0x40428285010336 0x130c5ad81b902fe) (w 0x22fc0598567033e 0x11cc05b88b71082 0x111c3ec808b118e 0x300426d8e388987))))) (q (q (q (q (w 0x2d6c0d1815904c2 0x22c261853b0a96 0x231c05b84470fb2 0x111e335865e816f) (w 0x267c2a18b470802 0xa9446080b30987 0x2312295c9df016e 0x65c366898f0aae)) (q (w 0x13d427980f9077e 0x159423580b7054a 0x2cc2958567033e 0xefc5a3455582b2) (w 0x321c3ec82610b7b 0x2dc15288c71182 0x564059852b0aca 0x1be603e875e84c3))) (q (q (w 0x8241018ccd1085 0x1f2407c888707ca 0x1be43ac8485032e 0x129c05e81c302fe) (w 0x125c1308cc512c2 0xa9403e81590aaa 0x67c2b289df016e 0x2de059852b0ace)) (q (w 0x231c43384191189 0x2d6c0de87d9033e 0x2cc2958567016e 0x82205bcbef0542) (w 0x31e40a64261930e 0x2d1c15283cb0782 0xefc4ea898f08aa 0x30044f186c90d9a)))) (q (q (q (w 0x33145ad8c430116 0x1f43db81b90fd2 0x1a1448a891310ba 0x67c2b2846b016e) (w 0x14ae5f780b30ace 0x1b3426d85010829 0x5b471e852d0d92 0x21740e481010116)) (q (w 0x1594235891311aa 0x2fbc0598567033e 0xf041e5852b02fe 0x105605b86850fd2) (w 0x2d0436489d50299 0xe2c5ad8c431cfe 0x2cc05b8685082a 0x536295817f17de))) (q (q (w 0x39fc08089af1681 0x1056059838b16b6 0x1fa4296c1010c61 0x2dc342814d082a) (w 0x159c0cf856508d6 0x14ac0bf8bef0166 0x11ac15089e2829b 0x1fa45f78567033e)) (q (w 0x2cc2b280b70d0a 0x2bf4037872282ff 0x26ec2128d9b140a 0x321c31a896102ce) (w 0xe2c05c80b5091a 0x159448a89df00fa 0x5fa05ac0b30ace 0x23dc05a8cc50b7a))))))) (q (q (q (q (q (q (w 0x1a1403e852b029a 0x2d60598565016e 0x333a05cc0f70291 0x2abc49340f78cb2) (w 0x69402086c913aa 0x277c05982a51886 0x2dc34285430a76 0x2d42a58b5b17de)) (q (w 0x245405a89df0986 0x10605980b70d0a 0x197a05ac6750c39 0x52658580b79992) (w 0x2d20a6c99516fd 0x276453e8c970cb2 0x18d431b80b31a0e 0x267c2b08c3a816b))) (q (q (w 0x163c3b5845682ff 0x329425442a19bf2 0x29f220ac635054b 0xa82212cb270b12) (w 0x22f2150c5710792 0x5340cf853b19a2 0x12a60598041093a 0x263c22a84191265)) (q (w 0x2cfc60084c38d9a 0x1274045814d033e 0x104059856508d6 0x11544f08b2c8a57) (w 0x22c254852a8aab 0x70c0dc87d9103a 0x2cc020849d029a 0x6e429588328953)))) (q (q (q (w 0x70c25486830fda 0x2cc020849d029a 0x56452189328a57 0x22c295853b167e) (w 0x12a434187ed1066 0x5340cf81b90386 0x12a60598041093a 0x7245a3840115cd)) (q (w 0x5342a1854b133e 0x12a40598041093a 0x67c26189768953 0x12740a6895108d6) (w 0x10425480b30aca 0x1fb434187d88a57 0x22c2958b3e8c3b 0x12a42b284930c3a))) (q (q (w 0x1152254c0b30082 0x6e452944d389a6 0x66c600810119de 0x2cfc261852b833e) (w 0x10424e814d08d6 0x130e25489dd0166 0x334455786831065 0x14ac36489d51266)) (q (w 0x159429d854b167e 0x12740a6819f0986 0x12a44ee80b30082 0x12a63378618893b) (w 0x187424982970aca 0x2cc24e808b0412 0x22c3f3449d8082 0x267a261c5650926))))) (q (q (q (q (w 0x123c249808b0fc6 0x14ac3bc8be68a57 0x1694309820a8a57 0x18d4738865f0fca) (w 0x22c3f187df14fa 0x130c23584930412 0x2cc2c9852b0aca 0x14b2105c49d0082)) (q (w 0x15d458244c38792 0x19941a480b48a57 0x127452585c51516 0x230205ac0b30082) (w 0x159c0a6854b19da 0xd260cf80410166 0x170c2478dff0c35 0x39da296c041093a))) (q (q (w 0x198c30ec1c90676 0x98c12d82570cbe 0x159c24e866d0702 0x2cc2b280410926) (w 0x18c464c867a8c63 0x17a40f5849d0166 0x7ac296899f0082 0x18c617489d88a5b)) (q (w 0x325c31a867b1ada 0x183464d8d6c8df3 0x1d7468386f88ebb 0x30ec1de46f98aca) (w 0x151c2a18d031222 0x170c32f475d8df2 0x1d742c38675077a 0x1be637c85430a8e)))) (q (q (q (w 0x14ec2a58d8b1485 0x2bea3aec587192e 0x10424e86350a86 0x14b437c875d0166) (w 0x127410580b50692 0x18823aec0b30082 0x1694399879714da 0x15c41e48ca308b2)) (q (w 0x25da399c49f0832 0x10923b5c165081a 0x2122212cb0b1ce2 0x1dac24b849f0292) (w 0x109438688ad0c6e 0x1f42c986f90832 0x82c05a83490a5a 0x2cc020849d0eba))) (q (q (w 0x21242a7893c8edf 0x1ccc20c81650ed6 0xd2429686f90ede 0x82c0208593016a) (w 0x11522a7c0b3093a 0x14ec4c7856508d6 0x10640cc8a430d9a 0x21242478b168f03)) (q (w 0x1dbc39984250aca 0x2d429686f90eba 0x82c020859300fa 0x1052399c0b3093a) (w 0x1594399867b091e 0x56440d854b1c22 0x1d74212854f0f02 0x2cc03e852d0df2)))))) (q (q (q (q (q (w 0x12741a480b50416 0x2b4c33d420b8082 0x18dc2b286310a5b 0xd0457381c88a9f) (w 0x152c4cf85c30cce 0x127431b854f0a86 0x10410588ff029a 0x5fc0a646318166)) (q (w 0x18c471685e911fe 0x2cc020849d016a 0x2d8427c417f8416 0x4ec45388ed15d6) (w 0x72448182a11b56 0x32cc6e585a50c26 0x123c31a8c630fbe 0x159464b846b0926))) (q (q (w 0x17a4212890102fe 0x23fc0a686311c5a 0x2d41a485930416 0x1060598041093a) (w 0x27646598dcb0c39 0x318c2e28613108e 0x124c247854f029a 0x325c73886350aca)) (q (w 0x1f458380b311c2 0x18d456980410916 0x23845838565192e 0x2cc020848b00fa) (w 0x199c6c981c8816b 0xa5c1468c3b0cea 0x170c2b0861b0a96 0x2cc0a680b5133e)))) (q (q (q (w 0x122c03e8b0711c2 0x21c2020c2090082 0x211c2f48983051a 0x1f658586370a56) (w 0x1c2f38a9710a5 0x2c9c6a4800d0016 0x18dc03e8a371ce6 0x2c2c738852b0b12)) (q (w 0x2ce3508b8a80fb 0x2d630a86690cbd 0x1de42f4860f19ed 0xe420bfc0b50b8a) (w 0x164431182f50356 0x1efc3878a510f32 0x18a40eb86f10d42 0x31542d280410cc6))) (q (q (w 0x1c39784d70ae2 0x1de42e2800b001a 0x67c4cb420b8be2 0x3c105830f0166) (w 0x31543868b31052e 0x104006800b000e 0x9e405a85c50ef2 0x18646ff817f0c32)) (q (w 0x127c29a417f82fe 0xba41e88a6a8417 0x2d40bf86370cc6 0x5fe24f84e8816b) (w 0x229a05ac07d0169 0x2d2150cd751b12 0x16246d440b5890e 0x1d603a838c8693))))) (q (q (q (q (w 0x288a1e8c0031439 0x20840d788a30d42 0xc3c19d8cb30ffe 0x17a432f86630b86) (w 0x10965258e33108e 0x122e31187990f7d 0x109431a866b192d 0x2d447088b90082)) (q (w 0x125c0a488da884b 0x188c3138e150c52 0xae42b887bf0f32 0x228c47288dd11d2) (w 0x2d4212888b11c6 0x166203ec04100fa 0x1e2a0a4cb0907fa 0x22e224ec60b0d42))) (q (q (w 0x404272454f9c1a 0xa1430445c58a0e 0x18c659a88a28c3b 0x2a3a333c1a71421) (w 0xa1404846758352 0xe440b1815f079e 0x6a433a84e90336 0x1d3427440918202)) (q (w 0x1be60d288208de3 0x1ef2397c1bf0741 0x33340504733983e 0x2fe23aeca0b03f6) (w 0x40471e476f837e 0x71c0e287cd0fde 0x114427447a3833e 0x1f22228c539033a)))) (q (q (q (w 0x303c104485782b2 0x67c6d7486781f2 0x21ee53987c090e3 0x6ac45d8dc710e5) (w 0x208a439c8710fba 0x21c43ee88730346 0x21cc0d3880090e7 0x39623eec8710fba)) (q (w 0x2e2400ccd70a9a 0x199205cc3b3080a 0x1f02438c65f1c7e 0x34c418048738efe) (w 0x7f47278bfc916f 0x24ce2938ad491db 0x319249bc7b7133e 0x16ee4cf85430b76))) (q (q (w 0x2232400c1b91001 0x1ce44b642f585ea 0x9e42d28710927b 0x21ea388c6190c2a) (w 0xcf44e7487b8832 0x19f633e888692a3 0x127c4bac4190a71 0x269e447888b112e)) (q (w 0x30fc6b486451835 0x1d243ac86fd021a 0x191624f87530f32 0x6fc3ea8d3f1031) (w 0x11823a9c19f038e 0x25cc45e47598876 0x2bfc46149738082 0x6411b8a2a9363))))))))) (q (q (q (q (q (q (q (q (w 0x2b040cc835d009e 0x1ef437b896d0d3a 0x155604585549377 0x2ab24e1c93d0f69) (w 0x1c924eec70f0f52 0x1ee2236c46f08da 0xe140d883670082 0x1cd639a896c88df)) (q (w 0xb6451549df8792 0x4cc10d8013049a 0x66c09a83910192 0x9ec13f8b6a8437) (w 0x295a4f0c38f071a 0x119423389e987fe 0x259c1118d7093d7 0x9cc13a83a314f2))) (q (q (w 0x1fa443f82931b22 0x20c02089150116 0x15a44f4856a93ef 0x27dc473846508ce) (w 0x24124f4c083122a 0x23dc08088b10e7e 0x714406819f07b2 0x24544cf853b0082)) (q (w 0x1d2c5ab49f78826 0x1da434f877b0bae 0x7c43c185950ee2 0x22c451986890ae2) (w 0x249c39180c7125a 0x297c1f089210846 0x310c60288f707be 0xefc4fb856509fa)))) (q (q (q (w 0x239c23284670826 0x214045808710fe 0x6fc0e287e9101a 0x23544f4819f038e) (w 0x104235891510ba 0x152c2b4474b8106 0x1e0e48a8c148ed3 0x1a2243fc3bf1809)) (q (w 0x373423049e9879e 0x267c56883ff101a 0x20bc4828c4311ee 0x15ac3b4853b0f06) (w 0x27de02089150ad2 0x14ec4828c430a6d 0x1b244ea85691447 0x394c4f8819b089e))) (q (q (w 0x11ac3a589f711ce 0x1da449785070202 0x149c2b5476988d6 0x15a42358915133e) (w 0x1da62358769101a 0x1da4235891517c9 0x15a43c1856a8ed3 0x1e0c3b488f68f07)) (q (w 0x39f45f6476988d6 0x8dc7144783863a 0xfe40518e191452 0x4cc09a842b01d2) (w 0x235427e8a5f1532 0xfe648a891310ba 0x150c4cf8b9111cd 0x241448a85650f02))))) (q (q (q (q (w 0x13f407383f893ef 0x188c58f859081cf 0x39c18786410c92 0x142c2b888f713ee) (w 0x22c46218905124e 0x1b343cb86bb14a2 0x11ac0cd86c90d96 0x24bc49687831132)) (q (w 0x384a073c74b105e 0xcbc199878f025a 0x18fc2c8412d872a 0xc2c15781f10c46) (w 0x1e5c528812d0612 0x1b24365855f14be 0x249c697857113ee 0x40447b88b11886))) (q (q (w 0x1e0c44c80e701f2 0x24b4497880d122a 0x6fc0e281c70fd2 0x11ac3a5819f0082) (w 0x239c1df8df281cf 0x24144fb8e3b10b6 0xfe662189270aea 0x23dc080850b1209)) (q (w 0x24b4073892107f2 0x20bc0cf874b08d6 0x1040e2880d037e 0x5ca073c769125e) (w 0x27c21fcc0e90966 0x15921fac3f507de 0x11ac48a842b14c6 0x139405183f88a17)))) (q (q (q (w 0x1c7c07485010262 0x23dc08083f50a16 0x23543438a2315ea 0x1fa41c2846b1226) (w 0x20340df882f038e 0x1b04073863d038a 0x1d2435d86c913aa 0x1d2c0cf81990d96)) (q (w 0x6fc62180410ed2 0x310a051c0410ed2 0x4c60208769037e 0x20bc4828aaf1c3d) (w 0x171c5e188e70a76 0x111c2df84130c7a 0x1b244ea80a3037e 0x1d2c0cf81310332))) (q (q (w 0x11ac2b280410ed2 0x92285c0e70a4a 0x319a012c03903ea 0x2c522e3caf50a2a) (w 0x1b4c21087730ae2 0x30140a38501093e 0x24b42e388f70202 0x23542268471089e)) (q (w 0x71c3f4846b1226 0x39c31e81c5101a 0x1b2c52880a3085a 0x1d2c0cf81310332) (w 0x248428580410ed2 0x11e438e8686828f 0x1086020838507ea 0x23dc23cc99f15e9)))))) (q (q (q (q (q (w 0x11ac48a81470842 0x39c31e81c5101a 0x1d2c0cf80a3085a 0x51e28580410ed2) (w 0xfd4473899911ed 0x23da320c46b08e2 0x11ac47389990842 0x39c31e81c5101a)) (q (w 0x67c051842d0826 0x51c02087690e96 0x14041d786d48843 0x244c46a88f7180a) (w 0x113c23c8041070a 0x142c0a386410842 0x71c3f4846b122a 0x39c31e81c5101a))) (q (q (w 0x4c4051842d0826 0x1043b4874b033e 0xe1438c8686828f 0x108602080e70c7a) (w 0x3a439e83ed133d 0x235457a853b02e6 0x71440689151226 0x1b24360842d01ce)) (q (w 0x1d2c0cf81310332 0x1fa40df882f00e2 0x71c2358421028e 0x3a605180410ed2) (w 0x1cf41fc850109c9 0x3a447b810107ea 0x714406891311aa 0x1b2436080a3085a)))) (q (q (q (w 0x4c40cc86cb0e92 0x51c038874b033e 0x1fa40df882f0842 0x1c60208769038e) (w 0x28c038841b1209 0x112038c421028e 0x88c0578027028a 0x199420885a108ce)) (q (w 0x14942df83db0ad6 0x1160d287c6804f 0x27e2051c1a5105d 0x86c1c640af984e) (w 0x46c08e872281d3 0x51602087bc8263 0x12452f842b179d 0x23dc24b813109e6))) (q (q (w 0x2f5c310880d105e 0x191c31f8a25037e 0x16941df8b75125e 0x1d2452885910b2a) (w 0x1b2436587970d76 0x67c14981970fd2 0x384c1bb8cbf19f2 0x235407c83051996)) (q (w 0x7c448a891310ba 0x126458816503f6 0x119c47b84c311cd 0x116c6c6414789f6) (w 0x1dc4473848508ca 0x51c1df859513c6 0x334c66a87e9095a 0x67c0e38269101a))))) (q (q (q (q (w 0x28943b782e70e46 0xb141bb8cbf19f2 0x24541848ccb1c26 0x59410081fb03e2) (w 0x15c448280491162 0x1c4490892d124e 0x5ce12c867a828f 0x293c69b8273133e)) (q (w 0x12146978d8d0106 0x16544f1877111ce 0x24844968571122a 0x22c44828165124e) (w 0x297c60a812c8403 0x1712096c91509f2 0x363424f86cb0e92 0x8041df812d11ee))) (q (q (w 0x67c0df81c70fd2 0x20341bd82891382 0x51c19783351c26 0x7ec0f8892f00e2) (w 0x249c2b889050092 0x384a038c921125a 0x32341848ccb05ce 0x15c40248071066e)) (q (w 0x24140fd8921125a 0x18dc7094049924e 0x2ac19b8c8d1996 0x22f2024c1fb0092) (w 0x21cc2ee40719402 0x4946fe84e6825b 0x22d418b889e828f 0x86e2ac889a8403)))) (q (q (q (w 0xcd64128b131035 0xf6e453807112e5 0xfd644d8037176d 0xfe648281651161) (w 0x10460f185e9140d 0x35a220dc2b915b5 0x141c08184e71356 0xd945a781988843)) (q (w 0x121408483110626 0x19fc50880b30f72 0x1a92227c3850082 0x64c082835b06c6) (w 0x25bc5748dd888b7 0x1a7c158845b1582 0x116e1c280410cfe 0xd94189808d011e))) (q (q (w 0x1c3c1c78391089e 0x11e61c280410d42 0x86417e83530719 0x130e1c280410422) (w 0x24c211ec6e90479 0x3fc07045019922 0x8a417684d68a17 0x2a1231fc3a1073e)) (q (w 0x6e42b446418372 0xa343e246478a96 0x122e2b8848a8c93 0x2394471890d11b5) (w 0x2b62360c8dd11d2 0x1b4e2a68b23037a 0x33820bfc3c902fd 0x30b44cb443f887e))))))) (q (q (q (q (q (q (w 0x26941ea89608dab 0x1c6661c89028dd3 0x158c233471d920e 0x189424f871c8e47) (w 0x1c7626384ac8c4b 0x380239ecbcb0cc6 0xa54684474b8a3e 0x48e09189768ed3)) (q (w 0x333a269c41909a5 0x341c6e842218442 0x1dc614582088edf 0x16d23b9c4731b05) (w 0x282410443f787ee 0x6f42448d008b6b 0x1f1619d898a8f07 0x31640018c271465))) (q (q (w 0xa4c1d1485b8406 0x298c3324873838e 0x4f46ab872291ab 0x262e2778c3692e7) (w 0x7ec1738ccb1c6d 0x18f418583091a32 0x332a4d5c0ab066e 0x211a4fbc0ab066e)) (q (w 0xcdc0fd8c8d0c6e 0x172a4fbc9f70156 0x19842058a01967a 0x313472a82e71512) (w 0x37419b8a13051e 0xe72173c0ab196a 0xcdc4fb82e71c6a 0x313a173c9ab0156)))) (q (q (q (w 0x19b464649f79b9e 0x2ac19b839d1c6a 0x1c8c01989729413 0x168c60b8d448e47) (w 0x2dd409e840b0b96 0x333c06e8bc11caa 0x2ac19b8cb51c6a 0x18dc69649738aea)) (q (w 0x284c4b98c8d04d2 0x282414780ab066e 0x119a173c9ab05ce 0x25ce23484398872) (w 0x33041d1825b1a9d 0xb8c12d8e369357 0x18f45e083a31982 0xb9c10442e3866e))) (q (q (w 0x32fc4d58bc085cf 0x3d24d5c3371426 0x167c17884cf01b2 0x353a06cc63706ee) (w 0x82207ac29d0532 0xdec6a781fb83f6 0x70406c80f5073a 0xc240188bbf1356)) (q (w 0xc619b8a13196a 0x36670986810e59 0x71c6608cbf08ee 0xc40e382e281eb) (w 0x333a018c2e701ea 0x3d619981e503f6 0x7060df8bf907f5 0xa6665f89c10e59))))) (q (q (q (q (w 0x29c2c8821518d1 0x17ec2fc85f30152 0xd7c2ec82cf057a 0xb7a10ac57106ba) (w 0x1a2403989cd0c5e 0x2a405384170072 0x16ac2d485ff1666 0x164406386010be6)) (q (w 0x26c04e81f103a6 0xa24187827304de 0x2364432891b1996 0x27634089310ae2) (w 0x4d409784bd08e9 0x3f401c832b0152 0x76c35686890dfe 0x2cca01cc1a70d4a))) (q (q (w 0x17e41df84610826 0x16ac054858f08d6 0xe201dc6810076 0x33e413c803b0d46) (w 0x27411b872d0596 0x1aa410a82350472 0x1bdc3bd86bb14a2 0x1b2436586cd0d3a)) (q (w 0x246c1c282f312ee 0x15c40b288d910ca 0xe60d386811262 0x39431386910f35) (w 0x59415e84a301f6 0x370c1b48bf48077 0x11a204ec7970dee 0x176420985f31772)))) (q (q (q (w 0x2944364877b0bba 0x7c454140a78d96 0x8d411b82770d4a 0x294404e82b5014e) (w 0x15c434086c90d96 0x5cc13940a78f3e 0xcbc1cc872d1a6e 0x1ba054c2991c4e)) (q (w 0x74c2f78449087a 0xc2c13286dd0592 0x2a41ce8ccb0612 0x23ec52789ef133e) (w 0x29c6ba8b4101f2 0x214043803b0d12 0x69c41980390106 0x24c456885711022))) (q (q (w 0x246c43288d90fda 0x1a0445a891d1c4e 0x352c5d68ba71742 0x8240e081670aea) (w 0x34dc60a83288073 0xcbc27a8a49001a 0xc2c284886b11ee 0x2b4440680f90202)) (q (w 0x4c469b403b922a 0xa2467e8ccd0cf6 0x2b92037c1e906f6 0x4c42bc85ef087a) (w 0x3584183830b0592 0x1bc709832f19f2 0x356447b8c5b133e 0xec55a86cb0e92)))))) (q (q (q (q (q (w 0x24b40d18ad1101a 0x22c449787e90092 0x70401c882f122a 0x8245d385751a96) (w 0x3d401882e71726 0xee66582088073 0x1c8c60b82670161 0x102c09e8d270b96)) (q (w 0x33e42cf8d19191a 0xa9c65f863716ea 0x2802024c575066e 0x3464646840b1512) (w 0x211c31b8b750b3e 0x333a037c3371996 0x12619b82030092 0x377c0038d4f199d))) (q (q (w 0x824665806f0092 0xcdc50980f50062 0x2a344cf40318072 0x121c3bc89970ad2) (w 0x2b045b48b1c8073 0x1be07c8ac08093 0x313c5058d130eb9 0x34244398ccb19f2)) (q (w 0x29e0188209052a 0x9d466685751cd5 0x27b42088d11038e 0xcdc1998c4f0bd2) (w 0xa5468480a7065e 0x9d2053c0310412 0x35bc10185751a1a 0xcdc1998c4f0822)))) (q (q (q (w 0x2a614a8d09065e 0x2a46848ccb19f5 0x78c4fb40a9852a 0xa5468480a903ca) (w 0xc60188209014e 0x22ec464890d1179 0x2322053c8c51186 0x10446288c30916)) (q (w 0xef450a8c968153 0x113451680b48163 0x4be2c38c0a81eb 0x24fc40e81a30fb1) (w 0x1f633b807c8263 0x93a013c481004d 0x68467f413d876a 0x5ce28f8c6282cf))) (q (q (w 0xb0a0e0c1c31335 0x1de452d42158d06 0xa665ac8ae0849f 0x108214ec1cd0f21) (w 0x102405c42c3863a 0xb263428e448173 0x7720a3c4d9028d 0x195c20a41dd839a)) (q (w 0xb8e341871085bf 0x34f2173c0331315 0x10449a43298d02 0xcbe1988dde8657) (w 0x3722199c5510411 0x6fc2b343fb84f2 0x1fb434087e8882b 0xa5462f83d68843))))) (q (q (q (q (w 0x14fc29e871e87af 0x39c26989268893 0x1a9c05040e79886 0x80c666827510b6) (w 0x1134104829507ae 0x16142ba81c70062 0x39c5d343d780fe 0x67c018868107ae)) (q (w 0x2b2c5d040e7837e 0x71c3f68031125e 0x39c48481bf1066 0x1554238844887af) (w 0x24ac0ac84191486 0x24241eb85f10d0e 0x236448d88330fda 0x67c018838501ce))) (q (q (w 0x200a073c1c7037e 0x39c05543d78202 0x9d4101841081cf 0xa545058cf9189e) (w 0x1f4c3f180ab0842 0x71c07380830116 0x22c4fa40e78062 0xa244b383a088e3)) (q (w 0xa6c4d083a088eb 0x39c4c9820901ce 0x11de0d188248537 0x122e4198681105d) (w 0x22d225ecaeb1c91 0x822267c8b10d02 0x822269c0e71986 0x134c06c85559382)))) (q (q (q (w 0x39c14d80ab197e 0x2ac19b82208157 0x7ec6a640e783ca 0xcdc31e8c1d199e) (w 0x353418341fb8156 0xcdc31e8c1d1c6e 0x2a2459e42218156 0x71c1538d19191a)) (q (w 0x79431b859f065e 0xcdc018844d03f6 0x39c11040318156 0xcdc01883a3197e) (w 0x2ac19b803b0156 0xee14482088063 0x2e0a073c93d1cc1 0x19dc01841fb838e))) (q (q (w 0x18944fe40ab8156 0x77a110c7330f2e 0x66214dc11d0236 0x223a153c5350ea2) (w 0x22d219bc80301fe 0xe8a269c7f9064e 0x6dc4df453598ba 0x17ce18e894e8bbb)) (q (w 0x17e646e81651145 0x24222fdc16512e9 0x392c0cc4625863a 0x18c0b5462f9a5e) (w 0x1400480a082d7 0x1a1e0ac88188d07 0x34a348c0ff1581 0x1a8e1818301059a)))))))) (q (q (q (q (q (q (w 0x1a7444f89451179 0x2212353c96d0f72 0xc5c49742018402 0x1ffa36ec899118e) (w 0x237444588a30a16 0x1f642a9889e8dff 0x154e02088bd1172 0x5ae02d816b0311)) (q (w 0x138a324c2910c91 0x121c47a44e38792 0x189c15789c48e23 0x4922bbc56f0aee) (w 0x27543a4853915ae 0x1c8e24f86c90d96 0x337a3a8ce2f11cd 0x10c3a2475d83e2))) (q (q (w 0x132c49c87748087 0x2124055804a8e8b 0x3a602680e88eeb 0xd6402982470539) (w 0x141c4ef479186b6 0x340424886d28f37 0x321c2498a448fa7 0xe2c5428a5c9093)) (q (w 0x1224424485b8a96 0x21265918ce714be 0x2662437c86f0cf5 0x2c9426289a5175e) (w 0x31c463f44c587be 0x125c24f804b0a2a 0x194624f865091f7 0x20a249ac33b1b55)))) (q (q (q (w 0x2adc4cd87e30346 0x30414988c0927f 0x7ac414843f034a 0x2646578db113d6) (w 0x3062a5893f0912 0x230421fc6731b21 0x24fe2a58829034a 0x30c06280930101)) (q (w 0x2fcc3f98c87045e 0xa4c43989c106ee 0x151c2a1854b1b22 0x20449b8a188103) (w 0x20649f854b0342 0x31f4245879b1065 0x270408083771c1e 0x28643f78d910526))) (q (q (w 0x321c67387dd126e 0x152c04088211056 0x24fc06085470a86 0x3061bb8a248103) (w 0x3044fa81a31c1d 0x2adc09889c10aa2 0x267a040c54b0102 0x79c1a18aab0086)) (q (w 0x151c2a1854b03ca 0x20604082088087 0x30e20386130b95 0xe0a062caf90bdd) (w 0xe4c17482ad0da6 0x8b42c286590cf6 0x33a46a382ac8707 0x1c0058c87134a))))) (q (q (q (q (w 0x1d2c2b2822d0b0a 0x16144cf83830b3e 0x229a003c5bf0b72 0x223c45e88dd08f2) (w 0xe0e42688cf11fa 0x48c2a9808b1bdd 0x225a3cdc0411a6a 0x226440c87d51596)) (q (w 0x48c04587ea927f 0x1e6e02081650f36 0x12143cd8cbb0c5d 0x1e6e020893f0cfe) (w 0x1e6c45c86311041 0x30a1c1c0410706 0xe0c3e2833b1cb6 0x78c0f482790392))) (q (q (w 0x18c605e82a9033e 0xc3c3cdc0b30aa5 0x10413c80c30cca 0x80c07b8986929f) (w 0x11ec2ba81e3129e 0xaa40f483b705ca 0x1a0c38e8c7e81ef 0x168c13b802f07ce)) (q (w 0x231c23c88b087cf 0x2334489885d11ce 0x285c3a4867d0c16 0x2d1c6c387c10f7e) (w 0x169406183e70b2e 0x18c40dc80f710e2 0x15d412a81e304f2 0xb941d8819f08d6)))) (q (q (q (w 0x10423d81e9076e 0x37c207bc0bd0552 0x1dd43e080b3131e 0x19ec07b856687cf) (w 0xec12d825f0aca 0x101c5bd8cbc81ef 0x5a2318c1eb03c6 0x1043be8c191b0e)) (q (w 0x52c07c8d8882d3 0x52e0cf81690372 0x52c0dc8dfd0541 0x1c5c24286fd02d2) (w 0x11c020834d0cfe 0x2c941f181f10512 0x9e44af859b102a 0x15d40f581e303d2))) (q (q (w 0x135426383b3033e 0x19ec07b863102e6 0x15942b380bd198a 0x2f7a023c25b04be) (w 0xa4317808307a2 0x232a014c19f0372 0x1fec45e88c91ab2 0x67c0148c191b0e)) (q (w 0x2f7a014c04b0082 0xa42798adf08ba 0x1efc38b84850e92 0xa24020834d0cfe) (w 0x9540f181e904f2 0x5cc26a84c70766 0x331433d80f70c62 0x97c2b28567017a)))))) (q (q (q (q (w 0xa6104804704b6 0xe641a581b90705 0xa417289a511aa 0x7ac0f181e904f2) (w 0x18c42b380bd033e 0x97c33d856501ee 0xc3c1f3402984b6 0xef44d288d51732)) (q (w 0x11ac0f581e905ca 0x355446540478082 0x1ea405988c71186 0x232a0a5c0410d42) (w 0x10446388c317b6 0x236467a892a82d3 0x169c2d585a910ca 0x95630586090afa))) (q (q (w 0xc9c41781b91019 0x1fa449788b108de 0x1a5c2f08d968697 0x234c42a891f124a) (w 0x182412a857d043e 0x1ee416a834b0c16 0x1f0450b814b02d2 0x261c02384b102e6)) (q (w 0xa405580410552 0x91413c80f70c62 0x11ac2ba867b0c52 0x15942b380bd033e) (w 0xa66ff825b04be 0x151c2a181eb1959 0x2a4462040478052 0xec02040f781c6)))) (q (q (w 0x152c29d80f70297 0x1ef207bc0290a8e 0x106429989d50296 0x267c20080c301ee) (w 0xa40f1853b008e 0x22ba07bc49f03d6 0x52c071416982b6 0x152c07b882d02d2)) (w 0x7bc0290a76 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,75264340183679178301120684),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(18,8539149479943677134524627072172039),(19,136904701501641),(20,120960776020141),(22,8486322025807343861928),(24,16107708599),(27,933921),(28,16174932128),(29,12953460909),(31,1819518578539003956),(32,1572993),(33,995401631863668889),(34,11806492703664504242205),(35,9187528014428624003245),(36,55617339787097661344317466),(37,14362787926),(44,128451098641342737766514699),(46,544755279439118145865691332752),(55,83021718093850),(56,105563585986593),(57,16616688715103144019930474951534026758),(58,576496490458316832),(59,58337054090517623562469515),(62,136905372663886),(63,16175136961),(64,1080990369238482977),(68,12322888955985366491143),(72,2096693378458565422175678352261156432077299289423905832985),(75,113809252556943),(78,8458685868383992670689152393953309),(81,1080949679992610849),(83,13651626560119993008178),(84,1035933475196633138),(85,1581239),(86,864774695634083857),(87,8523413676186657964167),(88,8892357585203552157872),(89,576496490189815840),(90,9187564034978701901902),(91,75264635318065312367788238),(92,517519691585273118271856623762),(95,1040455772025577647),(96,12953493657),(97,1049465171041722536),(98,131957301903532),(100,86448526675474819022266387),(105,282270278373146871828672757766),(107,127242468005662085500534803),(108,9150666023438097121409),(109,534855084556336815274632355976),(112,576510784042172438),(113,4722884447410435317786),(115,38689795655747387625971726),(116,1961808328493801414585879240304365356576652271504041623567),(118,65289927079803932852248712),(122,75264524628593120563003584),(123,616564567462902601141235441751),(130,14351864157160289263626),(145,576510784042172430),(146,12618090910408166268998),(149,132506722099376),(150,576519582752784426),(151,130304208887976),(152,105563586428961),(158,136905372541104),(162,3408064),(163,12618392664777339625542),(164,8560329705974331482318),(165,11879686273),(166,132506453737632),(168,34759827313132582266470429),(169,264946674421302465400360058894),(179,1288077326143430681),(181,66497856761722834556936331),(185,16712007893),(189,70370489188366),(190,66801121396443998319747208),(191,103367400792108542871592982),(194,12765664862997775466522),(197,959370085461631116),(202,100953275899579284265820174),(203,157232310468630),(204,157232310468622),(205,157232310435854),(206,157231907782670),(218,125354862911633),(221,8892371093253386789040),(224,125358218354833),(231,203417369329699),(233,91819019944070),(234,94018043199622),(235,828762946549137542),(236,8523368657784717525126),(237,14905419600110310195234),(238,2271899778879121177442568313651206),(239,95117554827398),(240,99515601338502),(247,194621209362531),(251,1324087979945549830),(252,1324114368224616454),(253,132504104665233),(255,1040455771018895529),(256,1116998272918437945),(259,100067437764751),(260,174),(261,12765664863547799822362),(262,1035927981128999046),(266,11806461178465904492561),(269,55010331046479033889194010),(272,126039002773623529552928818),(275,1049435481946030249),(285,1342104577746755594),(286,1819512526527094794),(288,11678351531),(289,11544125578),(295,9150670557827942711496),(298,61149518160634641779709352876397953068),(302,127008761110697),(304,127558852821175),(305,1121528813870096557),(312,96768433111182),(323,277328793864097631546246447120),(332,8486466158589753491595),(333,968374536809668746),(334,32040223802813787805122570),(336,157240632016918),(338,8486475167988299972808),(339,3394610782210772647950),(341,1035933475129811008),(344,2028404386284037923462673126735878),(351,1338782651207984607975840436797446),(352,282280554095039643588122443794),(353,36574249186331140179812377),(355,31606166133276965496078020243272295203887317729286),(356,96722588789153246367678496),(367,75264672225071954981929160),(369,596758433233301089616807788576),(370,136355885252788),(371,126458401448087),(375,13208765039629923311714),(378,59822521210098784730594229708680224808),(404,544997684231733304),(405,1035933472109625382),(406,2434136759790973803798492227059736),(407,9187559539074045223080),(409,106114214789273),(410,1558331239151779868),(411,100065759412247),(420,1121531013564604623),(440,247606446115881701997610811420),(449,594273485621062150562297282592),(453,14496800913),(466,869295894964731965),(467,1540348726412509251),(470,29922832695026112912244742),(471,14794739153262386675778),(489,12027736546106405347334),(490,1121521666105155791),(491,83568924221463),(493,1441257444344545336),(498,1040450275608019079),(506,1288129556637212686),(507,297137347494756763937762803746),(508,16107044891),(509,96218407903247),(518,1292583126337929242),(519,1049431081818857606),(520,1117025214175510701),(522,120960776151197),(525,4722884429266077171738),(528,1117024658647949328),(530,9187564034977695195214),(531,130305953980587),(536,1639371844329496620),(537,1504253408134668358),(540,932357836432261262),(543,995401632266322065),(547,136904768725208),(548,122407429003680743806222365),(549,13892706443),(551,2028404388097574244853803695472654),(552,7018560560291902968519433935601686),(553,1504246261309063238),(554,1504246261309063182),(555,12322888959833724805134),(556,1504245711217672206),(557,1115127105272572548936901141727482351823437830),(566,123314603015258981840576578),(568,6641602578039987363855),(570,869290946961080462),(571,85767947034641),(572,2028436574841048498591740620718112),(575,1026937277300465809),(578,3547423),(581,1117024659453255708),(590,576522881690370096),(594,12470404365078758055954),(596,132505983910064),(605,931043344366741608341088698420),(606,10469220379),(609,6491138615640113003696900110884896),(610,69823878793456725729599627),(614,576493741612023834),(615,136355549028410),(617,1116976274834145337),(619,98967590600818),(625,12618036865563303231567),(626,1540279456911474710),(627,1540279456911376406),(628,1540278906820018198),(629,8412692696942356586638),(640,111230325503078931186376752),(644,116010759012502),(645,4722776342875020197913),(648,118211795427475),(652,136903627759817),(653,1026940026482163865),(661,136904701575337),(662,75264635367607107359219900),(665,1558296054712647754),(666,869291496851185824),(667,1558296054712582170),(668,1558295504352788506),(678,125359158263965),(679,9150512907648506642489),(680,869290946692645017),(681,927847086018789408),(682,12953428128),(683,12322906976431257542726),(684,3247018808627060539418),(685,7600743172038122463310),(697,194620672491619),(698,227),(699,111834013960417611940257874),(700,15906513073),(703,75264118800224598531629260),(713,16712081522),(715,128106460790951),(719,136903694680245),(726,2454431560583041301546289728946210),(728,684613671464738873),(729,38689869442725882091987023),(730,11409866801),(731,13282196226605859799080),(733,1085494519091929264),(734,118761685942343),(738,1540297598853333017),(739,9187514494833112236232),(740,1117024664621465768),(741,1080992019110232232),(742,1117020816129196200),(743,1117024664621220008),(750,869290946961055897),(754,8412526041763293757582),(757,9187564032779745624237),(758,7600707147087380480022),(759,131957301805228),(761,4722911482202137485337),(762,284752808613771781502900035606),(764,13825064987),(765,12765628834200420999227),(776,1288077325875019802),(782,111225898279994890608189457),(786,1116942189436788761),(791,157240632016910),(793,1675405039931916340),(797,16443138194),(799,9039773894211399843954),(800,120959769223321),(801,1020120928945452853645913292880),(802,104878779481598909382877239),(803,13959930009),(804,8892357563211104788655),(808,316949224343263281998092230681),(819,576474497675304974),(826,1288077326546059289),(827,16712081601),(831,3539072),(833,113259563843727),(835,819740900195745819),(836,14351864145614343323654),(837,8486466158039661658246),(838,14499438098204019736582),(839,98967590600762),(840,576490991020883993),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,3449143),(845,74962293182703810020827344),(846,3514655),(847,3547451),(848,3383424),(849,51509897194785923004818461721001803782),(850,14315123789751604543522),(851,7084126218045341564950),(852,3481873),(853,30225912763214154443350056),(854,14499591230488700059682),(855,14647165183078376472610),(856,14794739135668052885538),(859,3318037),(861,3449113),(862,3514649),(863,3547417),(864,13651626560120932646962),(865,1121528813669023904),(866,3547421),(867,3383583),(871,1121530462063755417),(872,576504185160417297),(873,1121521664963879057),(874,136904500175008),(875,3187043),(876,3187015),(877,3186983),(878,9150666030035837517881),(879,30225285546889652440727562),(882,132506722214096),(884,9187559539077065351375),(885,972895730972352647),(886,11437526296992653131814),(887,13208332681419164295238),(888,1932092074401251350),(889,14647165200672710262850),(890,3383607),(891,3416379),(892,927827290380312609),(894,3547447),(895,7600878297071990980640),(896,3383611),(897,3210003717241516040217),(899,120960708771993),(901,932341341543014539),(902,1035926881885814886),(904,132505044082827),(905,96216797241383),(906,38688024556625685391785998),(907,3547457),(908,13651113095330674720818),(909,2028448957264014187361744988487686),(910,16443400338),(911,14942313105852063088706),(912,127008761233591),(913,710640454329898249015769358362),(914,15052993570294320398402),(915,702641815480746012),(916,75264487735108272215695567),(918,1116991675178483832),(919,106115489988765),(920,3023183),(921,576524531696025650),(922,576509136654090262),(923,4722776353871411855374),(924,3514703),(926,136903359135890),(927,3394610777814538125334),(928,3187027),(930,8892375604000712237256),(932,3449175),(933,16711852216),(934,3514711),(936,8855473096552094556231),(937,86445317365402086047965238),(939,3514715),(940,995409880751382726),(942,11409670183),(943,12766074746088867758106),(944,64685206127272410331078795),(945,576509136654090295),(947,8892366596801189044431),(948,132506520658095),(949,3357676757270472687630),(950,9150548945243297022104),(951,1121515068699443345),(952,11879686289),(953,12322933991431280402446),(954,1753174),(956,16175112400),(957,3416427),(958,1116998272919207993),(959,3481963),(960,65285942272292748225888270),(961,1121521665433641105),(962,13318999609771288756258),(964,122408203798455938494070850),(966,101167352111273),(967,136355885293748),(968,6368939089060312379133258705018920),(969,1414163272303001629),(970,16616688715104353277841031299877453839),(971,3416435),(972,3449203),(973,62266763908466425809207328),(977,86445317270823745631150108),(979,114363102478407),(981,13909421554458692288560),(982,38688983926947801589170246),(983,972895731106586825),(984,1950144406665560086),(985,299616552525258930575983132742),(986,100949254004974105169363023),(987,125359090770065),(988,576496490458251296),(989,1116998273120780461),(990,3408000),(991,3440768),(992,3473536),(993,132506990280785),(994,136904768413849),(995,96718788228419618752167965),(996,1288059731944095769),(1000,132505983885488),(1001,1121521662279524497),(1006,14362001441),(1017,810742502202212376),(1024,132506453254297),(1034,8560329705972183711912),(1035,963152109616575732607795412998),(1050,1121523315305357481),(1051,13761568335255637671942),(1053,819754099772031030),(1055,103371644007116257754800150),(1057,864771402066083904),(1059,927840490828922958),(1060,1026938923279163537),(1061,963869287847886934),(1063,80273610948698),(1065,7822338331537795268742),(1067,1288079524898250777),(1069,9039931528993645502609),(1071,824254949143756935),(1073,10551947485560401297437),(1075,127005942538263),(1077,100616455241874),(1079,75264524664624667032158396),(1080,75264192533143952200892568),(1081,106115221545105),(1082,1117024664621359281),(1083,12765561280206010277917),(1084,116009685147786),(1085,4722852930459380867114),(1086,972895730905047175),(1087,7342200505934513651737),(1089,118210788794518),(1094,891425031574052344718489354278),(1106,8486470661086043586694),(1115,11437233557518913028111),(1130,1121523865866567864),(1142,1040455770481967273),(1145,125359158386897),(1146,114363102224523),(1149,41376907165035416574270913855785492563),(1158,111829881547431942942285874),(1177,13490135185),(1178,136905573720217),(1179,15302074513),(1180,125359158403281),(1181,113813011112078),(1182,2744448),(1183,72542264494361293573709878),(1184,2629919),(1185,1035913683047817277),(1186,1288079525166710806),(1187,3449209),(1188,13872496542763753201752),(1189,15435874331),(1190,3088695),(1192,8892199941622327533721),(1193,1558296054712647739),(1194,9150670554527931424966),(1195,3481959),(1196,4722884455657577693222),(1197,576527279736946744),(1198,544999334170386520),(1199,74962256293719262832951494),(1200,1121528264047395029),(1201,8523422700980246069390),(1202,8412692695292820635790),(1204,1116992773347090489),(1205,74962293182703809349656776),(1206,3506304),(1207,576491542320398358),(1208,8855301932278463569979),(1209,113813212414094),(1211,1288079525166710798),(1212,7637848342013284106256),(1213,113812742217870),(1214,48665057093650849093599287),(1215,118211527385238),(1216,2629947),(1217,1121528814205984944),(1218,30226576963107594317611036),(1219,1044962122311065775),(1220,68311392898444387619962934),(1222,132505648357536),(1223,3481935),(1224,125907034644600),(1226,132505648308384),(1227,125358822776992),(1228,1040449725382910154),(1229,125358218412185),(1230,136905572950073),(1231,15302631624),(1233,87971198615630),(1234,125358554357967),(1235,104579684274942151886290970),(1236,11843327642267988451354),(1238,1292563883072208918),(1239,1292580927314640918),(1240,886434588447054839993682411584),(1241,96768767647759),(1242,2547999),(1243,1292563332980850710),(1244,14765719633),(1245,1427393350175690777636576004053539818221813778),(1246,116010826260627),(1247,869290946961080477),(1248,106114617548960),(1249,38689574294820702671994959),(1250,1040432131183337622),(1251,136905372786893),(1252,819743103379947574),(1253,824241204979908742),(1254,14315123807345938333762),(1255,1085473625686343855),(1256,3383631),(1257,132506453778641),(1258,3416411),(1259,2842967),(1260,136905372663992),(1261,968388282987126926),(1262,1020135437826175646525613670425),(1263,4722830402015615115286),(1264,64474048483590812123112580156039102481),(1265,2951834874649145196561),(1266,132505111470256),(1267,1085494517078286505),(1268,963148483613934191257938182154),(1269,8412710712440176369806),(1270,132504104575136),(1272,3247018808625516978190),(1273,106114683740217),(1274,810742502202146832),(1275,8412539555311223431340),(1276,1040432130981970062),(1277,1040432681274704047),(1279,85769557909565),(1281,13208413754460270542886),(1282,972895731307700371),(1283,9150670557827942449320),(1286,1035913683047768091),(1287,8486466157489234174016),(1288,70370891841550),(1289,16711983288),(1290,132505715417264),(1291,3481969),(1292,105563586494497),(1293,1116994424628682904),(1294,113812742193290),(1295,6494024117452704669832),(1296,85772108046369),(1298,106115490029721),(1299,38385170492571267276562905856058064922),(1302,1121521666105204940),(1303,38690090808156164995727385),(1305,96218408665226),(1306,1116998270905163831),(1307,1085492868750647503),(1308,96218677321870),(1309,11585073225236054728730),(1310,1040440377453437071),(1312,132505916866767),(1315,83568722632727),(1317,1121528812863414441),(1318,8486470663288824971398),(1320,3449191),(1322,936860885967388750),(1323,1026942225639629000),(1324,8855301946026721869968),(1327,125358889951436),(1328,6826115050925536198790),(1329,136904500256972),(1330,100616455241779),(1331,1116998273120706712),(1332,68916926151810173283926151),(1335,136903694680169),(1336,9187577558973267247304),(1338,132505044336838),(1340,106115020226720),(1341,8412683686441143943313),(1342,132506453704913),(1343,14497194144),(1344,16174686353),(1346,14765596832),(1347,109412029908202684592807978),(1348,119310837670039),(1349,136905573990569),(1350,14564319433),(1351,1288077324331466777),(1352,114363102494918),(1353,120960037953681),(1354,576511335945879578),(1356,693282995252667918627511648273),(1357,2028466290842674116885172300431366),(1358,136903627784342),(1359,2066283061724913516558),(1360,69823878608786598065922194),(1361,1396163716999208998),(1362,1121528813870252208),(1363,869298094524833945),(1364,2028466291749516060052333485178886),(1365,125358889861273),(1367,12765628834750780792861),(1368,10551947470165225160721),(1369,8892375597952793968813),(1370,1288061931168702486),(1371,85772108693537),(1372,8855486620552029077654),(1373,118760746262673),(1374,1121523315976626377),(1375,3247018808625047150606),(1376,70370891874326),(1377,1292563883072307222),(1378,7342742365850772844723108072390698),(1379,576504185160384529),(1380,34759975017706602023297038),(1381,4169446095851568209937),(1382,1085494518957400233),(1383,1121521665501044893),(1384,125358218682521),(1389,576493191252230170),(1390,856757874586225719177231654945),(1392,8486466158589753508040),(1393,968389382498762887),(1396,14351864159359312551942),(1397,10469466139),(1398,8486475169637500305608),(1399,109413756493959),(1400,927847086018904097),(1401,75264635363109006095343816),(1402,136903963369680),(1403,132505916383377),(1407,13208413754460270772294),(1408,15089733922307694616582),(1409,932345739924816007),(1413,1121530463808970968),(1414,14497218593),(1415,1080992019110232231),(1416,1044962122311327951),(1417,1558296054712582203),(1419,9187514494833246453960),(1420,14942272563556993163270),(1421,1396163716999209010),(1422,576493741612089370),(1424,9150548945242827260056),(1425,13758603409),(1426,1040450275608510671),(1428,927825091357057057),(1429,544971292731113504),(1430,1288072926284955665),(1434,4722659249284238802973),(1435,8117414157133615824923),(1436,2312442300053332916468614301057042),(1437,828760198038306870),(1438,15503769766),(1441,1026939476256555165),(1442,4169319985712596197393),(1443,118761685942470),(1444,2066283055127843782678),(1446,8486479672687237652682),(1447,2028404386283927211470834052063238),(1448,106115489857593),(1454,8486466158589753524424),(1455,1085494518957547718),(1457,1121521666105114777),(1458,132506990485703),(1462,96718788228419618550841369),(1463,2028466291749552967052931537059858),(1464,4464503924086947323918),(1465,1292596872448065618),(1466,136904768413877),(1468,132506990485680),(1470,1288077323928805393),(1471,125358822719648),(1472,8412584596254762442891),(1474,118207567044679),(1475,1630361895557636173),(1476,127008761258150),(1478,1085492869287542944),(1479,16617195862012337906097615701350211602),(1482,1085492869287567520),(1483,972895731240804553),(1484,14430118089),(1485,127008090284233),(1486,1666466566462398514),(1487,576524531696156754),(1488,136355549028458),(1489,118761685901513),(1490,8892141388229699272872),(1491,136355549028442),(1492,136903627743435),(1493,1085463728873414798),(1494,1117024664419311718),(1496,1085463729074946190),(1497,123616834470152191827386402),(1498,13208413748962376736809),(1499,1288077325875019790),(1501,932356186829086859),(1502,7464543302034975121872213387386988),(1505,8855486620551492485288),(1506,10551947485560669921312),(1507,113812742193227),(1508,1026942225236975816),(1510,1040450275608486035),(1512,1288061932712206361),(1513,111230326070596805665177648),(1514,1121523315305160857),(1515,12618090910408166268950),(1516,9150670557827942441133),(1518,27808651550416138681237526),(1519,8486322025257252274310),(1520,1103507267864068296),(1521,118761216082034),(1522,136904500183200),(1524,896312544523829383),(1525,96768768704678),(1526,2066283061724913541134),(1528,120960171901073),(1530,1414180314800414770),(1531,106115020071065),(1533,8597218666330316988586),(1534,1040428282691272873),(1536,1288079523354746894),(1537,96218677100583),(1538,3247018808625516986393),(1539,576949579437753854169768378502),(1540,131957301805227),(1542,6789226069126523469958),(1543,1040432681274695830),(1544,788210208669253766),(1545,7933036814229268979851),(1546,125359158403287),(1547,1040455773166624934),(1548,792356585258758943291015036960),(1549,111829918476942290041921591),(1552,11437499272096421175334),(1553,614076596982460083579682824349),(1554,75264635255000071962632344),(1556,1121528813870399654),(1557,8412710711890353062045),(1559,8523422704278848528588),(1560,16711983319),(1561,14832722058),(1562,1049465171377447046),(1563,1035947225669755014),(1566,111225898279992691517685777),(1567,1540279456911474743),(1568,113260167282715),(1569,131951865233435),(1570,19949416044135956002979846),(1571,797233348962942992),(1572,11806492703664571342873),(1573,8412584591307564245127),(1575,8412526042313250930856),(1577,96768768434215),(1578,864790096045736000),(1579,864749957629435968),(1580,8523413693231168536710),(1582,12416573609),(1583,1117025214175502509),(1584,833262149740863630),(1589,13577312602188029632529),(1590,923341288442667156),(1591,1121502422503882858),(1592,75264155684704447117074579),(1593,8486321992267675230262),(1594,435806883542358030672054009992),(1595,6715263390865646919705),(1597,127008962691278),(1598,1121502421899878560),(1600,1040455770549117063),(1601,127558852468911),(1602,1098999267975372960),(1603,125358554357905),(1604,96768768532615),(1605,1288072928499548177),(1607,1040428282691289257),(1608,13577348635934797389872),(1610,136903694753973),(1611,1085492869287575764),(1614,96768768655403),(1615,1121526065158389941),(1616,12765628834750780792858),(1619,1117024664621359272),(1620,131957033476281),(1621,1121523315976298665),(1623,113813010899089),(1625,1099008064873668765),(1627,83572548124705),(1628,9150404799260976144438),(1629,79170139275279),(1630,1117024664621293736),(1634,1080981022584717456),(1636,8597218685024632193230),(1637,106115221545133),(1638,96768768655499),(1639,101167352152230),(1641,1099010264769462444),(1642,9002952466407603216561),(1643,132504641339545),(1644,74962256293718159898493070),(1645,113812943519882),(1646,136902151209113),(1647,11409866894),(1649,8486321995566612815926),(1650,8412706208841018761376),(1651,1026938926500774048),(1653,614088687900872197106937569428),(1656,9187505490932324892829),(1657,13208386729564038815782),(1662,130303940485286),(1664,1121521665500774557),(1667,16711983320),(1671,1040456873080971421),(1672,614091105974070521880817033383),(1674,69521130766659259036942470),(1675,1035945575932330155),(1677,4219253764885110406635521900691482),(1678,9150666051479267508390),(1679,8782716688778993169534749866459158),(1680,1080981022718935184),(1681,936862535235526801),(1682,1765440743427858438),(1683,828762948898177171),(1684,1117019159076413545),(1685,114363102232747),(1686,8412584591307564245134),(1688,3288653839),(1689,13355924648408021327914),(1690,4722884429816101527578),(1692,7600851288121161212048),(1693,1085481871218172070),(1696,13651113095330339184727),(1697,702631914573660174),(1700,124806650757288),(1701,74962256293718160435437736),(1702,1026919682631073959),(1704,927820695726858321),(1705,1121502422705234089),(1706,113643749955257346237980728),(1708,103367622207080622914215958),(1709,136903225057464),(1710,247604330274300416515931127814),(1711,125359158337681),(1712,968375087236817043),(1713,1040432681274720431),(1714,118760209195161),(1715,106114684625049),(1716,11437499272096421175318),(1717,103371643597287042329468950),(1718,98967590600810),(1721,117657945169943),(1722,1288115259294613526),(1723,3039519),(1724,75264524642109965081100456),(1725,1035891143395270746),(1726,792729753228730503),(1727,284753714275001728556503113753),(1728,69519950035413761051132071),(1729,1504246261309030414),(1730,117657945194519),(1731,117659959230487),(1732,1288115261442097174),(1733,10469728283),(1735,1035911484024561697),(1736,869298093920878737),(1738,1288061930967343126),(1740,1324114368224616471),(1742,1751956332824813574),(1743,7342512083313423121744144143638577),(1744,1914089222441812010),(1745,932341891634380939),(1746,8523413693231168536719),(1747,576510782230208526),(1749,136905573728409),(1750,132506990280849),(1752,118761148645521),(1753,13872496542763753201720),(1754,1026939473034977425),(1755,8892357585203887341721),(1757,203543699298603833271004418297796624095009789440016390),(1758,1558304301049856011),(1759,1396207697397170198),(1760,1396207703839662130),(1761,112443752355270242096021554),(1762,120960172171409),(1769,134156258082877),(1770,1026940026079535257),(1771,3209985700644520198170),(1773,14832697458),(1774,1026941675816779983),(1776,123324084731801904668377138),(1778,10884029392041627942946),(1780,1121515068431245496),(1781,14462706763836066160646),(1782,9150404794861318774800),(1788,11812552719),(1789,1121528813870317752),(1790,117659958722583),(1791,16174686381),(1794,269901153960467280018316476444),(1795,864770297587572761),(1796,13208332681419566997542),(1797,594280739987744657372539518998),(1798,9150512902143969075257),(1799,810742502202245148),(1801,1080962878159519856),(1803,27203930336646697224339496),(1805,1288079523153321998),(1806,1026919682966642856),(1809,931005871798895127404382470200),(1810,124807523311784),(1813,132504104665261),(1814,98967590600794),(1816,16643981339),(1817,136903694672053),(1820,1292583676697788442),(1821,9150666051479267893455),(1822,1288072926284922897),(1824,127005875323022),(1825,1040450275608486038),(1827,69823878775441777262977166),(1829,10469457947),(1830,72544146350521829964587151),(1832,65289853522526062416937096),(1834,1121515066753458342),(1835,1026935077941280921),(1838,1085489020191244448),(1839,111225898279986644271079472),(1840,100949475365900790123339790),(1841,9187505471138766872729),(1842,648581026087968817),(1843,1288061931168702478),(1844,487301631484064890391735115939970007236679),(1846,100617193644201),(1847,117657945956491),(1850,16175112399),(1852,9187564033879257505968),(1856,15503646887),(1857,284753715345052496971002429465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2386822 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x255c2c783c914a9 0x151c2d2814b0f82 0x78c4cf84010186 0x11c480857103d6) (w 0x3de01480f71206 0x1d5429b815b1165 0x1ed43b88d508297 0x113420c814b131e)) (q (w 0x20c4483892d0a76 0x23a20a5c0290a96 0xa42a3814b1522 0x30c07b89231252) (w 0x11c4cf84010b86 0x11e0f5802903c6 0x1dd207bcb4711f1 0x267c2008047168e))) (q (q (w 0x11e014854303d6 0x22f20a5c151111d 0x111a0a8c0410166 0x1e6a023c029008e) (w 0xff41ec856b033e 0x46427c899f126e 0x7ac0208a670f76 0x7ac4794169861e)) (q (w 0x9e40b483990ad6 0xe0a0b4c0470052 0x1dc40cf81c901b6 0x2e8c0b4854b04f2) (w 0x2d1c20086e50806 0x7ac4cf8b990ad6 0xa601485430076 0x211a06dc41908a9)))) (q (q (q (w 0x23044cf416988e2 0x152c414899e84bf 0xd2e455899e8553 0x65a1c1caeb1c95) (w 0xd9c45c43d19c72 0x127c2fd43e39042 0x100e28389dc87cf 0x1bdc6b489f31475)) (q (w 0x11be36586990d92 0x22f21d7c42b075d 0x1f5226ac803062a 0x1f7a2bec8870356) (w 0x1faa318c8bd0356 0x19f6464892d18d6 0x175a3aac08b02a5 0x231420c87c10efe))) (q (q (w 0x18723b8c041117a 0x2434490461d88e6 0x23dc4968905124e 0x1eee52f8b9a8f37) (w 0x23366538cbd0ad5 0x1aca469c1c519ad 0x12dc16880eb1b3a 0x3540998a990602)) (q (w 0x1aec34c83c90796 0x1b2c4f88bed16e2 0x1f340cf87a30116 0xc7428380ff038e) (w 0x1aca1e5c0ab1032 0xf407583d30db2 0x4cc09a84b705a2 0x2dc436580d50d76))))) (q (q (q (q (w 0x3552359c5070336 0x3ac417848b05ba 0x423386b5090e 0x4cc06484e5096e) (w 0x1af434e874d0f52 0x1bec37a8083010a 0x204c40f82ff153e 0x141c31e80ff033e)) (q (w 0x1eaa16ec819063a 0x169c51786551a62 0x11ac243882f0916 0x141c31e808308ce) (w 0x20840558819063a 0x187c01f46d98796 0x163407586530d6e 0x4cc18084b705a2))) (q (q (w 0x3544a386bb0d32 0x1b640cd8b710d96 0x1f340cf83cf05ba 0xc7428380ff038e) (w 0xf2c41080ab1032 0x1aec09a403f877e 0x66c35986cb002e 0xc7428380ff17da)) (q (w 0x206415c8830802f 0xf4a06ac81b0156 0x1af43958135007a 0xbfc6eb86fb1602) (w 0x206c00b808701aa 0x67c409881f007e 0x141c07f81c70f9a 0xf2c0558819063a)))) (q (q (q (w 0x13043d9882e802f 0x7e40758295096e 0x7c437186b504ea 0xc0416886930002) (w 0x4cc54c80c905fe 0x121435f86fd0412 0x1d3c0418087010a 0xc7400b84e713e2)) (q (w 0x67c409881f0a0e 0x206407f81c70f9a 0x113c1b940018156 0x9dc13c87090106) (w 0x7c4109826f0d5e 0xb5411a82370412 0x2fd41af8d690606 0x1b2436586f70d32))) (q (q (w 0x204c413881f0542 0xae44168383104a 0x76200bc81b1062 0x1bac4cc846700ce) (w 0xfe734858e807b 0xc9c40c80ab1039 0x2ca445c40c9863a 0xf3c0fa859481ab)) (q (w 0x2f5c4eb887681d7 0x24dc3f642dd893e 0x24740d781b11022 0x32c1688b3886e7) (w 0x5d41c6838f0492 0x32e362871702ee 0x5d60ad83670999 0x1fba0bbc10313bd)))))) (q (q (q (q (q (w 0x59439140c98192 0x175a124c101128a 0x1642168c42d086a 0x22b210fc21f0426) (w 0x225a1e5c8af0ae2 0x2f4441843d398e6 0x10d639c8458885b 0x2b2119c233081d)) (q (w 0x2b646087d91002 0x6ac3e587e31001 0x254a056c0ad0352 0x9d2207c49f0c8a) (w 0x10a423444b79a22 0x1636019886a8983 0xca2329c1650a71 0xc3c57746af864e))) (q (q (w 0x1734205898c8d67 0x350447745c98b92 0x16042bd88fd122e 0x88611087bc8d6b) (w 0x82435bc0031605 0x1af63a684e48d77 0x20a2362c00510bd 0x29ec36cc8c1034a)) (q (w 0x145c098819f0ad6 0x2ac50c81191432 0x1bee04c82088dd7 0x4c450c86d9126d) (w 0x4c40e08a188e13 0x79452c46d98db2 0x1cae08c8c0e8e47 0x8c62cd82311a39)))) (q (q (q (w 0x159a08ac1150d89 0x2e5a3d1c5691baa 0x15ac2b3899f0a86 0x2e5424547ab9052) (w 0x20a43d58515182a 0x20c424f85f48f57 0x3243f781031036 0x20644148b8d0a42)) (q (w 0x20cc27e88230156 0xaa42fac0410cee 0x1ece02081c511a6 0x275441684190a65) (w 0x17d43a388210a76 0x40c0008bd70072 0x1ecc41887ef093e 0x13f4055881909b2))) (q (q (w 0x209402086771066 0x1fbc07f80168003 0x1eac28b819f0beb 0x2ac40c80011046) (w 0x291c00b40018082 0x1d1e0cf80ab1032 0x1eae3f382851189 0x1ece6a68d491851)) (q (w 0x25123d7c7af15d9 0x142c6481f81fe 0x162ba8b3d18b2 0x30f22c6c9bf0d1d) (w 0x98c5fd47318e62 0x34cc42c425784ae 0x2eea131c1cd03a2 0x21c574482380da))))) (q (q (q (q (w 0x212242fc19b032e 0xfcc4c24849837a 0x328429c860b0966 0x1ce43ab8a170aae) (w 0x21de20c896d0f82 0x21da397c37d0e5d 0x32843e08a171cbe 0x334a43bc96d0eae)) (q (w 0x321c42d818b00f6 0x1ee2a585691646 0xa142228b3710ed 0x235c03d87eb092a) (w 0x11344838919122e 0x2324020892d02da 0x152c2b4846b150a 0x24dc2d889308317))) (q (q (w 0xe3414287eb0fa6 0x24640c58361071e 0x1c5c4648037125a 0x36a0c5c0410cfe) (w 0x1fac6a884458116 0x25b439c818b037a 0x24b422689070082 0xbb432d878e8317)) (q (w 0x6fc3978c85073e 0x152c0c5841506fa 0x6f473288c88317 0x2db45a745b1837e) (w 0x236608089de90ef 0x3fc3e4831d1585 0x159c5498a6291df 0x1a0436a893091e7)))) (q (q (q (w 0x18fc64248f79232 0x359426b463f8a96 0x337429480c106f6 0x259e1b08b50929f) (w 0x15a24bac1c711ed 0x34429c49859cba 0x25b43ab815f1582 0x4c1aa80d29317)) (q (w 0x4d417f804d05b2 0x1bf41fa86110266 0xdc46b84850d7e 0xbfa009c89b021a) (w 0x1bf407f8ac106aa 0xe3c46440d38cfe 0x4d60418a108267 0x4ca16cc445120d))) (q (q (w 0xbc2099c279052a 0x332c26b44458682 0x1e8a1cac3951102 0x20c0cc46bf838a) (w 0x26864f5856a9327 0x23a2099c1331101 0x18e433d49ab965a 0x120e2418a370a9a)) (q (w 0x85416080cf032d 0x245c44d8b751262 0x3bc22246398fd6 0xc54498880f0c6e) (w 0x183c31c4445862e 0xa3426b8445052e 0x220414a88c90522 0x6e46754639855e))))))) (q (q (q (q (q (q (w 0x358c07782f10c6e 0x153433d42f19102 0xc9c49886370b86 0xc3c48c82f1101e) (w 0x26aa178c4451136 0x18e417886150906 0x135c1b289ff0166 0xa3414888c90fd6)) (q (w 0x246413c8295052e 0x1c5c4b6869d1102 0xb3c15783610cfe 0xbc60f282f0888b) (w 0xabc07c82f71675 0x25b434e8197061e 0x33243da88f88907 0x195c16f807d1246))) (q (q (w 0x193c49885b90692 0x19ec31489070906 0x16942a6846b1252 0x246430b8b790c32) (w 0x1efc4a3896d0e72 0xd26243846485bf 0x241c43d88e91326 0x1a7420989290bbe)) (q (w 0x177c49485db12da 0xd8422289ff05be 0x1f043bf8adb099a 0x8342c581ee85bf) (w 0x17a467e85d91afa 0x7be49488810bbe 0x7bc50385bb0cf5 0x12ec314879f0dae)))) (q (q (q (w 0x246403f85a50c9e 0x1f043bf87bf128e 0xc3c33b89310156 0x7be44089cf18ba) (w 0x232225dc0d3101d 0xb3c22282df03de 0x7be2668adb06c2 0x2faa113c1e3044d)) (q (w 0x3fc5a482df83e2 0x25444e7880f061e 0x220414a84d706ee 0x286a222c0ab1136) (w 0x111466589c1038a 0x19dc14a807f044e 0x22040f780410156 0x2b6c24180b283df))) (q (q (w 0x9e4222c8c90082 0xddc0df863e8907 0x2204147828909ae 0x2bd460288f88b87) (w 0x1a042308931077e 0x10f4565850b11d2 0x3142f7857909fa 0xe14623867b120e)) (q (w 0x24a41bb80ab1136 0x30440781ef125a 0x2204147828909ae 0x170e24185c31062) (w 0x1a0418e80d30999 0x2ac44d86371262 0x30440781ef125a 0x2204147828909ae))))) (q (q (q (q (w 0x1a0428540d38906 0x167c31cc9310bdf 0x2ac44d83990abe 0xa2426b80c1101e) (w 0x18e231fc881051e 0x241c31f839f067e 0x30440780d30b86 0x135c1bb80ab1136)) (q (w 0x120c440828f0512 0x182a069c1ef125a 0x1a4444d44839a52 0x16c422245c38156) (w 0x152c0f7892d0ad2 0x1fac14284828c7f 0x120e23584890dd2 0x1a844ff878b0c7e))) (q (q (w 0x24b448c88c9099a 0x170c407463f83de 0x170e48c863f15a2 0x241a184c33b0611) (w 0x1cc0418059083e 0x7cc49482750562 0xc3c18081f103ea 0xdac1b482b7073a)) (q (w 0x1a641ae835f06c2 0x1b2436586cd0dee 0x20c440780ff17a2 0x226c0df81c50fd6) (w 0x10401888f712ea 0x245c46b88610b86 0x34c0f7892d1102 0x7cc15840599246)))) (q (q (q (w 0x2d141808929083a 0x35441b580ff0112 0x71c418880f0fd6 0xe843978cdd061e) (w 0xc41b0889b073a 0x263c4b6835d0082 0x1b3434e86f70d32 0x245c46b86c90d96)) (q (w 0x203a039c8e9125a 0xd1c0df8089885a 0x7ce020839d0742 0xe7418783470975) (w 0x7d6069836103e6 0xa04084808d08b5 0xd9423c8ac10332 0x21840f981f51192))) (q (q (w 0x24b4069891711ae 0xd8402c88e903de 0x104037830883e7 0xa04160406f8156) (w 0x245c560844501f6 0x232402081ef125a 0x1bc407889b0156 0x226c05588c906ca)) (q (w 0x1cc15782cf03e6 0x7bc069892300b2 0x1cbc4a7808880df 0x10401880899136) (w 0x34c039806f099a 0x1be02c81ef1246 0x104018869d0111 0x1bc1af8adb0e0a)))))) (q (q (q (q (q (w 0x1ea018c1ef01a6 0x27fc2f889190b62 0x1a1405982850fd6 0x41c228406f86c2) (w 0x7c435140738942 0x20c026808704ea 0x1a6444088d71422 0xb844e240898f7e)) (q (w 0x11a40368a1c83e7 0x9d42cb846683eb 0xade0ac89068563 0x135a158c2b10c35) (w 0x1cac40742c194f2 0x220418b83271136 0x14546fd4309861e 0x2cc18783091262))) (q (q (w 0x220414a80411192 0xc2613c88f9006e 0x12542628a6903b1 0x107652f8ce70ace) (w 0x119c0238579000d 0x2c4471d8a3d0a2a 0x173a216c57507be 0xa45cd80c5000e)) (q (w 0x1c28a8874800f 0x145431c880e800f 0x111601b80c58a2e 0x2f4228cacb0fd5) (w 0x267c22285670aca 0x261c2cc889b07ba 0x34c11a88ed000e 0x23a40c5883102b6)))) (q (q (q (w 0x24a44598907085a 0x2464184892d0aea 0x1e47c8881006e 0x1f0402081c708a1) (w 0x159c4dc8557131e 0x267c41880c50613 0x23a41df83dd0316 0x261c58885991136)) (q (w 0x22cc2ba80371232 0x24a449688f9120e 0x145465340c59102 0x37c530874a87bb) (w 0x2fc27c84f3168e 0x62c4188309077e 0x15d4640892911d2 0x159c2e7892d120e))) (q (q (w 0xf7448c8b9b133e 0x3144408007044e 0x208c6d1430991f2 0xf7418483df03b2) (w 0x320447c80c5044e 0x31600388810aea 0x7bc1bf815b1061 0x220448c82351542)) (q (w 0x37e43b541d9806e 0x37c38e867b03b2 0x13e4279860d092e 0x15d401b85990b46) (w 0x290447484191166 0x159447c89071252 0x31448c80070b76 0x226c40f880e83b3))))) (q (q (q (q (w 0x1f0402080ab038a 0x155c39d898f090a 0x23a423581d9077e 0x24a401b8a410aca) (w 0x16ec5ca89071166 0x31448c88f9000e 0x297c2b189e483b3 0x3142dd8b9503b2)) (q (w 0x1e00388f91232 0x1532062c1f11545 0xc3c03741d9932a 0xdc44089fb0592) (w 0x226c5e289068613 0x19fc38784850612 0x10400380370d42 0xdc0704309870a))) (q (q (w 0x1c08683850082 0x1d41aa896e87bb 0x10b61c280411582 0x121eec3dd120d) (w 0x168c13a8d3b08ba 0x24b41ee889b0406 0x1c26c88810612 0x22dc59543098aea)) (q (w 0x226c1fa810d062e 0x1bf42428007006e 0xf761c280410cfe 0xe52184c3091165) (w 0xe561d1839d06ee 0x20c40df89bf0581 0xe541878b49056e 0x220401b81f103fa)))) (q (q (q (w 0x2ac44d8007021a 0x2322160c3091192 0x3932222c3090e5e 0x168c2cd8c59133e) (w 0x55c0f78c811712 0xdc48c83951166 0x23242ba800709b2 0x9bc11a82750612)) (q (w 0x111441888810582 0xefc4f3892c83df 0x141c50884e70d02 0x32ac6b38931101e) (w 0x226c0868575006e 0x20c1fa86cb0e92 0x2ac44082c104ea 0x7bc00383091192))) (q (q (w 0x1c7c1e3868883df 0x1a940ed84990942 0x30144838c3f0856 0x298c3a482370472) (w 0x167c36580d309fa 0x20c44988ab502ae 0x203c0df831d0632 0x4341bb8a25073e)) (q (w 0x246448b88d710c2 0x2ac44d8007006e 0xa2426b82cb1252 0xc3c44081ef051e) (w 0x13f443f42c19166 0x22cc2cf81570b46 0x9a450886811262 0x135c2ba80370106)))))))) (q (q (q (q (q (q (q (w 0xa54496828f0512 0x226c003810d1102 0x20c40f783990156 0xc260e2880f037e) (w 0x55c06987131691 0xb040f78881006e 0x2ac44d8007021a 0x22cc18481bf1062)) (q (w 0x1bf4062859c81a7 0x1a0439a867f077e 0xcfc49888cd0a0e 0xddc512839f101e) (w 0x15d4003810d01a6 0xa2426b80ab1136 0x220414a892d051e 0x482062c2c103de))) (q (q (w 0x2bbc06e89ff0372 0x80c18385a3181e 0x15d400384d91102 0x2324059830f0f72) (w 0x1040f78279006e 0x6e44ff40d3818a 0x226c18a880f01bb 0xdc3dc80b301a6)) (q (w 0x232402081ef04f2 0x30a459040d3818a 0x1b5468e4121890e 0x1c26c89190242) (w 0x2e240f781ff01a6 0x48644085750406 0xdc62c86b30165 0x7bc13c800709b2)))) (q (q (q (w 0x168c06288c90082 0x1e44085750406 0x34c48c899b0241 0x356c5f04007800e) (w 0x14a42b5856714fe 0xc54498880f1b56 0x226c05983dd061e 0x10446480d3000e)) (q (w 0x24640f78279018a 0x3742b34007806e 0xc5440785291bb6 0x10449887b90166) (w 0x31601b83851656 0x22cc49885ef120d 0x3044cf880f193e 0xa2449685cb09ae))) (q (q (w 0x3144648295051e 0x220448c82790af2 0x222069c007006e 0x22601b8ac102ae) (w 0xdc0458153120d 0x2c3c0b940dd9062 0x8d4340826f1262 0x26942438059125a)) (q (w 0x22cc0ab80dd11d2 0x203c3f580ff0112 0x6fc0e281c71062 0x1c01b88811232) (w 0x166069846b1252 0x29e44e08c5d09ad 0x23a2044c8810746 0x164044412182ee))))) (q (q (q (q (w 0x40c41f405981a6 0x148447c8907101e 0x24642438a7d172a 0x2262b384fd000e) (w 0x24c4694877d12b5 0x104003851f0a42 0xa1406240d389fa 0x34c64380c58fd6)) (q (w 0x267c2b38089125a 0x1d3446482f31232 0x22602c804112da 0x16446480c51259) (w 0x34e5e888b2818b 0x6f40e18831101e 0x23a20a9c67f090a 0x203c07f8037158e))) (q (q (w 0x22c600890682e7 0x5cc400883102ef 0x1fac062848711d2 0x19fc242808902a6) (w 0xdc48c80590082 0x1fac01b817680b3 0x6e440740899062 0xdc563808901fe)) (q (w 0x19fc24287eb0082 0x15a2044c3850082 0x14a440740c59bb6 0x2cc59583151262) (w 0x54e1c28041006e 0x145c0448ae111d1 0x104c06289190f6e 0x1c5fd82350bb6)))) (q (q (q (w 0x1dfc494861b05e6 0x9e430c85df0f82 0x1046ed856502a6 0x22602c8881070a) (w 0x145447c8ae10241 0x22440789dd1262 0x177c11a85db0826 0x9e430d861917f6)) (q (w 0x376c2b284fd02a6 0x10435087c10efe 0x1c4918037070a 0x220402c892905e6) (w 0x164c11385cc8113 0x232414a861b000e 0x22602c88810112 0x2b02062c05917c5))) (q (q (w 0xb1a090c037056e 0x104c4ea83c5079e 0x2b84364821b0062 0x22cc48382a1097a) (w 0x298c47c8e0b0856 0x48434089310a2a 0x6fc407883101fe 0x245c43081c5038e)) (q (w 0x1c49180371232 0x224496892905e6 0x376c2b480c509fa 0xc54074403180b2) (w 0x203c07f87c90336 0x16c43f588310386 0x1c3c35c8485050a 0x2324350867f02a6)))))) (q (q (q (q (q (w 0x376c2b480310082 0x235c43080c509fa 0x24b402c8037122e 0x1bc03a40318112) (w 0x24cc407831500b3 0x1902037c031006e 0xc5440789ff0a96 0x1fac14287b90166)) (q (w 0x1be018803700de 0x20c4748c1319b5 0x218c70d8aaf11f2 0x325c3f5853b120e) (w 0xbcc01b8aab1266 0x29f444083b11252 0x1d2044c9190766 0x224407831513fe))) (q (q (w 0x19fc24280371062 0x1bc496896d0eae 0x4c47c40898062 0xc5462484fd0a26) (w 0x20042a5880f0aca 0x1c3c33f82f30112 0x1bc4968a7d0d42 0x4e48c80310766)) (q (w 0x3da037c1c51cad 0x1c49189070f6a 0x1ce41d989290113 0xff4202846b12da) (w 0x316018848111d2 0x203c2a580d31061 0x34e48c83b100de 0x6fc6c381211061)))) (q (q (q (w 0xbcc2b285690a26 0x4c46480c500de 0x34c48c80310762 0x121400988c9018a) (w 0x2aa2009c0310cfe 0xf6404188f9004a 0x105c230893b077e 0x14dc4748413083e)) (q (w 0x1b2c1e889d5155e 0x3fc42b81590d92 0x245c43081c70fd6 0xfb40038923006e) (w 0x24b414a8a14804b 0x15ac5f289310d02 0x31602088811232 0xffc47c8a91107d))) (q (q (w 0x15943a484fd0a26 0x9442b853b0d96 0x6fc4188929000e 0xec4037880f01fe) (w 0x10406289071232 0x6fc07f80dc804b 0x1204474846b1252 0x253c40784910fd6)) (q (w 0x123c49686811262 0x4c0208031004a 0x20c45658906818b 0x1fac0628a850a96) (w 0x1204248892d11d2 0xc40098025091e 0xb1431d40139252 0x27fc2a582f10cf6))))) (q (q (q (q (w 0x4cc05984d706c2 0x185413c8291051a 0x1c3c46480370c32 0x10444084870d42) (w 0x96009889b0156 0x1adc5208a5f186d 0x179c243866f1522 0x2aac4ee880e8063)) (q (w 0x232401b891909fa 0x316009889b0156 0x1c48c80310049 0x96009889b1102) (w 0x2aac49886af101d 0x1c491891914c6 0x4c44d80ab1192 0xa14280403189fa))) (q (q (w 0x32bc5a687eb0a2a 0x19bc2b28031087a 0x1e2c44088c90bbe 0x248c012892d0d42) (w 0x226c0558041000e 0x59402440d38026 0x22cc483867b06c2 0xca44a4830f0c52)) (q (w 0x1a843d480371262 0x2ac02080071246 0x24b42b284fd01a6 0x34e009889b004a) (w 0x203c50e81010269 0x14a447c876107d6 0xec40698af50d76 0x10401b85650062)))) (q (q (q (w 0x4c44d88810156 0x34e0038025125a 0x14645488c35088d 0x175429b40dd8d76) (w 0x22cc57f815b02ea 0x23244948a91077e 0x1efc528896d0eae 0x14ec05580411246)) (q (w 0x37449889071062 0x152c012892d0062 0x34c48c899f0a8e 0x34e00380131136) (w 0x56c0ba80cb06b5 0xdc48b88b313fe 0x10433f869f1192 0x20c4009889b0156))) (q (q (w 0x1e2c24180d28197 0x2464012892d0d42 0x2ac4648041000e 0x27fa012c0131136) (w 0x232401b87b90316 0x226c05580411252 0x17c401288e90026 0x321c28f896081a7)) (q (w 0x246406982850fd6 0x226c05588c9000e 0x162069c5f10026 0x19f449b880f064e) (w 0x17c406989311a52 0x1e2c46480371232 0x226c05580410d42 0x1c01288e90026))))))) (q (q (q (q (q (q (w 0x124c16c87ea81a7 0x25b439c80d3125a 0x226c05580411252 0x11ac01288e90026) (w 0x10401b805881a7 0x4c44d80ab1192 0x19f449b880e80b3 0x248c48c85a7064e)) (q (w 0x226c05588c9000e 0x17c401288e90026 0x23e43da890681bb 0x248c01288e90a2a) (w 0x222074c929000e 0x1594332899f0802 0x24c43a5892901d2 0x246402c830f01ba))) (q (q (w 0x1ce4350878b01a6 0x226c055804112da 0x22601288e90026 0x241c29d854b0195) (w 0x34c07480cb8aca 0x2ac020896d0e72 0x93a074c0131136 0x32a07bc3b10bce)) (q (w 0x3a449880f7018a 0x1a840698089125a 0x4c44d80ab0082 0x2abc4944089800e) (w 0x14ec3ab802511d2 0x1594483854b1062 0x2ac020896d01a6 0x23e2065c0131136)))) (q (q (q (w 0x24c440785c711b2 0xc406e89370762 0x34c48c80591aa2 0x2ac02086a10f16) (w 0x9447480131136 0x13f404480071246 0x195c6e940258196 0x179c30c86150266)) (q (w 0x34c01b891914c6 0x2ac02086a10e1e 0x24b406580131136 0x3dc0624031804a) (w 0x10435080d31262 0x1c009889b0156 0x1e012892d0196 0x1c5f2855f0061))) (q (q (w 0x1e06989190196 0x1862009c1a70335 0x80c11880bf08ba 0x1f0c6c1402593f6) (w 0x9445c87c1131e 0xefc10180410462 0x27ec2ba8083017e 0x1162012c0ab10da)) (q (w 0xefc46288b918ae 0xc6055886d017e 0x1f6445d81010025 0x263c0188099182e) (w 0x1fec33f87c1090a 0x80c02080250676 0x21b44fd85750106 0x80c1338cfd0156))))) (q (q (q (q (w 0x3952009c0ab10da 0x9605f82031512 0x22ec39a84fd1ca9 0xefc0208025182e) (w 0x21b41018575017e 0x38f2012c0f90156 0x12143fd8031834e 0x22e462c867f0232)) (q (w 0xa5c30987d908ca 0x21ac07c80251a3a 0x3874001800900da 0x97400982751466) (w 0x261c10188c10082 0x4e055886d0aea 0x90c0ef811114cd 0x26470340258156))) (q (q (w 0x2b437540379422 0x26c45c8c59158e 0x3e405789f90082 0x23b468e82970fb2) (w 0x80c009826f0aea 0x2afa02cc0ab10da 0x44445d87fb0a0e 0x315402c81e10236)) (q (w 0x347414b828d0fb2 0x9bc05f83bf1196 0x15d405788ed0406 0x21b400989f90106) (w 0xdc3fd40598156 0x10408d811118b2 0x3e404182030156 0x2263988772806f)))) (q (q (q (w 0x26c04988b90fb2 0x18f44c480371086 0x162c02082f300b2 0x2fc1df89870b4a) (w 0x27e40418575015e 0x80c009826f04f2 0x199a01bc0ab10da 0x22e460b88bb0202)) (q (w 0x1f6419d87fb0112 0x192414588c70462 0x303c4e282e118aa 0x23b40418279006e) (w 0xefc00989f904de 0x15d44c380bf0b4a 0x21b410188c10082 0x9a410440138156))) (q (q (w 0x255c3d38afe806f 0x1ffc4d286810f82 0x1454408850d100e 0x226403896a80b3) (w 0x7c41f785b504a9 0x2bfc2eb82350496 0x1dfc01f812d0b22 0x18ac209878b12ae)) (q (w 0x16435087c10c5a 0x203434085a712ba 0x202400385710112 0x144c27e84d9100a) (w 0x297c21585151022 0xfe40588070ffe 0x38ec60b80370375 0xfc72385150aea)))))) (q (q (q (q (q (w 0x201c3ff850d134a 0xefc4c78556807f 0x1a04239895f0f82 0xa543fa40598be2) (w 0x203453e85e70c32 0x2a4c3e5857500b2 0x1454408850d14be 0x267c401803f1016)) (q (w 0x19ea044c513100e 0x1934057c3610c52 0x67c13c85a5071e 0x179c5ca86190c2a) (w 0x289c3be40c594fa 0x59450c8367008a 0x1f2c59182090fde 0x20344af80591512))) (q (q (w 0x1a8438b87a9018a 0x297c27e85750cfe 0x113428a88110a1a 0x202c01f88030ff2) (w 0x1042898807133e 0x1f2a044c0890ff6 0x15d402c40c59092 0x178c11b85d880b3)) (q (w 0x2bfc1e187250d2e 0xb5c10f862b0efe 0x256c4ae87c114a2 0x1c2b887f90f7e) (w 0x1fc440686810b4e 0x10ac27e88050ffa 0xfc405880714be 0x145440880891012)))) (q (q (q (w 0x1454044869a807f 0x201c286803f14fa 0x121c1ef803c807f 0x32e49e8556807b) (w 0x267c5a384010dc9 0x201c01f8c9714fa 0x1e040b287f881a7 0x5340cf88031016)) (q (w 0x124c3e5808b100e 0x150c52087ff0aca 0x1fba069c03f01a6 0x12406ec84902ae) (w 0x201c1c782850f96 0x1fec02080d3101a 0x182c2a589b881d3 0xfc1b383870fde))) (q (q (w 0x1fec02080d3101a 0x1f2c06e8d348223 0xe3c07482850fee 0xc3c33285a50222) (w 0x34c406803f100e 0x1a843c5870f0ff6 0xa1406240dd8082 0x201c02280b30fde)) (q (w 0x1fec02080d3101a 0x1f2c433885e818b 0x1fbc35288091092 0x4441b383650b4e) (w 0x1df4190832501d2 0x31418780dd1022 0x201c40287fd0fe2 0x1c3c3fd80d3101a))))) (q (q (q (q (w 0x19fc24286a10f16 0x152c2b340c58082 0x3140cf8a1901bb 0x3163fc8007007e) (w 0x3a604581951c79 0x33140ab85bd13c5 0x67c0e387ef0f96 0x1ffc01f8567082a)) (q (w 0x1fe4062846b01a6 0x11045cc84948223 0x48455d899e8243 0x31401f88070222) (w 0x254c401411181a6 0xefc4ea84f3092e 0x55c73389e30d92 0x1fbc3e584730116))) (q (q (w 0x2b3c29d819f038e 0x1ffc08885650ad6 0x34c406803f100e 0x267a088c7f9018a) (w 0xfc2b281111746 0x4443748121900e 0x35a2099c80701a6 0x1c365830f0d32)) (q (w 0x2c9407c82a10e7a 0x67c0998bcd1c86 0x4843948567082a 0x34c01f88070222) (w 0x1fe406280ab0fee 0x67c07088028223 0x1224721841d01f2 0xfc403848108f6)))) (q (q (q (w 0x34c40686810ff2 0x2dfa090c1111022 0x201c1d98cc5038e 0x4ce06280d3007e) (w 0x101c4bf8dc10b41 0x67c074413587fa 0x1f2c09a849514fe 0x1bf439c8133190e)) (q (w 0xae433f896d090a 0x1fe401f8807000e 0x1fdc08888110d02 0x1ffc23580c50156) (w 0x486069880d0242 0xd641118c9d0411 0xe8c53c8361069e 0x19fc34f82b90742))) (q (q (w 0x9e406280ab0fee 0x1c350878b0c16 0x202423585a70ff2 0x44440886810242) (w 0xb2099c0d3101a 0x106c04182351472 0x1fbc0ab8e670412 0x9e4099819f037e)) (q (w 0x19fc3c584850c16 0x20242d380070d42 0x1a043fc846b0242 0x44440880d3101a) (w 0x48606280ab0fee 0x399c4cf808313b5 0x1a04403867f090a 0x67c2b281111022))))))))) (q (q (q (q (q (q (q (q (w 0x3142b581bf0fde 0x203401f81210ff2 0x1b443ff413381a6 0x1fbc3e581570266) (w 0x15ac0cf81bf038e 0x44440886810242 0x34c40680c50ff2 0x22c445403f807e)) (q (w 0x22c47541118faa 0x141c48441218fda 0x139c274849f1006 0x151453e8d008267) (w 0x53460a8b94826b 0x5344cf8db682a7 0x1a0444e417399ae 0x5de02080ab1132))) (q (q (w 0x62e2a385e70cf5 0x27b20cac0ff007d 0x7a40f18e2b1846 0x65a0ddc6770156) (w 0x7141a741e188de 0x2ac1d0839d03df 0x2b240a541ff8082 0x52e02080ab0096)) (q (w 0x71c5f28d5f11e5 0x93e33686608437 0x1041bd837701b1 0x188c6bb8bd084ab) (w 0x99e15c85810af6 0x2ac2af86791849 0x128c06b42698082 0x55c07d82bd01ca)))) (q (q (q (w 0xda415a835a81af 0x2044340880c81cb 0xa5e086804a8517 0x8241ce8c5d03fd) (w 0x35fc5d341ff8082 0x5dc14584cf0916 0x35cc07f80d2856f 0x297c0a540d39692)) (q (w 0x34c3fb8111110a 0x13f402080ab0706 0x165c2b28a910002 0xadc0c5807f0c1a) (w 0x19ec67e800703e2 0x2ac0ff81ed05da 0x7140cf839d061e 0x8241d081bf038e))) (q (q (w 0x158425440018082 0x600080410742 0xbfc26782b9000d 0x2e9c42b86cb0d32) (w 0xe7418781bf0916 0xe840e2828b01fe 0x600081770082 0x122c3d285710139)) (q (w 0x34740df8697175a 0xc740f8839f1236 0x73411b830f0426 0x1a641af8d690606) (w 0x2ac436486cb0dee 0x2e9c15c80ff02ca 0x133c5d080070aea 0x36416580c10516))))) (q (q (q (q (w 0xa2414981770842 0x8240008295051e 0x25e43ed40018082 0x1164052851509e6) (w 0x8c0b8804b092e 0x61429c801b002a 0x15c42ea83ad0e7e 0x35c34b87a5013a)) (q (w 0x18f402080ab04ce 0x1b344c786a913aa 0x73451d836b01ca 0x1b2437b835f0472) (w 0xc0c6b4821302b2 0x5b415086cb0d32 0x201419640158572 0xdac0e68213002a))) (q (q (w 0xd7c0728d690606 0x1b2c37b86991476 0x1041c282a10d92 0x5b455b81590c7a) (w 0x6546b940158572 0x14545eb804a813b 0x325434740a589fa 0x543658749014a)) (q (w 0x5b40ac8ab7032e 0xa2413c8d530156 0x337404e80070526 0x5602082090002) (w 0x3254707854b0829 0x10410480011aa6 0x27d4558868e81a7 0x6fc3a340d78fe6)))) (q (q (q (w 0x121406b833f073e 0x1454052804b0e9e 0x2ac04e801501a6 0x1c14982891aa6) (w 0x104104800119ba 0x24fc124888a802b 0x14540df88850096 0x32541cf8cd509fa)) (q (w 0x20ec0d3833f0c6e 0x354c05587f70faa 0x19dc00382930512 0x104104800119ba) (w 0x6fc3d8874e81a7 0x69c64a839f014a 0x1f9c4058d6d18de 0x3374069809d002a))) (q (q (w 0xa4c1448d530156 0x402080070412 0x19ac31a8ddc802b 0x30bc6198bc281a7) (w 0x19ec32f85470ac2 0x228c67e8ccd01a6 0x22c43eb80a51596 0x1d24457881b1156)) (q (w 0x2d24365846f03e2 0x19dc6a9809d1b12 0x71c0cf8347061e 0x2ac1ce8d8b000e) (w 0x541d081bf0002 0x197a052c0410412 0x15846178c331786 0x4bc33d85470abe)))))) (q (q (q (q (q (w 0x433b8d53047e 0x181a06bc2090082 0x169423581db0506 0x39432f85650892) (w 0x285c2ef84fd0a0a 0x19ec025814b0dee 0x267c63886c90d9a 0x9c0ef8e67054e)) (q (w 0xb4102808311f6 0x35c1378da304e6 0x15d4003819f061e 0x222441c88851b16) (w 0x1fdc44c88931122 0x91440c87d5068e 0x354c1ce833f1076 0x6fc0e3893f1116))) (q (q (w 0x433b80150742 0x82405280410156 0x35c32d80d281af 0x24fc4458893073a) (w 0x541d081bf038e 0x10405580010cee 0x11bc5e84015814a 0xcdc45388030706)) (q (w 0x104055888f104a 0x1a646df85a2814b 0x35d42ac86cb077e 0x6fc02585cb0706) (w 0x198427e85150a4a 0xcfc31b8c95073e 0xcdc2ba86771aa6 0x223c45380070572)))) (q (q (q (w 0x23fc10d8cb70156 0x8240008cdd002a 0x6fc05240d38082 0x34c71689c10512) (w 0x46a98cdd000e 0x600a80410412 0x3ac30085ff1b75 0x22c73040158b22)) (q (w 0x145462c80c2814b 0x19846a68c4b0daa 0x19b450985670ad2 0x9541c983970ce6) (w 0x82414a828f1c4a 0x104000837706f6 0xc3c741804a8187 0x284c71684fd0a2a))) (q (q (w 0x264440382b91a0e 0x8240558c4f000e 0x104000837706f6 0x93a069c63d0186) (w 0x34c1a28001044e 0x34e02082090186 0x9bc3858d7d03a5 0x41bd82091a2e)) (q (w 0x2e9412a40d78082 0x41bb837b0412 0x89c03f40d98082 0x34c06c820900ff) (w 0x782075c0410186 0x3ac245809d02ae 0x359c000837d033e 0x30c02080d301b2))))) (q (q (q (q (w 0x34c06c8535000e 0x30e06180410412 0xdec41d828f00fd 0x104055800106ee) (w 0x2dcc0cc407f8412 0x2c5c1e98111092e 0x377431480071ab6 0x1d2c5458de9106a)) (q (w 0x359c025851504d2 0x67c449821b068a 0x1fc0bb8c7d02ae 0xdec41d8209051e) (w 0x2ac061881906ee 0x34e020800106fa 0x7c435289e90b29 0x9bc06383d301ca))) (q (q (w 0x29444580d7000e 0x1bdc528898f112a 0x1b2436586cd17fa 0x136411a8239046e) (w 0x34c3fb870316fa 0x5dc10d87d502ae 0xa3c6b3807f1132 0x225c41d8819041e)) (q (w 0x20e444488911126 0xd8410480ab0186 0x41bb837d06f6 0xacc00a407f8082) (w 0x1c0f885710606 0x28e413780c70106 0x2944518d1701ae 0xdf440d88af115a)))) (q (q (q (w 0x83c450883d1152 0x71c3eb819f1162 0xa3c63e81c5013a 0xddc1bd868f0412) (w 0x2ac03f88850cee 0x1a6426c80410002 0x263c35486cb14a2 0xa3c64740158d9a)) (q (w 0xddc1bd807f0d1e 0x30e10480410002 0x228c0418d171471 0x136400a8e3d176e) (w 0x71c3eb819f0186 0xa3c63e81c5013a 0xddc1bd868f0412 0x4055807f110a))) (q (q (w 0x19b454540158082 0x2ac00a804b0a2a 0x1fc1bb837b0d1e 0x66a00ac0410002) (w 0x22c0f8809d135a 0x67c18e88a319fa 0x1f5c3fc812b0c2e 0x7ec6b382270746)) (q (w 0x5426788b518ba 0x1fc442868f051e 0x2ac000837b06ee 0xd42000c0410412) (w 0x1bbc06540158232 0x311437383cd0de6 0x294420c812d0476 0x30ba020c0010f7e))))))) (q (q (q (q (q (q (w 0x28c3dc407f8a8e 0x445888c712e2 0x34e37c88b88187 0x35e3f281ab1185) (w 0x127206cc00112d9 0x6a43e540e58002 0x57c03940eb8356 0x52e4d888c680e7)) (q (w 0x5c64588aff1159 0x1e420bbcb6f08a9 0x62e10c82b90622 0xe420cac5751029) (w 0x432a41d38002 0x7ee000864e83c3 0x180a0ffc0010c11 0x430242058002))) (q (q (w 0x926000838c8477 0x2842127c0010c15 0x438a42558002 0x9a6000896e84cf) (w 0x1eb2141c0010ec5 0x4350428b8002 0xade000867e854f 0x1ef2160c0010f7d)) (q (w 0x43e042c78002 0xb860008ada85b3 0x16ca178c0011581 0x45b643098002) (w 0xcb600089588633 0x2cd21a2c001173d 0x451743518002 0xd7e0008b1c86b7)))) (q (q (q (w 0x1ee21b4c0010e6d 0x4368436b8002 0xe3600084cc86f7 0x388a1c7c001158d) (w 0x469a43918002 0xe560008d428727 0x3821cbc00112b5 0x460c40e18002)) (q (w 0xeb60008d1e8733 0x17b21e3c0011529 0x44be43cd8002 0x38e00080e2879f) (w 0x112059c0010165 0x420d40458002 0xf7600089ba87a3 0x1f1a1f6c0010a15))) (q (q (w 0x44f043f58002 0x100600089de87ff 0x369a048c0010121 0x409644078002) (w 0x105e000887a825b 0x270a20dc0011779 0x40bd441d8002 0x107e000873482f7)) (q (w 0x1cca024c0010091 0x407344218002 0x5d6000817481cf 0x187203ac00100e9) (w 0x42f9443d8002 0x48e00081228883 0x1bfa222c0010d4d 0x432844478002))))) (q (q (q (q (w 0x88600082208893 0x262a228c00110ed 0x406544598002 0x32e6f687d88003) (w 0x12b2230c9711161 0x2b1445e446f9a42 0x1bf415b44839186 0x2ca247cc210917)) (q (w 0x105c445449992d2 0x105c1a4888a893b 0x12862ef888f112e 0x3682002c2030009) (w 0x2394254c2d90ae2 0x35ec2ec44bb91c6 0x177c16c877f082e 0x177c11a84bb046a))) (q (q (w 0x13361528aec898b 0x398c0978e331b0d 0x5fc33486631516 0x1dd412c85871206) (w 0x41c5c7828a899f 0x133c495850309fe 0xc2424f817f09fa 0x243c3ba83c91206)) (q (w 0x41e06c874d10b2 0x67c44b81870dd5 0x3e40b280e107a2 0x240c45286710cde) (w 0x24034805f020e 0x247c12188af0006 0x8d42ef84bb098a 0x8d41e8405f84b2)))) (q (q (q (w 0x39546a54107915e 0x21ac277812f0c1e 0x261c05f825d04ea 0x19400485750406) (w 0x225a0c3c2590482 0x17c0b28187020e 0x5940834187915e 0x61c0028897115e)) (q (w 0x240c12c824100be 0x229a002c2590486 0x1282083c8a3082e 0x8d44e7830f091e) (w 0x9641208065084e 0x105c45c41878ce2 0x7c40838187117a 0x4c00282350bbe))) (q (q (w 0x183c2cd418780be 0xc5c610428b99fa 0xadc484888f0dfa 0x38342474427882e) (w 0x61c08384271116 0x7c400282350bbe 0x9042ba828b0406 0x5220c3c05f04b2)) (q (w 0x16e45528b0b145a 0x179c1458265030e 0x90402f85750b0e 0x2bd20a4c66904b2) (w 0x52460484430cde 0xae40868302830f 0x127624e888e891f 0x41c15b86fd091e)))))) (q (q (q (q (q (w 0x7c410181870eea 0x1402f82350bbe 0x31620c3c2590482 0x17c2ba818715ea) (w 0x3024221866f0006 0x109c45e41878292 0x153c610442791ba 0x105e21384171116)) (q (w 0xe741878c210939 0x41c15b86fd082e 0x33640f8820304ca 0x8d42ef8149030e) (w 0x194002805f0aea 0x90c33882590482 0x13e43ba400584b2 0x19624b85fa80bf))) (q (q (w 0x37f2002c005000d 0x22b2083c0f9138a 0x90a0a4c8af065a 0x1412c81878e22) (w 0x30242218d2a8483 0x90612c80050482 0x27212cc9b70339 0x3047164265838a)) (q (w 0x8246658beb051e 0xc5c0f88803117a 0x9a4181830f063a 0xadc37e888f0572) (w 0x105e45380071212 0x13f426d84f30ee9 0x125c70b832503c2 0xabc38c86270c56)))) (q (q (q (w 0x22f466783070596 0x240c00385710156 0x13f45864307877e 0xc1c18781e102a2) (w 0x93c1f781f108d6 0x178c2f08aff19e6 0x24045e985710b4e 0x15d413c8e6d1a96)) (q (w 0x255c50b89051206 0x251c163879705b2 0x2ac00389090582 0x3334012826e82a3) (w 0x3032012cc89060a 0x169c67981f1199a 0x322401289fb1202 0x255c482890302a2))) (q (q (w 0x105c003890905b2 0x105a012c20901f2 0x136c26f862714ca 0x13f41df84f90eea) (w 0x24042b8832915fe 0x241448185750462 0xb1c3cb82d912ae 0xc3c01280071212)) (q (w 0x8c62d38cf282a3 0x223c1048d4b1202 0x5440f882231842 0x24144818575061e) (w 0xb644ab82b70dfa 0x54645380071212 0x332c0fe80c11a99 0xc7445e88030412))))) (q (q (q (q (w 0x223c15c8c210dda 0x7c411889011d02 0x1bf4482890311fe 0x242416c8957056e) (w 0x7f60a888a7000e 0x8b4183cbeb0411 0x240468e859b03c6 0x240c2ba823107df)) (q (w 0x242416c8957120a 0x17a213c00703fa 0x189c27e84dd077e 0x1c2b8832915fe) (w 0x8b4113820880bf 0xbe402f83ee844f 0x223c20b82b9084e 0x940a881fd0616))) (q (q (w 0xb6416389570f2e 0x240c00385751212 0x1a32012c8a7120a 0x1b8406383d102c2) (w 0x32040fc81df046a 0x8445f58ccd04de 0x2134467857504f2 0x8240f8858b000e)) (q (w 0x191c19b405f914e 0x93c23582f315d6 0x241445382d9142e 0x34441b8632818f) (w 0x188c31384b505b6 0xf441c985d10472 0x169402f823b018e 0xbfc0f8801f0b36)))) (q (q (q (w 0x213446785751842 0x9431e89051206 0x285c15b86fd0572 0x1c163879705b2) (w 0x34441b405f914e 0x8ea063c6271b86 0x12920a8c1ff07ee 0x43e3cf810f0e82)) (q (w 0x370c06384b501a2 0x5442e886230c4e 0xe4c11c823705aa 0xb6450b82b907a2) (w 0x43a0fec2c70f2e 0x189c6e180c7096a 0x31e0a885d10c46 0xc447168ccb1179))) (q (q (w 0x31a087c30f0596 0x285c15c8239046e 0x334163879705b2 0x16fc4cf40c783fa) (w 0x38b431b86610cf6 0x15d465588ff1996 0x22f41c4844e82a3 0x7fe47e884d119e)) (q (w 0x5442ef86690835 0x31c1ac836103fe 0x213446781fd0326 0x1a7c15c863d1206) (w 0x229c16c8a17056e 0x32ac087830f0b16 0x38b2063c0070aea 0x7f6665839d06ee)))))))) (q (q (q (q (w 0x1a941ac82390209 0x7f445e827d070e 0x43c06382790432 0x213446785751956) (w 0x1a7c15c890311fa 0xc3c4538007056e 0xe1c1ac40c78412 0x7f413788bd046a)) (q (w 0x7f618788a704f2 0x22f41c4801b089d 0x17441ac836102a2 0x1b6c3d281f91b86) (w 0x177c2f186a50d2e 0x82408781fd0476 0x84c2cd85a50b82 0xc3c063830303e2))) (q (q (w 0x233c2ba858b00be 0x241448188fd109a 0x1bf415c80250c7a 0xb6450b82b70d3e) (w 0x229c00382c70f2e 0x102c11385ca80bf 0x943308663018f 0x17c48087190c52)) (q (w 0x229c16387970572 0x13843ba410f800e 0x3e42d28ab90b1e 0x138427d877482a3) (w 0x7f607c8497077e 0x129451683af0e85 0x163c2d481470eea 0x54432f84fd03fa)))) (q (w 0xbfc068820918ba 0x18a425a810f061e 0x24042b887190c4e 0x1d344ab879700be) (w 0x36416c82c70dfa 0x1c17982b9056e 0x240c47e88cf11fe 0x17e01288a7120a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,481935193277063238),(2,15906488491),(3,114),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,15503646784),(10,614083246332735893521032347799),(11,702591780587274262),(18,16644964442),(19,136904701501641),(20,118761685655725),(22,8486322025807343861928),(24,1288072925815160849),(27,11879637135),(28,16174932128),(29,12953460909),(30,1085494518286573775),(31,14429650968),(32,9774940824157369249809953751065190916739494461450),(33,995401631863668889),(34,1441187618846343197),(35,136903694622893),(36,6789226010846232313882),(37,14362787926),(44,41210753670511944265621118922057703441),(46,544755279439118145865691332752),(47,16106864695),(50,12766097217358364532795),(55,1026935077941551257),(56,105563585986593),(57,104584702257691367991533587),(58,35738154893344),(59,58337054090517623562469515),(61,8855464079460456964241),(62,136905372663886),(63,1040456873080914127),(64,1080990369238482977),(68,1040450825363849240),(72,255944015925097430782885836500776364438212028731244569),(75,113809252556943),(78,10200997911),(81,1080949679992610849),(82,12322934004626561294353),(83,13651626560119993008178),(84,1035933475196633138),(85,1581239),(86,1085473073849827361),(87,129757136986173),(88,8892357585203552157872),(89,35737886392352),(90,9187564034978701901902),(91,75264635318065312367788238),(92,517519691585273118271856623762),(95,1040455772025577647),(96,12953493657),(97,1080969474155085872),(98,118210386133016),(99,131957033582809),(100,702645112874147868),(101,9150449851753615007760),(105,927847086824210465),(106,927847086555775009),(107,1035933477075992609),(108,428),(109,12322906976431257542670),(110,14496825501),(112,50031738748950),(113,517964540790104090),(114,62129386946608),(115,4169428079254035374094),(116,827030392408698227366784401425),(117,83572547919905),(118,65289927079803932852248712),(122,75264524628593120563003584),(123,1117025214175772877),(130,14351864157160289263626),(131,8523359630242349793303),(136,927841588460568591),(138,100617059246215),(144,1117005966950203407),(145,50031738748942),(146,12618090910408166268998),(149,132506722099376),(150,58830449360938),(151,130304208887976),(152,105563586428961),(153,103372307846721725492936726),(154,9187564041576710930589),(158,136905372541104),(162,3408064),(164,1035891140911906854),(165,886437612163876186140134916160),(166,132506453737632),(169,132506453729440),(179,1288077326143430681),(180,7600869300870537412623),(181,66497856761722834556936331),(184,108207716328559133046915130),(185,132506453278873),(186,409863304178384925),(187,454633859402235799525011484646539853447182),(189,1745010702),(190,66801121396443998319747208),(191,103367400792108542871592982),(194,12765664862997775466522),(195,132505044091051),(197,52174531574135881825911143057186021425),(202,1044962119358202024),(203,157232310468630),(204,157232310468622),(205,157232310435854),(206,157231907782670),(218,125354862911633),(221,132504104575133),(224,125358218354833),(231,203417369329699),(233,1441187618644951072),(234,94018043199622),(235,828762946549137542),(236,8892357585753576046749),(237,14905419600110310195234),(238,2271899778879121177442568313651206),(239,95117554827398),(240,1693419987324829752),(247,74960522092585459421348001),(249,8523229028602338467990),(250,113812742430862),(251,1324087979945549830),(252,1324114368224616454),(253,1693419988130267192),(256,1116998272918437945),(258,1657386792527921232),(259,100067437764751),(260,174),(261,12765664863547799822362),(262,1035927981128999046),(266,11806461178465904492561),(269,136904500060305),(271,1612345298024603689),(272,1035891693687857202),(280,108203325485551235583762470),(281,128102769434758),(286,1819512526527094794),(288,1941675),(289,11544125578),(292,1441187618913452064),(295,1657386792259289136),(298,2147663886),(299,616566985941785177053134708909),(300,2029367048981885141006),(302,127008761110697),(303,121509458214976),(304,127558852821175),(305,199017712181283),(306,106113677058071),(307,2398328957551801188366),(308,30790016974870),(312,96768433111182),(321,48384350666807),(323,277328793864097631546246447120),(325,8892398123648451731622),(331,117659958435863),(332,8486466158589753491595),(333,968374536809668746),(334,32040223802813787805122570),(336,157240632016918),(338,8486475167988299972808),(339,413),(340,14832697372),(341,1035933475129811008),(344,72845455409661261185933454),(347,432),(351,1338782651207984607975840436797446),(352,420),(353,36574249186331140179812377),(355,416),(356,96722588789153246367678496),(360,1630361895557537869),(364,424),(366,284754017687192385712879280150),(367,96768768704551),(368,32438948806682),(369,596758433233301089616807788576),(370,136355885252788),(371,126458401448087),(375,13208765039629923311714),(376,2147696662),(378,59822521210098784730594229708680224808),(387,11812569254),(388,4243215057748501389391),(396,11806208973589042167833),(404,544997684231733304),(405,1035933472109625382),(406,517972787932479526),(407,9187559539074045223080),(409,106114214789273),(410,1558331239151779868),(411,100065759412247),(418,63779392733266),(420,132505044336782),(421,14832697402),(424,292766414593589277),(429,4464580488031405129753),(431,32989308665882),(436,409871001766641678),(437,35738154827808),(440,247606446115881701997610811420),(441,1116958682647896093),(445,43432856993809),(449,1277979),(453,14496800913),(454,32989308600346),(455,43432856961041),(456,113648177709826064551198776),(457,517946946456313882),(458,85765866651662),(459,66527433523256),(460,96723215973969593341706272),(466,869295894964731965),(467,1540348726412509251),(470,1072108970797933207916078432278),(483,50583642456090),(485,126451555524666),(486,927820692035207190),(487,5940558719003681833015),(488,517946396431958042),(489,1035927977571672118),(490,1121521666105155791),(491,83568924221463),(493,1441257444344545336),(494,145657469730896578290034604044681839067154),(497,7600923335263932358715),(498,1040450275608019079),(499,104576326629737570555781179),(502,409860005374984217),(506,11806208973589243494429),(508,16107044891),(509,96218407903247),(511,7870367244415686452791706793541649),(512,463919145969901590),(513,1020135437826175645975857856537),(515,50029926785038),(518,1292583126337929242),(519,36574249208860685067837495),(520,1117025214175510701),(522,120960776151197),(526,3948067152569081397327),(527,48384350666774),(528,63779392602162),(530,9187564034977695195214),(534,2398342472750273396758),(536,1639371844329496620),(537,1504253408134668358),(538,1932087675817869326),(540,932357836432261262),(542,13577312604387052888081),(543,995401632266322065),(544,544999332492271641),(546,864724117025456150),(547,927841588997636128),(548,36574286205931623916429337),(549,13892706443),(552,3568255355679117545971117879083974603999223814),(553,1504246261309063238),(554,1504246261309063182),(555,12322888959833724805134),(556,50032745381907),(557,1115127105272572548936901141727482351823437830),(560,1080969474155085885),(566,123314603015258981840576578),(567,1080979922871271568),(568,6641602578039987363855),(570,869290946961080462),(571,85767947034641),(572,2028436574841048498591740620718112),(575,1026937277300465809),(577,896338109278166472930401714218),(578,3547423),(581,311),(583,11437499287489785290790),(588,9150404799259365212192),(596,517973337956999210),(603,614091105974070521880817033358),(606,10469220379),(608,932357286340444298),(609,6491138615640113003696900110884896),(614,8486475169637634523336),(617,1116976274834145337),(618,864774697379110967),(625,12618036865563303231567),(626,1540279456911474710),(628,1540278906820018198),(629,8412692696942356586638),(644,116010759012502),(648,118211795427475),(652,136903627759817),(653,1026940026482163865),(661,136904701575337),(662,75264635367607107359219900),(665,1558296054712647754),(667,1558296054712582170),(668,1558295504352788506),(678,125359158263965),(679,9150512907648506642489),(680,869290946692645017),(681,927847086018789408),(682,12953428128),(685,7600743172038122463310),(697,194620672491619),(698,227),(699,111834013960417611940257874),(702,864791193677381665),(703,75264118800224598531629260),(710,58337312412494697623429178),(726,2454431560583041301546289728946210),(731,13282196226605859799080),(733,1085494519091929264),(738,1540297598853333017),(739,9187514494833112236232),(740,9150634525730845032608),(742,1117020816129196200),(750,869290946961055897),(754,8412526041763293757582),(757,9187564032779745624237),(762,702645108444758044),(764,13825064987),(765,12765628834200420999227),(776,1288077325875019802),(786,1116942189436788761),(791,157240632016910),(792,105562780680225),(793,1675405039931916340),(801,1020120928945452853645913292880),(802,104878779481598909382877239),(803,13959930009),(809,1558295504352788539),(826,1288077326546059289),(827,16712081601),(833,113259563843727),(835,819740900195745819),(836,14351864145614343323654),(837,8486466158039661658246),(838,14499438098204019736582),(839,98967590600762),(841,14942159955973048975366),(842,15089733908562725388294),(843,15089887040847405711394),(844,3449143),(846,3514655),(847,3547451),(850,14315123789751604543522),(853,30225912763214154443350056),(854,14499591230488700059682),(856,14794739135668052885538),(858,24832032869),(859,113811735830663),(861,13893034119),(862,1932092624492707862),(863,1026941675212644505),(864,13651626560120932646962),(865,1121528813669023904),(866,100617059221639),(867,3383583),(871,1121530462063755417),(873,1121521664963879057),(874,136904500175008),(876,113812339654689),(878,9150666030035837517881),(879,30225285546889652440727562),(882,132506722214096),(884,9187559539077065351375),(886,11437526296992653131814),(888,1932092074401251350),(890,3383607),(891,3416379),(893,13892722831),(894,3547447),(896,3383611),(899,120960708771993),(900,12886179873),(902,1035926881885814886),(907,3547457),(908,13651113095330674720818),(909,2028448957264014187361744988487686),(911,14942313105852063088706),(912,127008761233591),(913,1080969475833340048),(914,15052993570294320398402),(915,702641815480746012),(918,1116991675178483832),(924,3514703),(930,8892375604000712237256),(932,3449175),(934,3514711),(936,8855473096552094556231),(937,86445317365402086047965238),(938,264946674421302465400360058897),(939,3514715),(940,995409880751382726),(942,11409670183),(943,12766074746088867758106),(944,64685206127272410331078795),(947,8892366596801189044431),(948,132506520658095),(950,9150548945243297022104),(951,1121515068699443345),(952,864750508660351040),(953,12322933991431280402446),(954,1753174),(956,16175112400),(957,3416427),(958,1116998272919207993),(959,3481963),(961,1121521665433641105),(962,13318999609771288756258),(964,122408203798455938494070850),(966,101167352111273),(967,136355885293748),(969,1414163272303001629),(970,16616688715104353277841031299877453839),(971,3416435),(972,3449203),(973,13651671604913836523570),(977,1026941675212374169),(981,864770300876505137),(983,8486475169637500330190),(985,75264524642111064458494120),(987,125359090770065),(989,1040456872678228169),(994,136904768413849),(996,1288059731944095769),(1000,132505983885488),(1001,1121521662279524497),(1006,14362001441),(1024,132506453254297),(1035,963152109616575732607795412998),(1039,10551947470167238508569),(1053,819754099772031030),(1057,864771402066083904),(1059,927840490828922958),(1060,125358755258513),(1061,963869287847886934),(1063,80273610948698),(1065,7822338331537795268742),(1067,1288079524898250777),(1069,9039931528993645502609),(1071,963203791195364248659031146513),(1077,100616455241874),(1079,75264524664624667032158396),(1080,75264192533143952200892568),(1081,106115221545105),(1084,116009685147786),(1086,972895730905047175),(1089,118210788794518),(1094,891425031574052344718489354278),(1106,8486470661086043586694),(1129,132504641609881),(1130,1121523865866567864),(1143,4464359791306953932825),(1146,114363102224523),(1158,111829881547431942942285874),(1177,13490135185),(1178,136905573720217),(1179,15302074513),(1180,125359158403281),(1183,72542264494361293573709878),(1184,2629919),(1185,1035913683047817277),(1186,1288079525166710806),(1189,15435874331),(1190,3088695),(1193,1558296054712647739),(1194,9150670554527931424966),(1195,3481959),(1198,544999334170386520),(1200,1121528264047395029),(1201,8523422700980246069390),(1202,8412692695292820635790),(1203,106113609998393),(1204,1116992773347090489),(1208,8855301932278463569979),(1209,113813212414094),(1211,1288079525166710798),(1213,113812742217870),(1216,2629947),(1217,1121528814205984944),(1218,132505111232672),(1219,1044962122311065775),(1222,132505648357536),(1223,3481935),(1224,125907034644600),(1227,125358822776992),(1228,1040449725382910154),(1229,125358218412185),(1230,136905572950073),(1231,15302631624),(1232,8412710707492306550926),(1233,87971198615630),(1234,125358554357967),(1235,104579684274942151886290970),(1236,11843327642267988451354),(1239,1292580927314640918),(1241,96768767647759),(1242,2547999),(1246,116010826260627),(1247,869290946961080477),(1248,106114617548960),(1251,136905372786893),(1252,819743103379947574),(1253,824241204979908742),(1254,14315123807345938333762),(1256,3383631),(1257,132506453778641),(1258,3416411),(1260,136905372663992),(1270,132504104575136),(1274,810742502202146832),(1275,8412539555311223431340),(1276,1040432130981970062),(1281,13208413754460270542886),(1282,972895731307700371),(1286,1035913683047768091),(1287,8486466157489234174016),(1289,16711983288),(1291,3481969),(1292,105563586494497),(1294,113812742193290),(1295,6494024117452704669832),(1296,85772108046369),(1305,96218408665226),(1306,1116998270905163831),(1309,11585073225236054728730),(1312,132505916866767),(1317,1121528812863414441),(1318,8486470663288824971398),(1320,3449191),(1323,1026942225639629000),(1327,125358889951436),(1329,136904500256972),(1335,136903694680169),(1336,9187577558973267247304),(1338,132505044336838),(1342,132506453704913),(1343,14497194144),(1344,16174686353),(1347,109412029908202684592807978),(1350,14564319433),(1351,1288077324331466777),(1352,114363102494918),(1353,120960037953681),(1357,2028466290842674116885172300431366),(1358,136903627784342),(1361,1396163716999208998),(1363,869298094524833945),(1365,125358889861273),(1369,8892375597952793968813),(1370,1288061931168702486),(1371,85772108693537),(1373,118760746262673),(1374,1121523315976626377),(1382,1085494518957400233),(1383,1121521665501044893),(1384,125358218682521),(1390,856757874586225719177231654945),(1393,968389382498762887),(1396,14351864159359312551942),(1397,10469466139),(1398,8486475169637500305608),(1400,927847086018904097),(1401,75264635363109006095343816),(1402,136903963369680),(1403,132505916383377),(1407,13208413754460270772294),(1413,1121530463808970968),(1416,1044962122311327951),(1417,1558296054712582203),(1420,14942272563556993163270),(1421,1396163716999209010),(1425,13758603409),(1426,1040450275608510671),(1429,544971292731113504),(1430,1288072926284955665),(1441,1026939476256555165),(1446,8486479672687237652682),(1454,8486466158589753524424),(1455,1085494518957547718),(1457,1121521666105114777),(1458,132506990485703),(1466,136904768413877),(1468,132506990485680),(1472,8412584596254762442891),(1474,118207567044679),(1475,1630361895557636173),(1476,127008761258150),(1478,1085492869287542944),(1482,1085492869287567520),(1484,14430118089),(1485,127008090284233),(1486,1666466566462398514),(1492,136903627743435),(1493,1085463728873414798),(1496,1085463729074946190),(1497,123616834470152191827386402),(1498,13208413748962376736809),(1499,1288077325875019790),(1501,932356186829086859),(1506,10551947485560669921312),(1507,113812742193227),(1508,1026942225236975816),(1512,1288061932712206361),(1514,1121523315305160857),(1515,12618090910408166268950),(1516,9150670557827942441133),(1518,27808651550416138681237526),(1519,8486322025257252274310),(1522,136904500183200),(1524,896312544523829383),(1525,96768768704678),(1528,120960171901073),(1531,106115020071065),(1533,8597218666330316988586),(1537,96218677100583),(1539,576949579437753854169768378502),(1543,1040432681274695830),(1544,788210208669253766),(1546,125359158403287),(1547,1040455773166624934),(1549,111829918476942290041921591),(1552,11437499272096421175334),(1556,1121528813870399654),(1557,8412710711890353062045),(1560,16711983319),(1563,1035947225669755014),(1567,1540279456911474743),(1568,113260167282715),(1569,131951865233435),(1570,19949416044135956002979846),(1577,96768768434215),(1578,864790096045736000),(1580,8523413693231168536710),(1583,1117025214175502509),(1584,833262149740863630),(1590,923341288442667156),(1594,435806883542358030672054009992),(1595,6715263390865646919705),(1597,127008962691278),(1600,1040455770549117063),(1601,127558852468911),(1602,1098999267975372960),(1603,125358554357905),(1605,1288072928499548177),(1608,13577348635934797389872),(1611,1085492869287575764),(1616,12765628834750780792858),(1620,131957033476281),(1623,113813010899089),(1625,1099008064873668765),(1627,83572548124705),(1628,9150404799260976144438),(1629,79170139275279),(1634,1080981022584717456),(1636,8597218685024632193230),(1639,101167352152230),(1647,11409866894),(1649,8486321995566612815926),(1650,8412706208841018761376),(1651,1026938926500774048),(1656,9187505490932324892829),(1657,13208386729564038815782),(1662,130303940485286),(1664,1121521665500774557),(1671,1040456873080971421),(1672,614091105974070521880817033383),(1674,69521130766659259036942470),(1675,1035945575932330155),(1677,4219253764885110406635521900691482),(1681,936862535235526801),(1682,1765440743427858438),(1683,828762948898177171),(1686,8412584591307564245134),(1688,3288653839),(1689,13355924648408021327914),(1692,7600851288121161212048),(1693,1085481871218172070),(1701,74962256293718160435437736),(1702,1026919682631073959),(1708,103367622207080622914215958),(1709,136903225057464),(1710,247604330274300416515931127814),(1712,968375087236817043),(1716,11437499272096421175318),(1717,103371643597287042329468950),(1724,75264524642109965081100456),(1726,792729753228730503),(1728,69519950035413761051132071),(1729,1504246261309030414),(1730,117657945194519),(1731,117659959230487),(1732,1288115261442097174),(1735,1035911484024561697),(1736,869298093920878737),(1738,1288061930967343126),(1740,1324114368224616471),(1743,7342512083313423121744144143638577),(1745,932341891634380939),(1746,8523413693231168536719),(1750,132506990280849),(1752,118761148645521),(1753,13872496542763753201720),(1754,1026939473034977425),(1758,1558304301049856011),(1761,112443752355270242096021554),(1762,120960172171409),(1771,3209985700644520198170),(1774,1026941675816779983),(1776,123324084731801904668377138),(1778,10884029392041627942946),(1781,14462706763836066160646),(1782,9150404794861318774800),(1789,1121528813870317752),(1791,16174686381),(1794,269901153960467280018316476444),(1795,864770297587572761),(1796,13208332681419566997542),(1801,1080962878159519856),(1806,1026919682966642856),(1813,132504104665261),(1814,98967590600794),(1816,16643981339),(1817,136903694672053),(1821,9150666051479267893455),(1822,1288072926284922897),(1824,127005875323022),(1825,1040450275608486038),(1827,69823878775441777262977166),(1832,65289853522526062416937096),(1834,1121515066753458342),(1840,100949475365900790123339790),(1843,1288061931168702478),(1846,100617193644201),(1847,117657945956491),(1850,16175112399),(1852,9187564033879257505968),(1856,15503646887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2386822 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74c18c8bb31bc1 0x20943e987de81a3 0x43e0cf81af0366 0xc3c19d880301a2) (w 0x23fc38c86290cc2 0x18f445388fd109a 0x1c2b880ab117a 0x23fc08740d19206)) (q (w 0x1d2087c803117a 0xb643bf81d31b3e 0x2ac3e2810e828f 0x1dd424d871e82a3) (w 0x76c46a85150856 0x8243c68e2d048a 0x19943308629068a 0xad40a88147061e))) (q (q (w 0x16ac2d48b7501a2 0x213446788ff0b4a 0x22f4012890511fa 0x15c402f888f0156) (w 0x1e5c153870f1206 0x3464538007058e 0x35720a3c1e5065d 0x91418c81d30422)) (q (w 0xcec7168803021e 0x51c667830f0672 0x33cc2c781f10046 0xb64387895701a2) (w 0x1c2c582a70ae2 0x229c48188fd109a 0x223c05588bd004a 0x32cc41240d180be)))) (q (q (q (w 0x9e41b3820919fa 0x196445380b300ea 0xcec0878b890b36 0x97401283311c5a) (w 0x223c05588bd061e 0x344480857500be 0x240402f888f1d02 0x3a04447410f81a2)) (q (w 0x546068890100be 0x13f4277841f0ee9 0x333c1df80f91caa 0x43c0a885a30616) (w 0x17c44780d11202 0x19ea02fc575004a 0x1d3406c40d19272 0x168c1df8125021f))) (q (q (w 0x1dd400384fd0aea 0xf2c1a2415180be 0xae41e941b3893e 0x6cc66783450442) (w 0x1c24f86290c6e 0x6cc06386608367 0x31e3ba805f02a2 0x54624f8c3f1109)) (q (w 0x127c06c874d187d 0x6ce3ba84fd000e 0x36f45c384bf0e35 0xf141a282bd12a6) (w 0x20e444a83d3121a 0xb043cc8757112e 0x49401082d90efe 0x1d340a8849f09ca))))) (q (q (q (q (w 0xe9c0d9800701b2 0x13f402f80d90e9a 0x1dd416087990d6a 0x6ce080880882a3) (w 0x15c418480911015 0xabc31381d10366 0x127c27280f9061a 0xabc3cd80a7000e)) (q (w 0x544055833b061a 0x1c5c1d384e501f2 0xadc34e874d0f32 0x127c27e80d90582) (w 0x166c187805f0eea 0x1c2ba80c71952 0x221c15c80a88123 0x24628a8090818f))) (q (q (w 0x6720a8c2b904d1 0x56c07141b3811e 0x7fe4498c1483fb 0x6bc3ea8a93110d) (w 0x1df403a81ad835a 0x14542a38517007e 0x221440c8367070a 0x89c4498a5e844f)) (q (w 0x20640ff81ac844f 0x145c01f889314be 0x190c02c8ce2835b 0x2694445889700be) (w 0x2e342b4889908d6 0x2274286851309fa 0x2a4c3ea8515054e 0x221c4498a5f03fe)))) (q (q (q (w 0x8d40964059844e 0x104c5ef889707a6 0x258c4b9846507c2 0x399c07c808310d2) (w 0x158c3a9888b1b2a 0x36434e81ad00b2 0x224c52f8517007e 0x89c44388851032)) (q (w 0x371463b87f680b3 0x1c941e0888b1392 0x61415e80570d2a 0x14f40b7835f06ba) (w 0x7f40ad853b0a7e 0x222441c8891110a 0xadc34f80d90eae 0x1f520b7c19f0096))) (q (q (w 0x6c43fb81ad926e 0x224c0b78887035e 0x61402b881682df 0x56c0ba83ff06be) (w 0x1d5c153870f06ce 0x22743ea888501b2 0x20e44488529126e 0x840b788931112)) (q (w 0x3643a6812517ae 0x164447804b09fa 0x1d345eb8d871032 0x223c02584fd01b2) (w 0x2b444d3405780b2 0x221c442815b1b0e 0x1d343ab8bd700ae 0x13f4449888f01b2)))))) (q (q (q (q (q (w 0x15e02c804b1032 0x4441ea843908c5 0x107c12a83bf0106 0x224c3698a6309fa) (w 0x145402580570a4a 0x1b4c6c387d5034e 0x15c44985150a4a 0x2f5c44740598fee)) (q (w 0x12c6c380d90e9a 0xbbc44c416f89fa 0x1d9c233889507a6 0x20c0888e4708f6) (w 0x2214160812314a2 0x21243ea81a7111e 0x22740b78a5f0a1a 0x15c44987f700b2))) (q (q (w 0x1ce406d888e80b3 0x272444b811108d6 0x24dc3d1864701b2 0x224c2a580590372) (w 0x43c5eb405780ae 0x43e0d0881880b3 0x6b20b7c7f70a96 0x5be0b788930346)) (q (w 0x5be0b7854b1031 0x1fda0bac893126d 0xe82087c175021e 0x2c8c1be885b190a) (w 0x1fdc08781a9110e 0x5bc0cf889302ea 0x2aac0a18c6c821f 0xdf43fb8567073e)))) (q (q (q (w 0x67c449857d034e 0x50e08787d502de 0x1f540a181a31031 0x2514442410f821e) (w 0x36d20a1c10f0202 0x15c003416f837a 0x5be449816f02eb 0x36434e81430fed)) (q (w 0x10520a1c88f0096 0x339a0d6c1bf19ca 0x6b42a685490902 0x15c52041ad837e) (w 0xa142a58899000e 0x43c153870f0732 0x6b4443816f0faa 0x361a0a1c8930286))) (q (q (w 0x159a0d7c0f91c86 0x29bc12741b19856 0x1264059878b061e 0x11ac14281fd854e) (w 0x15943ea88870372 0x152c1c584150ace 0x7fe02b810f1132 0x360c1e18a9b111d)) (q (w 0x3f407d873908aa 0x444258825501b2 0x290464b846b1116 0x20e4448854b0aca) (w 0x1fdc0b7810f1126 0x159423580e8844f 0x15c0dc8226845b 0x159a113c1ff112a))))) (q (q (q (q (w 0x224c0ff822703b2 0x343c11641d980ae 0x1f5471e88011b0e 0x15c087889302de) (w 0x1ce434e888b03b2 0xb4c15f41ff81b2 0x1d942b986210c4e 0x58c01085311632)) (q (w 0x48c06d8455019a 0x44471e8b2d0ee6 0x43c44488390faa 0x36439c869d1116) (w 0x1f5423982c10f32 0x7fc44c816f1116 0x860ec858b111e 0x6e4142810f03f9))) (q (q (w 0x15c20a8567110e 0x226424487d508d6 0x84240854d090e 0x9c0a140cd9126) (w 0x224c2b58b430372 0x8406681d900ae 0x2b3c1ea81b08043 0x8444d40cd837e)) (q (w 0x50e6c3838e81b7 0x8220b7c1b90e0d 0xdcc41941d998be 0x7ac0a641fd9196) (w 0x1b9433d41ff833e 0x32cc1c0840b080a 0x89e0f4878f0bd2 0x151c1de840b0dc9)))) (q (q (q (w 0x8b60f589390996 0x96c30b85a5072d 0x89c0fe822d0cf6 0x7a40ff84fd0f1e) (w 0x7f60cf89ed0bd2 0x28d20ffc2a90cf5 0x67c0f589ed02e6 0x7ac0b941fd83fa)) (q (w 0x1b0c4e98be482e7 0x7f60f581fd033e 0x18d453e886f192d 0x17a40f5854b0cf6) (w 0x37fc559422d8702 0x17a433d86350cae 0x96e5cc84cc8477 0x22bc453841d1159))) (q (q (w 0x96c02582210572 0x886235844d05e6 0x78c4c1828d1af1 0x89e116822684b7) (w 0x153215fcb6516bd 0x17a42ba82bf03d6 0xb4e07c80e0857f 0x228c171846b0001)) (q (w 0xb4c44f8201115e 0x9a216acb2505e6 0x22f4171c2b9062e 0x13d407c82d5114e) (w 0xbbe40087f885ab 0x112417782b90841 0x19ec31481eb093e 0xbbe2f48381057e))))))) (q (q (q (q (q (q (w 0x20043ef814311b9 0x1364177838b1482 0x89c0fe81eb05e6 0xefc16a4143857e) (w 0xbcc0a1804b09e6 0x18a411381bb03fa 0x8b40f482e5098e 0x17a41c082bf0cf6)) (q (w 0x6ee16984f48287 0x306c3ce84851789 0x242445a81bb0096 0x18a417284c70286) (w 0x7a417982bf0cf6 0x8b41c085e903fa 0x1c11681d9044e 0x27b40f78e2a8287))) (q (q (w 0x78c0f482f30cee 0x76672884f48377 0x7620f7c151000d 0x228a0ecc3e50466) (w 0x22bc45387d70eaa 0x76407c801703de 0x185c01e846b14fa 0xa46d684110c32)) (q (w 0x7f42f481eb0a2e 0xbcc0f4834d0286 0x2a8a00bc1bb03c6 0x121c62c81f10916) (w 0x1864179804b0aea 0x17a41468bd91902 0x5e10480170aea 0x7be575810d05e1)))) (q (q (q (w 0x77c07c8c5304b1 0x153c28881d90116 0x185c640803d14fa 0xa410484110c32) (w 0x2bac0f7804b0a2e 0x17a40f581c30196 0xd342ba814303fa 0x80415c81e303d2)) (q (w 0x1c17981bb002e 0x34c424c88bc802f 0x168c1df8d830002 0xa616c898f03e2) (w 0x17a46ff8dad0391 0x5e0dd80170286 0x56c1fa83671351 0x240c41688c5115e))) (q (q (w 0x32e5758a3a807b 0x50c06583670be9 0x17d2065c00703fa 0x32c380870f07ea) (w 0x50c0dd82f30efa 0x56c47740cb83fa 0x22f4465881d0ff6 0x6ec00382b90196)) (q (w 0x54c02540cb8286 0x11ac2d2802906b6 0x37fc20886190c2e 0x15d42f481eb1146) (w 0xbcc3be803d002e 0x7f40a181bb000e 0xe406587f9116a 0x5c0b94029802e))))) (q (q (q (q (w 0x8fc6d140178052 0x56c1b383928053 0x240c41688c5115e 0xf600381bb0286) (w 0x19ec03e86290441 0x96c1db87d10476 0xbcc0038575002e 0x2092065c5e90c32)) (q (w 0x120c2b883671a66 0x1a7c3bf8a0d06b2 0x113415b82d907a2 0x195c06841538572) (w 0x95c11a815300fa 0x50c0f581e3005a 0x15d400b825b0376 0x186401e82f3000e))) (q (q (w 0x37fc10485e90c2e 0x1ddc17a8dc2805b 0xc4c35886970f42 0x298c296403d8622) (w 0x32c1de86350a86 0x1d45bc861906c2 0x29443cc803d1bfe 0x20f445683cb0582)) (q (w 0x96c016889f1152 0x1c2ba80170c7a 0x9140f582f30be2 0x5e0dd81fd0bd2) (w 0xb617f8d9905f9 0x32e4428123111d 0x34619e83430015 0x209440d840f1065)))) (q (q (q (w 0x1fe416e88028287 0x2f9427e81430342 0x2adc0cf84911576 0x1f74055810f013a) (w 0x50e29d899f1432 0x54e40381a11051 0x54c0a18c8719cd 0x67c55b85430a8e)) (q (w 0xae445341438a96 0x15520a9c26900b2 0x1a3a0adc131033e 0xcf43968e2d081e) (w 0x1eec3ee817d068e 0xed446984090102 0x67c02185470a76 0x4c4055810f0286))) (q (q (w 0x1f8a040c55d02b6 0x56e154899f0346 0x56c1da808100dd 0x1be0a185470262) (w 0x125c6c8819515d9 0x36c41c983c706c2 0x103c0ac87dd0a2e 0x16144c888ff0d1e)) (q (w 0x10c49b81ed03d6 0x2ac087819f0a76 0x24cc15481a504be 0xd12021c06f0286) (w 0x1eca037c49b097e 0xa346fd8b0b05da 0x14ac43840818522 0x56618b82488287)))))) (q (q (q (q (q (w 0x190a0adc6f101b1 0xd9c0ff4173854e 0x161c2c483b506c2 0x1b1c4a288aa832b) (w 0x9240ca88aa8377 0x6a408081bb0e1e 0x30c4403830f1096 0x31542c489351426)) (q (w 0x7b40f581e711fe 0x76623582048377 0x16b453a8b5d122a 0x8dc2e9806f11c2) (w 0xfac48885710bf6 0x104c2178209022a 0xad42e28185100e 0x38c3a489d5142e))) (q (q (w 0xb1c16c835f071a 0x21441dc83b50582 0x31540ca870d11a2 0x212c24f88ab02ca) (w 0x24640f381ed03d6 0x4560dd891d11fe 0x322c4fa84930ef1 0x79c62a8e7511c2)) (q (w 0xc320efc1eb03da 0x8c40f88ccf002a 0x29440ef89151222 0xabc06c869d0582) (w 0x1c3448e800706be 0x7b40f38c55032a 0x23fc455816503d6 0x160c13081150376)))) (q (q (q (w 0x5941c940158b0a 0x315444988ab032a 0x540f581ed03ce 0x333a00ac00711fe) (w 0x4743624115861e 0x6563b48014823b 0x20c5888ae317bd 0x101c209849711e2)) (q (w 0x2c4c4a980e30086 0x19ec29d854b0552 0xf441048361046a 0xb1c4ea80070726) (w 0x160c45588ff02ca 0x161c2c28589076a 0x6ee00a80ab1126 0x15ac4398517069d))) (q (q (w 0x360c3b9846b13ea 0xb6448a83bf131e 0x160c0f681950b32 0x2ac2c281eb03ce) (w 0x8240dd88e1002a 0x90c13641df9862 0x5410481eb0526 0x274427e864283c7)) (q (w 0x125423987730ad6 0xd401781e30fc6 0xed41df83e90006 0x169c2f880150772) (w 0x77c3868c31123a 0x79c0f581bb11c2 0x13f40b9402f83da 0x1f8c24a84730ad6))))) (q (q (q (q (w 0x247400a83b9076a 0x17c40dd88e11862 0x24c50f8272806b 0x44c08b813f10a6) (w 0x21cc149834f1106 0xed42d3802f006a 0x82405583bb0772 0x1c34618891d002a)) (q (w 0x7b40f381eb03be 0xd60ca8208805f 0x67c0e2809d04a9 0x540558893005e) (w 0x159a017c035122a 0x7b428b8471087e 0x238400a81eb03ce 0x44e01782090376))) (q (q (w 0x44c1a7887308e1 0x2ac0f581e703da 0x238461880150412 0x11c2089c02f0376) (w 0x7b40178113038e 0x238400a81eb03ce 0x6ec63d402f8376 0x13f41414113805e)) (q (w 0x39844fa81c70ad6 0xf244498035122a 0x44c386845708d6 0x79c0f681eb1096) (w 0x2ac16c898f11c2 0xbe0dd802f002a 0x2ac1498d8104e9 0x79c0f580150412)))) (q (q (q (w 0x11c401780830226 0x23840f581e703da 0x24dc00ac02f0376 0xd65dd8208805f) (w 0x44e06f809708d1 0x5ce0cf81830261 0x9bc187827904cd 0x27c075819583ae)) (q (w 0xd443c81d51086 0x2ac06f80f90106 0x44c08c84ed10fa 0x594206403588d2) (w 0x3ac703803e8227 0x44e08989448377 0x5120efc7df0fae 0x26920f1c0ab13aa))) (q (q (w 0xe0c29d81890992 0x5424b85390a66 0x21c228418983c6 0x74c0cd81970646) (w 0xd9415b8717090a 0x23f440188bd114e 0xd840c488cf109a 0x1112043c0ab0376)) (q (w 0x18404380ab0376 0x9cc13c81df08ce 0x21f4608806d00d6 0x6ec10480df09da) (w 0xd420980ab0232 0x27a043c0f9092e 0x21e40ea8843032a 0x6ec043808300ce)))))))) (q (q (q (q (q (q (q (w 0x21f405580df01f2 0x19e01a811909da 0x13b443e8c110411 0x19c06f809701be) (w 0x2541828cde810f 0x21c036808700ce 0x2544bd4035806a 0x21f401a81d700ce)) (q (w 0x5ca01ac0df09da 0x60a02dc06300b6 0x12ba030c06100d6 0x18201ac0df006a) (w 0x9746a540618372 0x3e40ad877480cf 0xd427883bf092e 0xcc00184c0806b))) (q (q (w 0xedc01a81270056 0x9da019c0df0956 0x44c442406b83ea 0xc5c2164087911e) (w 0x2560898909117a 0x80444f83ad056d 0x1c9a043c087012a 0x6ac0d18843035a)) (q (w 0xac04c800f04aa 0xcc06f80f90106 0xcc2788a1d002a 0x184234400f8412) (w 0x21a015c05b0262 0xac2b3813b0d9e 0x2f2426484c70d7e 0x1b42408489134a)))) (q (q (q (w 0x26c5dd84670826 0x3c001811f0412 0xd401984ed09e2 0x5406f849701f2) (w 0x2fdc6968208801f 0x540db80630746 0xde4199800a8057 0x1e40db818106ea)) (q (w 0x50401580150a36 0xc08f81270272 0x8ac1d1402b8156 0xc08f813f036e) (w 0x545c040338156 0x4fc0198aa7006b 0xce0558003023e 0xcc0a7807701a1))) (q (q (w 0x2ac001811f036e 0xe6a019c0150056 0x82201dc1b70076 0xe6c01d800b051e) (w 0xcc0778137036e 0x540558003023e 0x47c0db83328017 0x2c01a80ab0006)) (q (w 0x89411582708017 0xd40bc80d1029e 0x1a403181b706f2 0x3445534033802a) (w 0x82400a82730512 0x2c03180690066 0x2ac001811f0056 0xae00a88488017))))) (q (q (q (q (w 0x266a019c0150779 0x544cb403b802a 0x18600a899e80b7 0x29f2031c01514bd) (w 0x544b24069802a 0x1e600a8af280ef 0x2aaa043c01514c5 0x540064095802a)) (q (w 0x25e00a8b94801b 0x2d0a04fc01516c5 0x542a640d1802a 0x3be00a896281bf) (w 0x13aa089c01515a1 0x5452b4119802a 0x49e00a8d10823f 0x1eda09bc01519e1))) (q (q (w 0x546804139802a 0x4fe00a81b48277 0x15fa0a0c0150bc9 0x540a64173802a) (w 0x5e600a8800829b 0x7020c0c01519cd 0x542dd4183802a 0x65600a8e1c8313)) (q (w 0x1e0a0dac01508fd 0x544fb41bb802a 0x77e00a8d4c8383 0x1b520f1c0150dd1) (w 0x5407a41e7802a 0x7a600a874481eb 0x26820f5c0150fa5 0x543d941ed802a)))) (q (q (q (w 0x7f600a8ddc83df 0x1e8a0ffc015096d 0x5435f4221802a 0x1ee00a807a844b) (w 0x86a113c0150d85 0x54058421b802a 0x8ae00a8d0e8163 0x1fa09ac0150269)) (q (w 0x540d6407f802a 0x6c600a81b0835b 0x202066c0150199 0x250455a4015802a) (w 0x2060d2810d008a 0x390a0bbc1771b05 0x194a007cb25001e 0x3a116c3ab0752))) (q (q (w 0x1d5c11642338a2a 0x1fc2b2422d81b2 0x233c11688a080ff 0x8ee1b38792845b) (w 0x12140e983fb0335 0x20c13342438e2e 0x3c2868076848b 0x85c0fb407787be)) (q (w 0x2340b18198842f 0x164314899c82c7 0x4b212bc42104d2 0x19d446d42598556) (w 0x322c3f2425b8ffe 0x6ac059425d91c6 0x381c3fd425f850a 0xa0c02540eb81d6)))))) (q (q (q (q (q (w 0x18a137c3bf07be 0x169c0f042719526 0x134219871a8513 0x2a6c1b485330a72) (w 0x8b424f850309fe 0x74470488548523 0x349c66742a98396 0xbfc4da8196855f)) (q (w 0x3c28e8e3a857f 0x231c230807485a7 0x8643ca8e6685ab 0x30c34e82b5048e) (w 0xbc41af838d05aa 0x22c4489885d01b2 0x231c0518461105e 0x249a051cc43045a))) (q (q (w 0x149c06f40c38ae2 0x114c29784e285ab 0x1d4406c87390e9a 0x5da16ec8e71242) (w 0x5de23580d90e72 0x6e40d882d50441 0xfe415c82be85ab 0x151c2b442e59162)) (q (w 0x8b43c442ed8302 0xbd6116869285df 0x1c9217cc22d1399 0x8b434442ff845a) (w 0xc2e116868c860b 0x412186c22d1889 0x8b45744105845a 0x77611681dc8633)))) (q (q (q (w 0x116a191c22d07b9 0x8b423c432f845a 0xcf6116846c8667 0x217a1a1c22d08a1) (w 0x8b40204345845a 0x8b60b684bc8083 0x1092005c0090015 0x2ac3a943478156)) (q (w 0x3d633b80f4869b 0x2faa09ac135044d 0x121c0f142279afa 0x26004816a83c7) (w 0xab2056c0ad0261 0xe320b5c0ab1cda 0xe4c44342ad82ae 0x37b21adc36b113e))) (q (q (w 0x1c5c1b58249050a 0x26bc3084373856e 0x2e145014377821a 0x92c186437d8652) (w 0x92e20c8d330bae 0xb62186ca330411 0x1af21c0ccf312ae 0x110413480d90c3e)) (q (w 0x2422081c31d0206 0x8d466f438581c2 0xe6608087ca872f 0x228c4568d8502fd) (w 0xbdc178439b914e 0x1e6401e42f786be 0x2cc2b8836512ae 0x2cac1b582d90582))))) (q (q (q (q (w 0xe7642e8913124e 0xe9e18a80ff05c9 0x375c07c80ef0ee9 0xfe445882b905ca) (w 0xa76027829c8753 0x1bf411c84c3065d 0xadc1e881230e1e 0x24841ce83ab854e)) (q (w 0xebe493885d1226 0xb4c47383ab0665 0x249c42e8913075e 0xd9403a42d38aea) (w 0xe9c406890505a6 0x375c3ba82e50212 0xb4e45882b907f2 0xb96475831d0ffd))) (q (q (w 0x27d21d3c3050d49 0xeae5fb89bf0aa2 0xdd61bc837513e9 0x3621bcc53b01c5) (w 0xafa1d7c3c9086a 0x303a15fc31d01fe 0xae415f41f383e6 0x28ec4c08158857f)) (q (w 0xc7c16d8248876b 0x59444f42498c66 0x84414342db917a 0x2cac376836306ca) (w 0x22c091431f82b2 0xe4c4b38268876f 0x26642e443b98572 0x14540f4811f053e)))) (q (q (q (w 0x263404b89850a26 0xc741944097890e 0x18c0308566823f 0x67c176848d0922) (w 0x88c4df8bea80c7 0x7a61ba828f0746 0x8ac3f285a701c9 0x31b40c0805d08d6)) (q (w 0x1fa419f82eb0fda 0x9e4147829513ea 0x69c0f483a1073e 0x2adc01f819f137e) (w 0x9c42b3403f80c6 0xfe01f820880bb 0xc0405081d50eb9 0x13dc07c81170016))) (q (q (w 0xadc237830f0dfa 0xff420480ed02fa 0x15ac0d6817901be 0x159a005c5170ace) (w 0x2c28b80438086 0x67c055810f007e 0x10c00340e5800e 0x67c01f85170087)) (q (w 0xfe01f80e5027e 0x9d413b82290329 0x3b6575839281cb 0x45e1c9838902a1) (w 0x4c428b819f01b9 0xfe01f806301d6 0x18e07582d50261 0x13ea0a8c69705fd))))))) (q (q (q (q (q (q (w 0x8f208cc4f90232 0x57c178417d85ea 0x6c00e832c82bf 0x14c02a812c8303) (w 0x1566ff85ea80a7 0x75628381010709 0x7a616d80e31179 0xbc2111c27917d5)) (q (w 0x8a606d888f0d0e 0x1b8a115cbb10411 0x62a11ec1f905ea 0x9c66b4818b870e) (w 0xc2c046816102f5 0xc0c18d81f90dc2 0xadc37e82b91ad2 0xa7e71e87d683f3))) (q (q (w 0x16940f0894d1841 0x22c41db87e883c3 0xc2c6f542eb920a 0x1640ad801d07e2) (w 0x6341bc856c85db 0x67c092815b09fa 0xbfe24f80d90e9a 0x269a185c4fd00b1)) (q (w 0xc5c040431b8c22 0x20644788251212 0xb218ec0e5181d 0x7cc18e402d9bca) (w 0x3e404181f38406 0x36434e82f10332 0x225c03284f4863b 0x1164182406580ae)))) (q (q (q (w 0x224444b82f90832 0xbe606c869d02c6 0xda426981930485 0x2fc1c183bf02f2) (w 0x64e15b8203063a 0x1f5c121c02b0ee9 0x2743fc838f1ab2 0x4e43eb433f82f2)) (q (w 0xe0c6c48b2d013a 0x2cac13c8189067e 0x22bc20c8193110a 0x3643a6869d0aea) (w 0x62644f8209116a 0x4840c9c02f0139 0x5e44134121913a 0xae404e823b063e))) (q (q (w 0x98c18d877500ca 0x22c0b2844d0be2 0x82407c808303e6 0x221c0c9855280cb) (w 0x8240f9812100ca 0x27543bd869d0dfa 0x1c3c07c80830dee 0x48c0a280d9056e)) (q (w 0x62422682a701c2 0x14ec27e8adc80cb 0x15a42b589d50e9a 0x2b4249814501b2) (w 0x1940cf803f0fba 0x25a40224065800e 0x4860888819005e 0xc9c03a80af03f5))))) (q (q (q (q (w 0x261c14588030b4a 0xe0c2ba81790a96 0xa9c3d4831d0406 0xf6c0bc8336815f) (w 0x223c15c831704d2 0xadc38b88bd114e 0x2be05782088313 0x1c40d481791005)) (q (w 0x2bc0c441fb917a 0x242400381fb117a 0x1a0c435406580ca 0xc7410440af83e6) (w 0x7ee03285f90313 0x49406f84fd1481 0x36418e874d0706 0x2e2460b83bf0eea))) (q (q (w 0x1f5a06fc203017e 0x37c1044125805e 0xcba06fc57503f6 0x4241b282110472) (w 0xed459583d11842 0x222c2a780e10246 0x228c2fc88eb11ca 0x1bf445c88df108a)) (q (w 0x81c2d141fb856e 0x2a4423385e70c32 0x1fc27e805704de 0x37c2ba81fb090e) (w 0x184c47a407f80ca 0x80c4fc81ff1466 0x7ee68d846681bf 0x2a420f9c1f30411)))) (q (q (q (w 0x1fc00341ff8eb2 0x9e41228a3280ff 0x1c82103cd3b0ec2 0x81a11cc3df0aea) (w 0x3418782c5020e 0x34ec427828d055e 0x2e2406f845d0136 0x2b3405f89870516)) (q (w 0x8e410186b70aea 0x1fc46e88bd0412 0x7c40f0409b80ca 0x3c60b8b1109fa) (w 0x5e42018802817f 0x20458d86f5090e 0x23742ba80bf0eea 0x22f4484831700ca))) (q (q (w 0x229c04d888f0572 0x34a03fc00700fe 0xe204dc0d502f2 0x1fc032809b033e) (w 0x8240b2831c8073 0xa0408286a480cb 0x3841b28363009e 0xd7c17083330246)) (q (w 0x219444e892f0572 0xb4a03fc1651236 0xcba04dc8990dba 0xc8470240bf8502) (w 0x1e2c12f8215087a 0x6f403d40d3854e 0x8b406987d700f7 0x22c441e88a90706)))))) (q (q (q (q (q (w 0x1c5c164818906c2 0x228c45a88b1056e 0x3622032c0650072 0x1fe404e8d590486) (w 0x37e3eb80d3805e 0x36412f869d0e9a 0x22d444282011162 0xe4032809a820b)) (q (w 0x2cac1b280be8137 0x4441b987cf0fc2 0x2740108120817f 0x23404780bf005e) (w 0xadc09180e10e2e 0x59403f809b06f6 0x1fe01c8065020a 0x1ffc3ba854b02dd))) (q (q (w 0xed415f8dd707c6 0x23ac445854f0572 0x194082816500fe 0x19601c80250072) (w 0x1fe104857500cd 0x20c091409b8072 0x226445886dd0752 0x2fe04d80650072)) (q (w 0xe0c29d81bd17e1 0x127c086837717ba 0x1dc20983bf0eea 0x122404c8caf08ce) (w 0x804104825f0fae 0x19404d80bf110a 0x2f140108818820b 0x20c1b380770eea)))) (q (q (q (w 0xadc0918373090a 0xddc0178cb8820f 0x1dd41df849f03f6 0x82404c807712f6) (w 0x4140b281070912 0x2fe04d8065017e 0x200a082c25f1209 0x20416181bd1346)) (q (w 0x1dc4bd8775077e 0x82408287df0132 0x229c484888f062e 0x194226809b017e) (w 0xbc3fc40658072 0x14418240818fae 0x56c0ce875b003a 0x189c07c8541057a))) (q (q (w 0x19c2b7857700de 0x10bc0e782b7090a 0x127c06c87570a72 0x1e5c104816501c6) (w 0x2040d28039028a 0xfc3ee81ab0352 0x4fc401403980ca 0xe4033c0710c62)) (q (w 0x45a01cc0650352 0x6a40d5808102ca 0x1be01f87dd021a 0x1bc45382e31211) (w 0x1f7401c810f021a 0x1fe201cc065007e 0x3aa032c7d70306 0xbc3fd403b8076))))) (q (q (q (q (w 0x154c2428887103e 0xb6c45e82b70312 0x1dc3ba406f913e 0x48c0708083021a) (w 0x22f40378013110e 0x6cc0fc406f913e 0x1cc009810f021a 0x364242874d0eae)) (q (w 0x21042c588b9056e 0xfc3ee889f05b6 0x4a038c06f117a 0x32bc01d40998072) (w 0x19140c282090826 0x1f740388099021e 0x232c037819f007e 0xe445e82db113e))) (q (q (w 0x152c5f84039800e 0x1be10180ae8077 0xd941b182810059 0x234047832e80e3) (w 0xccc12a827d0502 0x26601787cc811b 0x56204dc4f10a11 0x8dc1ac407180e2)) (q (w 0x2fe15781d6815f 0x112082c2090406 0x1c3c0ab836705ee 0x4240cd4107854e) (w 0x1be03782088213 0x2cb43fd81c30fb1 0x3aa08bc15717a2 0x4860cf82d517e2)))) (q (q (q (w 0x7720adc3670559 0x6409685d708b2 0x2c4c21b80e10246 0xc3c1be416f8bae) (w 0x229428489bd03e2 0x8220c1c11d149a 0xc5c038406b80d6 0x215444a82b91656)) (q (w 0xa9c38789211216 0x822038c2c10d32 0xc6435241859a46 0x1764218812c8313) (w 0x1e1c3d28dc306a6 0x1e641b183650d2e 0x594484419d8582 0x188c15e82b50646))) (q (q (w 0xb043cc88651236 0x8dc12885d88367 0x317c16f888c8387 0x70c34b82090eee) (w 0xdac13c81b305ae 0x219448d821f033a 0x249449585710be2 0x73e45a82c114a2)) (q (w 0x8740ebc2110701 0x15c403a80b3033a 0x5143bd81cf03bb 0x219448d85f11256) (w 0x73e45a8039124a 0x4b400c805105e9 0xd541a982f10332 0x76c3d28dc3057a))))))))) (q (q (q (q (q (q (q (q (w 0x1a741b183650d2e 0x146160879901b2 0x187c25f89531211 0x1e944088dc30492) (w 0xb5c3f68bb3005e 0x1441b581b3050a 0x1c3c432891b043e 0x294406c8757054e)) (q (w 0x4b62b882c10f32 0x1d4059828100a1 0x24bc4958571025a 0x219449288b5039e) (w 0x2022096c0391236 0x6620d9c82b02f2 0xd0c17a8085810a 0xa1c1a280fd01f6))) (q (q (w 0x35a207ec1db0d4a 0x22c31741cf813a 0xf643ba41e182f2 0x7fc45383830416) (w 0x254520853b00c2 0x784451848701ee 0x1a740bc802f0fae 0x175a0fcc0d90eae)) (q (w 0x177c2d784a90d56 0x2fac0f8812719e6 0x31020fdc8af1152 0xa1c1c783ad030e) (w 0x22145da809d0f92 0x17c440d836d03f6 0x294406c869d056e 0x1fe441e88a90582)))) (q (q (q (w 0x134c059824d04f2 0x70416581fa830f 0xdc4167826883f7 0x7ec4428bb5013a) (w 0x294462f818702da 0x22b441e88a90582 0x2cc12682790796 0x5b610481f909a6)) (q (w 0x9ec1048c5f03f5 0x134c13c802f0fae 0x5b403a836b0402 0x294409688ad0796) (w 0xe40a2877b0582 0x192c00f840082db 0xf24196858f03ee 0x30dc4aa401f8ae2))) (q (q (w 0x1ffc24386b71482 0x152c3ba86e1003e 0x1fbc06287f70d5a 0x294440588050fe2) (w 0x1dd200fc1b30582 0x20941c183d901c6 0x290429d806103fe 0x208424380f7012a)) (q (w 0x3de01787cd03c2 0x1a7400f818782f2 0xc94104803901b2 0xd8c1b38317064e) (w 0x16bc0eb401f86ca 0x204c41387ef01fa 0x2820d9c82d1056 0x4ac13984930012))))) (q (q (q (q (w 0x3cc2e682410c36 0x7942a580b10766 0x2fac004c1270bce 0x6cc06d81c1044e) (w 0xa9c38785f1039e 0xb0434c80d90d3a 0x61c62f80b304f2 0x7c10480d90d3a)) (q (w 0xd841b3836306ca 0x7e0b68039025a 0x55c11d82bd0645 0x32440588050fe2) (w 0xc9c19082b70d3e 0x3da058c075064a 0x399a079c0d90d3a 0x1a74079815b1366))) (q (q (w 0x2c4104827901b2 0xdfc00440b186d6 0x317c0e0822717d6 0x82406d82790072) (w 0x7c1b581590162 0xe4153870f02da 0xa140924009825a 0x7e03a836b09a6)) (q (w 0xe1c64885e31ab9 0x1e2c18b8321064a 0x7c41e88a9054e 0x229c06981f6803f) (w 0x18b43eb86ad0dc2 0xe4412f827d0502 0x5c4011801f0166 0x22c445783cb0462)))) (q (q (q (w 0x4b4454883d115a 0x1a7415387a90012 0xb0452880d90e9a 0x97c04c401f8072) (w 0xa7473340b188c2 0x34e06c869d02b6 0x262079c5df03b1 0x5f204cc82f050a)) (q (w 0x91c0278019057a 0x2ad4733823b039a 0x1a7c06c869d02b6 0x18a44ae40f7856e) (w 0x177c2f0867b05de 0x32443ba81db0a96 0x20143f888090192 0x326405880d018a))) (q (q (w 0x2bfc093c0231a49 0x15c4118816d8d5a 0x250c4168813104e 0xc5c1608a5108c2) (w 0x59412e4171864a 0x5f6480802f05aa 0x241416a82dd01c5 0x169c127418787f2)) (q (w 0x145c3ba817d030e 0x191c2b3846b09fa 0x3240b8854b0372 0x1e2c1938325070e) (w 0xd8406c869d054e 0x3261b2836306ce 0x15c435681270b1d 0x209c2d382810462)))))) (q (q (q (q (q (w 0x11844a1882d1026 0x1fa413f80fc824f 0x2174489880d00f6 0x1ee03d87e481fb) (w 0x18a42b280f30cf5 0x169c1948db309fa 0x152c07e825f00f6 0x1e2c38781cf024e)) (q (w 0x36434e82a70f52 0xd841608a510d32 0x2cc1b2836306ce 0x61c3ba407b8192) (w 0x5f427e85170652 0x6e4323856708d6 0x32403d80b10a96 0x1ee06c869d06ce))) (q (q (w 0x15c411881c302d9 0x203440287f11012 0x8c448540b19016 0x9b4051832303e2) (w 0x8d404182bd0412 0x399c11d80f7039a 0x1a7404c815702b6 0x1a7c1608a5101b2)) (q (w 0x1d41928321056e 0x12204cc36b04f2 0x26406d802502ca 0xc8419383250162) (w 0x1d41b58159061e 0x24096801f00f6 0xb0452882a70e1e 0x2601c81450ef6)))) (q (q (q (w 0x7e16885e10409 0xc8a012c5170ee9 0xbc41af80cf056a 0xd243b888b880f7) (w 0x104c1ab81990106 0x1a7446185d70952 0xaac0a2877b01b2 0xd242414099918a)) (q (w 0x22f40b784130ba6 0x26416d81990106 0x1d5c34e85f1113e 0xaac0a2877b01b2) (w 0x26600488c50072 0x20c2d78c030701 0x66403d8209046a 0x231404c82db071a))) (q (q (w 0x22fc42080d90d3a 0xe446188cb113e 0x9d410440998012 0x20c5e382588147) (w 0x60c04e82f88163 0x3284104802f0966 0x283c2a9875f0786 0x7c3ab88411172)) (q (w 0xa9c3c581450ef6 0x230c2d385910046 0x3e406c82c114a2 0xaac46282db05e2) (w 0xe5c058401f917a 0x66404183bf003e 0x7c406c869d05b6 0xb0452885a70b22))))) (q (q (q (q (w 0x52c46288c30556 0x231c1608a510556 0xe400488cb0132 0x4342164009800e) (w 0x1d41878048803f 0x26609c87fa8093 0x1cc0bf810b0521 0x1ce434e83090792)) (q (w 0x2c606c87570e9a 0x17e46b584fd01b9 0x1f740cf818d0706 0x32601f80d90e9a) (w 0xbfc25c819102ed 0x38c0bf80730612 0x249448488eb0792 0x1d3434e87dd10ca))) (q (q (w 0x1e6435a80d90eae 0x363a039c03f0582 0x69406b882b027e 0x19a067c0390012) (w 0x1f7415480cf0162 0x1e6435a8a510352 0x324039803f0582 0x2bc2039c0390012)) (q (w 0x2403980d5005e 0x6a40d5806480e7 0x1940b2806680cb 0x19603980090352) (w 0x67c11081211441 0xfc3ee80e30a76 0x6a4039806500ce 0x13a2032c0070012)))) (q (q (q (w 0x19e1e483af0a62 0x1a039cbab0411 0x21043ee88bd0162 0x22e446188cb117e) (w 0xe4004803f00ca 0x67c01d806280cb 0x194004803b8e12 0x1f7c00087da8013)) (q (w 0x1e2c12782850f56 0x3946674001854e 0x38cc10185751b4a 0x196641820880c7) (w 0x3e414d822304cd 0xc3c041809309ea 0x333c07285a30136 0x24e10482030aea))) (q (q (w 0x26e189828103a5 0x3582058c08f0211 0x18c10440c98662 0x33e19c878c80c7) (w 0xd044c185e91075 0x14ac6fd801510e2 0xf200ac5b900ae 0xe742b881dd0386)) (q (w 0x73c1f6862481ab 0xb0434c85170112 0x105413282a081af 0x2e6c03080e58ace) (w 0x229c01880de81e7 0x35c044809d116a 0x1d3434e80f30a2e 0x35c451403181b2))))))) (q (q (q (q (q (q (w 0x36434e80f30062 0x35a418788728063 0x2261608699079a 0x229c3eb830b0715) (w 0x17e41048e3d0112 0x1dd408686110542 0xc606c869d0062 0x4442b38abb00c1)) (q (w 0x222c442862f069a 0x1a74018802100ae 0xc600380ab01b2 0x35e10981cb0479) (w 0x1f5a06fc51501e5 0x82471e808903d6 0x184415085f9037e 0x1a7406f8775021a))) (q (q (w 0x442044c03101b2 0x2ac01083950436 0xc40558089110a 0x6dc1d54021800e) (w 0x35c18140318f96 0x22615c8d6902ba 0x18ba06bc04d0036 0x20c06c869d035a)) (q (w 0x3e4086877501de 0x2243fc40df8042 0x4cc27e801d0206 0x1d340df82d50362) (w 0x134160869901b2 0x1dc3ba8e310706 0x162c12a82f10106 0x1fe200ec0df0042)))) (q (q (q (w 0x1474041833712ee 0x3fc3ba800f01de 0xa82007c0f9021a 0x84055800f019a) (w 0x3e00e80d90d3a 0x6bc05581c51391 0x2ac0108057089a 0x36c40c401d801e)) (q (w 0x1a74442801d156a 0x1c055800f01b2 0x762ad88ea801f 0x121c0bc81bf0ed9) (w 0x21cc16a8cb68043 0xee4187838302ca 0x824086819f1ad2 0xfc3ee82c10d32))) (q (q (w 0x1de055800f021e 0x229c02c84fd00b5 0x43c086819f00ee 0x3c01f87dd0156) (w 0x360c01a882080b3 0x15ac13b846b0142 0x107c1ac84fd046a 0x44011828f06c2)) (q (w 0x21cc1d1839f03e2 0x584187848f0112 0x1a6434f818f02ae 0xadc1dc82690e72) (w 0x4340cf80d90582 0xae4104803f0fba 0x3c2c580ab021e 0x2fdc2c6401180b2))))) (q (q (q (q (w 0x68c3fc881b0aa2 0x38a011c19f034e 0x159c1c5853b0706 0xc3c0a988a709fa) (w 0x4401187d710e6 0x43c086819f0412 0x3c01f87dd0156 0xc3c1d2400f800e)) (q (w 0x8d4180835d0023 0x20c13a827303e2 0x1a64086819f02f6 0x1f7415b869f0582) (w 0xd6055810f007e 0x1662348be917bd 0x17740db85510e19 0x4341dc407797ee))) (q (q (w 0xe3400883008143 0x9cc13a823503e2 0x462008c2c10d32 0x21206fc149077e) (w 0x44c04e408582aa 0x200c0ea811e81c7 0x3841fc894b1c62 0x3405c40e185e2)) (q (w 0x36060854b00c2 0x23ac172801d0511 0x261200ec8e711c6 0x228a05cc4930546) (w 0x3be45688a702fe 0x32dc3ef82d508ed 0x8e01187d681e7 0x4ac158826b17f5)))) (q (q (q (w 0x3c05582951a76 0x22d207bc209090e 0x22b445887f9023e 0x3fe244818481fb) (w 0x28740fa800317bd 0x20c10480038156 0x3fc079816502f6 0xa0c1df80fd01c2)) (q (w 0x6b404e84fd0eea 0x6fc06682d50362 0x33600780ab01b6 0x9604e810d0049) (w 0x16a071c0e305e1 0xe0c05580e302ea 0x85c2c7405b819a 0xefc37183d3065a))) (q (q (w 0x3ec00182f5000e 0x214041801910d2 0x32c40c87d50fee 0x294444a8839112e) (w 0xb0417880e30d3a 0xe0c055800f01b2 0x33402d81c7038a 0x2540d088028007)) (q (w 0x104c21d8537066a 0x14ec14183bf08c6 0x12246d88dc509fa 0xe0c0bd8083033e) (w 0x1d5c3ee810f021a 0x66055803f01b2 0x11d42098d1700b1 0x89429d82090a6e)))))) (q (q (q (q (q (w 0x1d5c00c80f3156e 0x4340bd80d90106 0x67c01f87dd021e 0x2ac06683830006) (w 0x38407e4003801e 0xe2c3ba8d8709fa 0x6fc015813f03d6 0x6600780ab01b6)) (q (w 0x274086800b0ee9 0x2e0df80ab01b6 0x65c1e6829f0bf1 0x1a7400180190016) (w 0x252c01a400b81b2 0x82420080fd0526 0x7ac1c5801d09fa 0x1ea40df8003027e))) (q (q (w 0x1f74086800f054e 0x2ac06d800b007e 0x7601182088033 0x384c423847101cd) (w 0x1544018807717ee 0x1a018c129137e 0xc465b81650142 0x1f7400c801d0412)) (q (w 0x36c0df800b007e 0x2e001800f0156 0x2c1c1819305e1 0x14ec02e8d868033) (w 0x3643ab8ca1005e 0x223c44582290156 0xc0558019112e 0x3200cc00b0706)))) (q (q (q (w 0x3942b585511382 0x3e404e80250412 0xe0c06c82f10d3a 0x24fc445400d8016) (w 0x64006801d911e 0x3600580030156 0x7400cc26505e1 0xc055800d038e)) (q (w 0x31d2006c00b0706 0xd3c1178c61143e 0x364414989c105d2 0x86c017820910e6) (w 0x4340bd8083033e 0xfc00583830fba 0x76055800d021e 0x154406089c102d1))) (q (q (w 0x5ec00e8ab70412 0xfc3ee810f021a 0x2c1c1800d033e 0x2bda001c0ab0006) (w 0x6b4010400b8a96 0x32ea006c1bf026a 0x762238255079a 0x63c4a580670bf1)) (q (w 0x8a010c03f0fba 0x4610482950022 0x32dc010817b0106 0x3406c874d003a) (w 0x6fc0bc809d0016 0xc055800f01b6 0x3605c80028017 0x7fc0f6845f1699))))) (q (q (q (q (w 0x121c04b898d0ad2 0xbc4012814c803b 0x86001800b0706 0x221444781110245) (w 0x2ac00680210047 0x360078003003a 0x5ec04180b90021 0xfc3ee810f021a)) (q (w 0xe0c00180ab001a 0x3dc001400d8016 0xc00c80228007 0xe0c006819f038e) (w 0x822001c0ab0016 0x32bc104400b847e 0x3e6038208801b 0x822008c2270411))) (q (q (w 0x70410440198282 0x860148208803b 0x822011c16b0411 0x34e41044029819e) (w 0xd608e82088063 0x1f7200ac0150411 0x127c12b403f807e 0x16e1b0836a80b3)) (q (w 0x10e0cf80dd0085 0x19943318b9d1991 0x16042bd862280bb 0x1de23980e880cf) (w 0x184400d81cb0311 0xd9400dcbb7091e 0x7c188818b06d6 0xadc34f86fd090a)))) (q (q (q (w 0xb043cc82b900ce 0x286200fc01f0626 0x14a404380eb1646 0x145402e40438086) (w 0xac03b87d880bb 0x6f40f540778a2a 0x1fe418a825e810b 0x2560dd82d50fae)) (q (w 0x25e0cf81370241 0xd8c10881cb0059 0x1d40598c2106ca 0x1e6403382b70dfa) (w 0x1592016c2b90582 0xd040f740a180c2 0x27e04f8dfb17aa 0x2204bc0970db1))) (q (q (w 0xb6c30840ab8006 0x2e615b84850006 0xc443cf85711b85 0x2c6c18c81610112) (w 0x1bf4242810d0c22 0xb043cc82b9056e 0x59428e84d48113 0x18a403d807514e2)) (q (w 0x18f42b8862300a2 0xb043cc82b900ce 0x306153870f0136 0x2482038c0711249) (w 0x1dec528885d01aa 0x1e6415c8067058e 0x20c06f40cb8582 0x66402580f905f6)))))))) (q (q (q (q (q (w 0x1214179861105e2 0x25840fe40cd856e 0x2400f804b0a2a 0x27200fc2f30006) (w 0x23441687ab027e 0x27647281070666 0x20aa061c0c31241 0xc54083880905aa)) (q (w 0x17414b40cf805a 0x238c038830f011a 0x7440618571005a 0x1e6415c806705e6) (w 0x604044405d8582 0x1c615b8485176e 0x18a4025851900f1 0xe0a03cc623121a))) (q (q (w 0x2403c80cd012a 0x22b4160879905e6 0xc44f88af0796 0x19ea044c8a71162) (w 0x115429d85fd00b6 0x104029804f1942 0x188c25a84a30c52 0x3643ab87390c4e)) (q (w 0x177c54382c10f32 0x10642eb85e10bc6 0xcf2020c2c70ef6 0x328429c84550966) (w 0x1b7c34b8053009e 0x175c2f180410566 0x2244518a870832 0x1dec06c87570e72)))) (q (q (q (w 0x22b4454883d058e 0x26c45388af0796 0x227c153870f1162 0x1e400440418006) (w 0x230c45e88c50556 0xb043cc82f30006 0x41c2a5882c809f 0x10415c804f003e)) (q (w 0x12c28c80c0803f 0x32c31e82f300e2 0x2ac31e8079109a 0x13c067801f0ae2) (w 0xb043cc82f30006 0x2da00fc0410572 0xf0c0a8404f8a2a 0x232c57f8bb50c5a))) (q (q (w 0x178424b84b5009e 0x29c31386290bc6 0x231415580c70ee2 0x210446188c71172) (w 0xae40338a5105e6 0x249a029c2c10f32 0x23202dc859013a 0x12c360810d0552)) (q (w 0xae40338a5105e6 0x13c06582c10f32 0x125c31480ab0c7a 0x16c02e86270c46) (w 0xb043cc82b900ce 0xc020801f00a6 0xc0218008803f 0xc01c801f803e))))) (q (q (q (q (w 0x2edc06b86108083 0x12c027c48f021a 0x162c179823300a7 0xadc37e848500b7) (w 0x1dc08b881c80bb 0x2af428a80610ace 0x36439c82b7090a 0x14c463805d1172)) (q (w 0x162c2ba82f30082 0x1bf4242889f003e 0xe202ec003056e 0x16402f40718006) (w 0x1c401f82b9021a 0x7c001889f00ba 0x206c42b805e807f 0x22c407483cf0102))) (q (q (w 0x11ac28a85671146 0x2af4119834b15ea 0x1ce415b84850aea 0x106020801f01b2) (w 0x17c24f815f05d9 0x16641e858b089a 0xaec159827d074d 0x20418a8b1b0166)) (q (w 0x16445180b11c7a 0x4345db8611009a 0xadc37e8485003e 0x22c404d88a9107a) (w 0xbcc02582a70e1e 0x25c2020c03f0082 0x13cc07683bf0002 0x18a42d28421092e)))) (q (q (w 0x159c01781b908d6 0x1842b286630cca 0x15d455e8515018a 0xc02d80530572) (w 0xadc37e848505e6 0xb41878071062a 0x7c2c5803f0082 0xc02180388003)) (q (w 0x60038001003e 0x7e0f88279060d 0xbf410782b306e1 0xc1c00881f1041a) (w 0x1d40598279049a 0x22a441e801705e6 0x1bf40008003113e 0x2d856e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1966135),(1,193),(2,15906488491),(3,114),(4,2031808),(5,11611234443),(6,13893189777),(7,70428415458710186940809350),(8,11812569223),(9,15503646784),(10,75264524642091273382944822),(11,16174653495),(12,98967590600846),(13,421997657215537724161153539272163365027872),(14,100617394978988),(15,11543126055),(16,113811266052235),(17,1080964527762538640),(18,14563074071),(19,136904701501641),(20,16711606441),(21,14429692049),(22,69517477640217699146792988),(23,1253521),(24,927838291402875024),(25,14228750536),(26,14429905031),(27,11879637135),(29,13893107745),(30,33801217360022313011377338762068873468206637219874),(33,16711680033),(34,1441187618846343197),(35,136903694622893),(36,6751801097942783492122),(37,14362787926),(39,767609266796248768371352854560),(40,163354645944955315847759547251088553164832),(42,1121528812595183789),(43,119309226369078),(47,1966170),(49,9187518998982898073783),(50,15571148983),(51,203417369485362),(52,16174973137),(53,113812742389902),(55,1040444775902396560),(57,132502560841870),(58,35738154893344),(61,2332742053813708535521707353702426),(62,136905372663886),(63,136355549864119),(64,3892510736),(66,16711393425),(67,16711885004),(72,136905305563302),(73,571993588077029086371523338272),(75,136903090765857),(76,990897480869085208),(79,9187564043224837619865),(80,14497218760),(81,11812520078),(82,12322934004626561294353),(84,1035933475196633138),(85,248),(86,132504037228577),(87,11585037196439035723821),(89,35737886392352),(90,9187564034978701901902),(92,47833051226144),(95,828762947891314822),(98,118210386133016),(100,1121514516997644435),(104,118761216082077),(105,2150183025642155659743182840922141),(108,428),(109,12215099446),(116,827030392408698227366784401425),(117,105563317993505),(119,103371644007129451826987030),(122,1121528812796502220),(130,1040432681274392710),(135,12214255649),(138,100617394896953),(145,50031738748942),(146,10268131344),(151,130304208887976),(152,105563586428961),(156,14765203601),(157,136903157612701),(158,136905372541104),(161,75264192600711141422186648),(162,3408064),(163,1121528264047124661),(164,1035891140911906854),(173,35738087669789),(177,1288079526508888075),(179,1288077326143430681),(185,9187514495932623872204),(188,16174522521),(202,98967926169768),(205,157232310435854),(206,4036598235580089173313597255656979784693776418),(218,116562259992721),(239,98967590600871),(241,136904634409167),(243,16711803040),(244,864754356548460608),(245,136899936362641),(249,127005875159182),(262,1035927981128999046),(271,1612345298024603689),(277,132502762373262),(293,7342497225312352008643820904333318),(298,2147663886),(301,86446092236734625036640282),(302,86446682532540587306393626),(303,62126769504273),(304,127558852821175),(312,52178486666293329288804682820804288534),(323,277328793864097631546246447120),(332,8486466158589753491595),(336,157240632016918),(338,8486475167988299972808),(339,413),(341,1035933475129811008),(347,432),(352,420),(355,416),(364,424),(365,12885426203),(371,126458401448087),(373,1080943082922958880),(387,11812569254),(390,11141234826),(405,1035933472109625382),(406,517972787932479526),(419,1121528812863414350),(424,292766414593589277),(429,58035154474291976380612634),(431,32989308665882),(437,35738154827808),(445,43432856993809),(449,1277979),(460,684626314036174864),(461,846820508001962237850074931258),(485,126451555524666),(486,927820692035207190),(491,83568924221463),(499,104576326629737570555781179),(508,16107044891),(515,50029926785038),(549,13892706443),(578,3547423),(583,11437499287489785290790),(596,517973337956999210),(644,116010759012502),(652,136903627759817),(681,927847086018789408),(698,227),(731,13282196226605859799080),(739,9187514494833112236232),(764,13825064987),(791,157240632016910),(837,8486466158039661658246),(847,3547451),(856,14794739135668052885538),(861,13893034119),(893,13892722831),(894,3547447),(912,127008761233591),(913,1080969475833340048),(934,3514711),(939,3514715),(951,1121515068699443345),(954,1753174),(957,3416427),(962,13318999609771288756258),(972,3449203),(983,8486475169637500330190),(1106,8486470661086043586694),(1146,114363102224523),(1178,136905573720217),(1185,1035913683047817277),(1189,15435874331),(1195,3481959),(1200,1121528264047395029),(1208,8855301932278463569979),(1209,113813212414094),(1211,1288079525166710798),(1213,113812742217870),(1218,132505111232672),(1223,3481935),(1251,136905372786893),(1253,824241204979908742),(1260,136905372663992),(1282,972895731307700371),(1292,105563586494497),(1294,113812742193290),(1317,1121528812863414441),(1320,3449191),(1343,14497194144),(1344,16174686353),(1350,14564319433),(1351,1288077324331466777),(1358,136903627784342),(1397,10469466139),(1402,136903963369680),(1430,1288072926284955665),(1466,136904768413877),(1492,136903627743435),(1547,1040455773166624934),(1552,11437499272096421175334),(1556,1121528813870399654),(1563,1035947225669755014),(1634,1080981022584717456),(1657,13208386729564038815782),(1674,69521130766659259036942470),(1709,136903225057464),(1716,11437499272096421175318),(1730,117657945194519),(1750,132506990280849),(1761,112443752355270242096021554),(1817,136903694672053),(1822,1288072926284922897),(1824,127005875323022),(1834,1121515066753458342),(1847,117657945956491),(1852,9187564033879257505968),(1856,15503646887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2386822 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x83c1f987850b6d 0x7c4106814919e6 0xdb413c83070022 0x17c403a80b306de) (w 0x22a441e863d002e 0x22b4001889f115e 0x2ac00382c114a2 0xf2008c2f30002)) (q (w 0x7c0594039815e 0xadc37e80171842 0x67401c401f8002 0x294415b869f0ae2) (w 0xae403382c70ef6 0xe618982c10f32 0x206a008c0110059 0x9ec0bc836b06de))) (q (q (w 0xc5401e80810ff2 0x227c1e588ad0022 0x17c4001883d1152 0x1e64528863d0002) (w 0x13d2008c0ab0582 0x189c0258497004a 0xbcc00182ab0172 0x3e415c82c10f32)) (q (w 0x4415b86fd1ad2 0xd6200fc011003e 0x1ac411b84a904a6 0xb5c6e1821f0f42) (w 0x231405488c30556 0x294415b869f1082 0x96160879900ce 0xdaa016c51513b1)))) (q (q (q (w 0x72c01c836504e2 0x123c086804f0036 0xadc34f86fd090a 0xb043cc82b900ce) (w 0xb402583130622 0xc3c00085f105e6 0x4415c801f004a 0x1c00180ab0c7a)) (q (w 0x21c04f81428023 0xc00885b9138e 0x2ac000801705e6 0x400180428003) (w 0x2a044c240018156 0x87c03d40118926 0x6e10f8050802f 0x53a00ec0210039))) (q (q (w 0x3c405d80bd0a46 0x65401181b50676 0x28c00588f51cde 0xa40f98e41061a) (w 0x2e7408575182e 0x91c14082cd01a5 0x56c1b5835f00ea 0x163a00fc15706ce)) (q (w 0x104c1df85d70bee 0x1f5400686fb12f6 0xd44528877b050a 0x22542b882c1058e) (w 0x225c00380db1032 0xc44388851132 0x11c00e400d8002 0xfaa00ec0870852))))) (q (q (q (q (w 0x119400e83b11752 0x51c0f1801908ce 0x361200ec0290d76 0x206c0dc854b15ea) (w 0x79c0f1840704aa 0x14640f180a08043 0x48c01040238a2a 0x2ac00e808300be)) (q (w 0x345450e400d801a 0xc01d800c803b 0xd6c140807a801b 0x20e44428003110e) (w 0x55c00380011122 0x36c40c83671132 0x225c4428003110e 0x25dc1eb40218002))) (q (q (w 0x1fc01040258336 0x7242b5402d801a 0x41419d865d01a2 0x98437d844b08ba) (w 0xc2ba800b0e42 0xb401380210d76 0x25c03f400b801a 0x4005810f0006)) (q (w 0x15c03e400b801a 0x1c00180090002 0x77a004c00b089a 0x1ac115800f16ea) (w 0x1a2c00e8c3700da 0x272a006c00b0d76 0xb9c00c84230192 0x11f44b9805508ca)))) (q (q (q (w 0x2c00680f50a1e 0x197405f400d8d76 0xa642f38615006e 0x8c0b9800d1cf2) (w 0xc05a8a8d090e 0xa400586bb089a 0x30a2006c0090156 0x3a0400580ab0aea)) (q (w 0x5a004c009001a 0x1141b389570ae2 0xb64387801f02ae 0x36c44a82a71032) (w 0x221c44288391122 0x20b2005c0010006 0xcb42a5890f003e 0x7c457a832b0292))) (q (q (w 0x129c15283bf07fa 0x2a7445284f90a12 0x2c01a85150006 0xa82006c0090156) (w 0x12b43d78af50a96 0x3407c811b12c2 0x2400582b7090a 0x250a006c0ab0a2a)) (q (w 0xdec02487e50056 0x238c45680031186 0x2c006894b0012 0x15c400d836a801b) (w 0x1f6c472828504be 0xb644ab884511be 0x2940928d84801f 0x263c3ba88a301de)))))) (q (q (q (q (q (w 0x2406c874d05b2 0x2a3c29d8098802f 0x6600182db03d2 0x1241b3802f0fdd) (w 0x2141508aeb0202 0x6400dc2b7090a 0xadc24287750016 0x1f9a00cc0ab001a)) (q (w 0x3c05287df07ce 0xb644c7863d0012 0x642a980d90eae 0x343ba8003002e) (w 0x972007c0090156 0x230c456894b0036 0x1dd415b8485001e 0x24001800b001a))) (q (q (w 0x2144b8400b8156 0x239c1fc82eb0092 0x2c44c88c71162 0x2ac00480010006) (w 0x24c031400b800e 0x3a0400480911caa 0x2ca006c00b0026 0xc413c8723022a)) (q (w 0x3a04004800300de 0x3400580210026 0x1dba005c0ab0042 0x14a449a813909a2) (w 0xca006c1eb1432 0xcec6628d5b14fe 0x4c4075813b0a52 0x2ac0cf80090006)))) (q (q (q (w 0x34000800b021e 0x43c055819f0006 0x2762005c0010016 0xc443800d8676) (w 0x3e294800b0002 0x8641668b2d050d 0xdac1af8485048e 0xd9c15b815b00ea)) (q (w 0x2244445881902ae 0x2400088851072 0x34009c00b0be2 0x3c294800b02f2) (w 0x2142a9400d8156 0x3e05580030012 0x2a04249813d0b8d 0x20740ab8b2d0fb2))) (q (q (w 0x22e444f800b001e 0xc00482b7090a 0x2143ec400f8156 0x4040b38e3d103a) (w 0xadc242800f0eea 0x1fec45c889f0156 0x3e0018009001a 0x3c00080db0025)) (q (w 0x14541a3800a8027 0x662a58af4802f 0x1f5c1e680f91149 0x1a40748a05006a) (w 0x24042801908d6 0xadc24285150016 0x92a00cc2d9131e 0xa840b1808f01f6))))) (q (q (q (w 0x22bc1e588a70c5e 0x6e0068003018a 0x38cc540812f1b59 0x20c1b387cd00e6) (w 0xe0c3178049165a 0x1dec15b84850036 0x640058a4b028a 0x4c0078003002e)) (q (w 0x4e00380ab0a2a 0x121400485f904b5 0x241cd4017856e 0xe641e640198eea) (w 0x2a040028dac8037 0x20c045801b00e6 0x2400b8019004a 0xadc24280d90e9a))) (q (w 0x34003800b0eea 0x52002c013001e 0x16e4000800300ca 0x1c00280ab0016) (w 0x2b40cf80108003 0x580030002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h23 h31 h55 h59 h61 h79 h95 h97 h112 h119 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have good : Claims4 f s2386822 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3929,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z960,(R u98 Z1828 98),Z2877⟩,⟨⟨(R Z298 u66 66),(R (R Z4031 u23 23) u121 121),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1200,(R u112 Z2042 112),(R u63 Z3269 63)⟩,⟨⟨(R u15 Z519 15),(R Z4127 u109 109),(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z1366 u31 31) u59 59),Z2227,Z3589⟩,⟨Z718,(R u126 Z1546 126),(R u34 (R u18 Z2561 18) 34),Z3808⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3949,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z997 82),Z1877,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z348 u79 79),(R Z4051 u93 93),(R Z348 u79 79),(R Z348 u79 79)⟩,Z1227,Z2077,Z3341⟩,⟨⟨(R Z560 u79 79),Z4154,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1407,(R u112 Z2262 112),Z3637⟩,⟨(R u15 Z778 15),(R (R Z1656 u95 95) u128 128),(R (R Z2645 u119 119) u123 123),Z3847⟩⟩,⟨⟨⟨Z185,Z3987,Z185,Z185⟩,(R (R Z1071 u93 93) u117 117),(R u98 Z1942 98),Z3084⟩,⟨⟨Z403,Z4072,Z403,Z403⟩,Z1259,(R u34 Z2137 34),Z3452⟩,⟨Z601,Z1436,(R (R Z2355 u48 48) u62 62),Z3697⟩,⟨Z820,Z1751,Z2682,Z3884⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4011 u121 121),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1119 82),(R (R Z2005 u111 111) u119 119),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4107,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1316 82),Z2185,Z3500⟩,⟨(R u15 Z632 15),Z1500,(R u112 Z2476 112),Z3763⟩,⟨(R u82 Z903 82),Z1790,Z2756,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3934,(R u65 Z28 65),(R u65 Z28 65)⟩,Z965,(R u98 Z1838 98),(R Z2883 u55 55)⟩,⟨⟨Z307,Z4036,Z307,Z307⟩,Z1210,(R u112 Z2046 112),Z3317⟩,⟨⟨(R u15 Z529 15),(R Z4131 u109 109),(R u15 Z529 15),(R u15 Z529 15)⟩,(R (R Z1390 u95 95) u123 123),Z2239,Z3601⟩,⟨Z722,Z1618,(R u98 (R u82 Z2587 82) 98),Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3954,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1007 82),(R (R (R Z1903 u97 97) u109 109) u117 117),Z2965⟩,⟨⟨Z378,(R Z4057 u93 93),Z378,Z378⟩,Z1232,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3395⟩,⟨⟨Z565,(R (R Z4159 u117 117) u121 121),Z565,Z565⟩,Z1414,(R u112 Z2268 112),Z3644⟩,⟨(R u15 Z783 15),(R u34 (R u1 Z1666 1) 34),Z2653,Z3858⟩⟩,⟨⟨⟨Z194,Z3995,Z194,Z194⟩,(R u18 Z1082 18),(R u98 Z1950 98),Z3089⟩,⟨⟨(R u1 Z411 1),(R Z4076 u121 121),(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1286 u93 93) u121 121),(R u98 Z2152 98),Z3462⟩,⟨Z613,Z1440,(R u112 Z2370 112),Z3719⟩,⟨(R Z824 u79 79),Z1763,Z2695,Z3891⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4017 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1161,(R (R Z2010 u111 111) u119 119),(R u126 (R u125 Z3208 125) 126)⟩,⟨⟨Z472,(R Z4111 u121 121),Z472,Z472⟩,(R u82 Z1325 82),(R Z2196 u59 59),Z3524⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),Z1506,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3786⟩,⟨(R u82 Z910 82),(R Z1795 u97 97),(R u126 Z2794 126),Z3914⟩⟩⟩,⟨⟨⟨⟨Z88,Z3938,Z88,Z88⟩,(R u18 Z971 18),Z1850,Z2901⟩,⟨⟨(R Z323 u23 23),Z4042,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1215,(R u112 Z2055 112),Z3323⟩,⟨⟨Z541,(R Z4144 u117 117),Z541,Z541⟩,Z1395,Z2253,Z3616⟩,⟨(R u15 Z729 15),(R Z1631 u31 31),(R (R Z2616 u55 55) u59 59),Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3958 u121 121),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1011 82),(R u34 Z1911 34),(R Z2990 u62 62)⟩,⟨⟨Z386,(R Z4061 u93 93),Z386,Z386⟩,Z1236,Z2117,Z3408⟩,⟨⟨Z587,(R Z4165 u121 121),Z587,Z587⟩,Z1424,Z2294,Z3680⟩,⟨Z791,(R u98 Z1735 98),Z2664,Z3864⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4002,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1089 18),Z1971,(R Z3094 u59 59)⟩,⟨⟨(R u1 Z421 1),Z4088,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1296 18),(R u98 Z2160 98),Z3467⟩,⟨Z618,Z1446,(R u63 Z2394 63),Z3735⟩,⟨(R u18 (R u1 Z840 1) 18),Z1768,Z2707,Z3899⟩⟩,⟨⟨⟨Z249,(R Z4022 u23 23),Z249,Z249⟩,(R Z1178 u119 119),Z2018,(R u126 (R u125 Z3212 125) 126)⟩,⟨⟨Z501,Z4117,Z501,Z501⟩,Z1337,Z2211,Z3560⟩,⟨Z691,(R Z1525 u62 62),Z2499,Z3792⟩,⟨Z917,(R u34 Z1801 34),Z2859,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3944,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z981 18),Z1866,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z336,Z4046,Z336,Z336⟩,Z1222,Z2065,Z3333⟩,⟨⟨Z548,(R Z4148 u121 121),Z548,Z548⟩,Z1402,Z2257,Z3620⟩,⟨(R (R u15 Z748 15) u31 31),Z1649,(R (R Z2641 u119 119) u123 123),Z3837⟩⟩,⟨⟨⟨Z146,Z3983,Z146,Z146⟩,Z1043,(R u98 Z1932 98),(R u126 Z3010 126)⟩,⟨⟨Z394,Z4067,Z394,Z394⟩,Z1248,(R u34 Z2128 34),Z3432⟩,⟨Z595,Z1429,(R Z2302 u61 61),Z3686⟩,⟨(R u112 Z816 112),(R u98 Z1740 98),Z2678,Z3880⟩⟩,⟨⟨⟨Z218,(R Z4007 u117 117),Z218,Z218⟩,(R u82 Z1109 82),(R Z1984 u55 55),Z3112⟩,⟨⟨(R u65 Z434 65),Z4099,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1305 18),Z2170,Z3493⟩,⟨(R u15 Z622 15),(R (R Z1469 u31 31) u61 61),(R u63 (R u15 Z2401 15) 63),Z3741⟩,⟨(R u82 (R u65 Z866 65) 82),Z1777,(R (R Z2722 u55 55) u61 61),Z3903⟩⟩,⟨⟨⟨Z282,(R Z4027 u23 23),Z282,Z282⟩,Z1182,(R Z2032 u48 48),(R u126 Z3222 126)⟩,⟨⟨Z512,(R Z4121 u121 121),Z512,Z512⟩,Z1349,(R (R Z2221 u111 111) u123 123),Z3577⟩,⟨Z703,Z1540,(R (R (R Z2539 u97 97) u117 117) u121 121),Z3801⟩,⟨(R Z940 u23 23),(R u34 Z1812 34),Z2873,(R Z3924 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3930 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,Z961,(R u98 Z1829 98),(R Z2880 u55 55)⟩,⟨⟨Z300,(R Z4032 u23 23),Z300,Z300⟩,Z1201,Z2043,(R u63 Z3271 63)⟩,⟨⟨Z522,(R (R Z4128 u109 109) u117 117),Z522,Z522⟩,(R (R Z1367 u31 31) u59 59),Z2231,Z3591⟩,⟨Z719,(R Z1547 u93 93),(R u98 (R u82 Z2577 82) 98),Z3810⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3950,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z998 82),Z1882,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z366,(R Z4053 u93 93),Z366,Z366⟩,Z1228,Z2083,Z3343⟩,⟨⟨(R Z561 u79 79),(R Z4155 u121 121),(R Z561 u79 79),(R Z561 u79 79)⟩,Z1411,Z2265,Z3639⟩,⟨(R u15 Z779 15),(R (R Z1657 u95 95) u128 128),(R (R Z2646 u119 119) u123 123),Z3848⟩⟩,⟨⟨⟨Z187,Z3988,Z187,Z187⟩,(R (R Z1074 u93 93) u117 117),(R u98 Z1943 98),Z3086⟩,⟨⟨Z404,Z4073,Z404,Z404⟩,Z1260,(R u98 Z2145 98),Z3456⟩,⟨Z607,Z1437,(R u126 (R u112 Z2367 112) 126),Z3703⟩,⟨(R u112 Z821 112),Z1752,Z2690,Z3885⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4012 u121 121),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1120 82),(R Z2007 u119 119),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z455,Z4108,Z455,Z455⟩,(R u82 Z1319 82),(R Z2191 u59 59),Z3505⟩,⟨(R u15 Z633 15),Z1501,(R u112 Z2479 112),Z3765⟩,⟨(R u82 Z906 82),Z1791,Z2757,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3935 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,Z966,(R u98 Z1839 98),(R Z2884 u55 55)⟩,⟨⟨(R u15 Z309 15),Z4038,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1211,(R u112 Z2051 112),Z3318⟩,⟨⟨(R u15 Z530 15),Z4141,(R u15 Z530 15),(R u15 Z530 15)⟩,(R (R Z1392 u95 95) u123 123),Z2243,Z3602⟩,⟨Z723,(R Z1627 u31 31),Z2594,Z3826⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3955,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1008 82),Z1905,Z2968⟩,⟨⟨Z379,(R Z4058 u93 93),Z379,Z379⟩,Z1233,(R (R Z2112 u97 97) u109 109),Z3399⟩,⟨⟨Z573,(R Z4160 u117 117),Z573,Z573⟩,Z1416,Z2269,Z3651⟩,⟨(R u15 Z785 15),(R u34 (R u1 Z1668 1) 34),Z2654,Z3860⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3996,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1083 18),Z1955,Z3091⟩,⟨⟨(R u1 Z414 1),Z4077,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1288,(R u98 Z2154 98),Z3463⟩,⟨Z615,Z1441,(R u126 (R u112 Z2371 112) 126),Z3721⟩,⟨(R u18 (R u1 Z833 1) 18),Z1764,Z2696,Z3895⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4018 u23 23) u93 93),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1167,Z2011,(R u126 (R u125 Z3209 125) 126)⟩,⟨⟨(R Z484 u2 2),Z4112,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1328 82),Z2198,Z3546⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),Z1508,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3787⟩,⟨(R u82 Z912 82),(R Z1796 u97 97),Z2795,(R Z3915 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3941,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z972 18),Z1852,Z2904⟩,⟨⟨Z329,Z4043,Z329,Z329⟩,Z1216,(R u112 Z2057 112),Z3325⟩,⟨⟨Z542,Z4145,Z542,Z542⟩,Z1399,(R u112 Z2254 112),Z3617⟩,⟨(R u15 Z735 15),Z1643,(R (R Z2619 u55 55) u59 59),Z3832⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3959,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1012 82),(R u34 Z1916 34),(R Z2991 u62 62)⟩,⟨⟨Z387,(R (R Z4062 u93 93) u121 121),Z387,Z387⟩,Z1239,(R u34 Z2122 34),Z3412⟩,⟨Z588,Z1425,(R Z2297 u61 61),Z3682⟩,⟨Z794,(R u98 Z1736 98),Z2665,Z3866⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4004,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1094 18),(R Z1979 u55 55),(R Z3095 u59 59)⟩,⟨⟨(R u1 Z423 1),Z4091,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1297 18),(R u98 Z2161 98),Z3488⟩,⟨(R u15 Z619 15),Z1452,(R u63 Z2396 63),Z3737⟩,⟨(R u82 (R u65 Z859 65) 82),Z1769,Z2710,(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z261,(R Z4023 u23 23),Z261,Z261⟩,(R (R Z1179 u95 95) u119 119),Z2021,(R u126 (R u125 Z3213 125) 126)⟩,⟨⟨Z504,Z4118,Z504,Z504⟩,Z1341,(R (R Z2217 u111 111) u123 123),Z3569⟩,⟨Z693,(R Z1526 u62 62),Z2511,Z3794⟩,⟨Z926,(R u34 Z1802 34),Z2870,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3945 u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z982 18),Z1867,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z342,(R Z4047 u121 121),Z342,Z342⟩,Z1223,Z2067,Z3335⟩,⟨⟨Z554,Z4149,Z554,Z554⟩,Z1403,Z2258,Z3632⟩,⟨(R (R u15 Z749 15) u31 31),(R Z1653 u95 95),(R (R Z2642 u119 119) u123 123),Z3840⟩⟩,⟨⟨⟨Z158,Z3984,Z158,Z158⟩,(R Z1044 u23 23),(R u98 Z1936 98),(R Z3015 u121 121)⟩,⟨⟨Z398,Z4068,Z398,Z398⟩,Z1251,(R u34 Z2131 34),Z3434⟩,⟨Z597,Z1430,Z2329,Z3688⟩,⟨Z817,(R u98 Z1742 98),Z2679,Z3881⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4008 u117 117),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1113 82),Z1985,Z3113⟩,⟨⟨(R u65 Z440 65),Z4103,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1306 18),Z2172,Z3495⟩,⟨Z628,(R (R Z1470 u31 31) u61 61),(R u63 (R u15 Z2402 15) 63),Z3742⟩,⟨(R u18 (R Z900 u2 2) 18),Z1778,(R (R Z2724 u55 55) u61 61),Z3906⟩⟩,⟨⟨⟨Z287,(R Z4028 u23 23),Z287,Z287⟩,Z1196,(R u112 Z2039 112),(R (R u126 Z3229 126) u128 128)⟩,⟨⟨(R u15 Z513 15),Z4122,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1355,(R (R Z2222 u111 111) u123 123),Z3578⟩,⟨Z705,(R u126 Z1541 126),(R u34 (R u18 Z2551 18) 34),Z3803⟩,⟨Z948,Z1824,Z2874,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3932,(R u65 Z25 65),(R u65 Z25 65)⟩,Z962,(R u98 Z1836 98),(R Z2881 u55 55)⟩,⟨⟨(R u15 Z302 15),(R Z4034 u93 93),(R u15 Z302 15),(R u15 Z302 15)⟩,Z1202,Z2044,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z524 15),(R Z4129 u109 109),(R u15 Z524 15),(R u15 Z524 15)⟩,Z1375,Z2232,Z3595⟩,⟨Z720,Z1606,(R u98 (R u82 Z2583 82) 98),Z3813⟩⟩,⟨⟨⟨Z113,(R Z3951 u109 109),Z113,Z113⟩,(R u82 Z999 82),(R (R (R Z1899 u97 97) u109 109) u117 117),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z374,(R Z4054 u93 93),Z374,Z374⟩,Z1229,Z2086,Z3366⟩,⟨⟨(R Z563 u79 79),Z4156,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1412,(R u112 Z2266 112),Z3641⟩,⟨(R u15 Z780 15),(R Z1658 u128 128),Z2647,Z3849⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3993,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1076,(R u98 Z1944 98),Z3087⟩,⟨⟨Z405,(R Z4074 u117 117),Z405,Z405⟩,Z1264,(R u98 Z2148 98),Z3458⟩,⟨Z608,Z1438,(R u112 Z2368 112),Z3716⟩,⟨(R u112 Z822 112),Z1754,Z2691,Z3886⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4013,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1156,(R (R Z2008 u111 111) u119 119),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z460,(R Z4109 u117 117),Z460,Z460⟩,(R u82 Z1322 82),(R Z2193 u59 59),Z3517⟩,⟨(R u15 Z634 15),Z1502,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3773⟩,⟨(R u82 Z907 82),Z1792,(R Z2779 u62 62),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3936,(R u65 Z31 65),(R u65 Z31 65)⟩,Z967,(R u98 Z1840 98),Z2897⟩,⟨⟨(R u15 Z315 15),Z4039,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1212,(R u112 Z2052 112),Z3319⟩,⟨⟨(R u15 Z531 15),Z4142,(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R Z1393 u95 95) u123 123),(R u112 Z2250 112),Z3613⟩,⟨(R u15 Z725 15),(R Z1629 u31 31),Z2604,Z3828⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3956 u117 117),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1009 82),(R u34 Z1906 34),Z2969⟩,⟨⟨Z383,(R Z4059 u93 93),Z383,Z383⟩,Z1234,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3403⟩,⟨⟨Z585,(R Z4162 u121 121),Z585,Z585⟩,Z1420,Z2273,Z3654⟩,⟨Z788,(R u34 (R u1 Z1669 1) 34),Z2655,Z3861⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3997 u109 109),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1087 18),Z1958,(R Z3092 u59 59)⟩,⟨⟨(R u1 Z417 1),Z4081,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1290 18),(R u98 Z2157 98),Z3464⟩,⟨Z616,Z1442,(R u126 Z2374 126),Z3722⟩,⟨(R u18 (R u1 Z836 1) 18),Z1765,Z2697,Z3896⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4019 u23 23),(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1176 u95 95),Z2014,(R u126 (R u125 Z3210 125) 126)⟩,⟨⟨Z486,(R Z4114 u109 109),Z486,Z486⟩,(R u82 Z1329 82),Z2200,Z3553⟩,⟨Z671,Z1512,(R (R u112 Z2487 112) u128 128),Z3789⟩,⟨(R u82 Z914 82),Z1799,(R u126 Z2799 126),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3942,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z973 18),Z1854,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z330,Z4044,Z330,Z330⟩,Z1217,Z2060,Z3327⟩,⟨⟨Z546,Z4146,Z546,Z546⟩,Z1400,(R u112 Z2255 112),Z3618⟩,⟨(R u15 Z746 15),Z1644,(R (R Z2620 u55 55) u59 59),Z3833⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3981 u23 23),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1023,(R u34 Z1917 34),(R u126 Z3003 126)⟩,⟨⟨Z388,(R Z4063 u93 93),Z388,Z388⟩,Z1242,(R u34 Z2125 34),Z3417⟩,⟨Z590,Z1426,(R Z2299 u61 61),Z3683⟩,⟨Z814,(R u98 Z1737 98),Z2671,Z3868⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4005,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1103 82),(R Z1982 u55 55),(R Z3096 u59 59)⟩,⟨⟨(R u1 Z426 1),Z4095,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1299 18),(R u98 Z2163 98),Z3489⟩,⟨(R u15 Z620 15),Z1453,(R u63 (R u15 Z2398 15) 63),Z3738⟩,⟨(R u82 (R u65 Z862 65) 82),Z1770,Z2719,Z3901⟩⟩,⟨⟨⟨Z275,(R (R Z4024 u23 23) u109 109),Z275,Z275⟩,(R (R Z1180 u95 95) u119 119),Z2027,(R u126 Z3220 126)⟩,⟨⟨(R Z507 u66 66),(R Z4119 u117 117),(R Z507 u66 66),(R Z507 u66 66)⟩,Z1343,(R (R Z2219 u111 111) u123 123),Z3572⟩,⟨Z694,Z1538,Z2512,Z3795⟩,⟨Z937,(R u34 Z1810 34),Z2871,(R Z3922 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3946,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z983 18),Z1868,(R Z2911 u128 128)⟩,⟨⟨Z345,Z4048,Z345,Z345⟩,Z1225,Z2070,Z3337⟩,⟨⟨Z558,Z4150,Z558,Z558⟩,Z1404,Z2259,Z3633⟩,⟨(R (R u15 Z750 15) u31 31),(R (R Z1654 u95 95) u128 128),(R Z2643 u119 119),Z3841⟩⟩,⟨⟨⟨Z159,(R Z3985 u93 93),Z159,Z159⟩,(R Z1046 u23 23),(R u98 Z1937 98),Z3071⟩,⟨⟨Z399,(R Z4069 u109 109),Z399,Z399⟩,Z1254,(R u34 Z2132 34),Z3437⟩,⟨Z598,Z1432,Z2336,Z3690⟩,⟨(R u112 Z818 112),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2680,Z3882⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4009,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1114 82),Z1991,Z3117⟩,⟨⟨(R u65 Z446 65),(R Z4104 u109 109),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1308 18),Z2174,Z3496⟩,⟨(R u15 Z630 15),(R (R Z1471 u31 31) u61 61),(R u112 Z2472 112),Z3745⟩,⟨(R u82 Z901 82),Z1780,(R (R Z2726 u55 55) u61 61),Z3907⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z4029 u23 23) u117 117),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1197,Z2040,(R u63 Z3235 63)⟩,⟨⟨(R u15 Z517 15),(R Z4125 u109 109),(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1363 u31 31) u59 59),Z2223,Z3579⟩,⟨Z716,(R u126 Z1542 126),(R u34 (R u18 Z2557 18) 34),Z3805⟩,⟨Z950,(R u98 Z1826 98),Z2875,Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3933,(R u65 Z26 65),(R u65 Z26 65)⟩,Z964,(R u98 Z1837 98),(R Z2882 u55 55)⟩,⟨⟨(R u15 Z305 15),Z4035,(R u15 Z305 15),(R u15 Z305 15)⟩,(R Z1205 u23 23),(R u112 Z2045 112),(R (R Z3290 u48 48) u62 62)⟩,⟨⟨(R u15 Z525 15),(R (R Z4130 u109 109) u121 121),(R u15 Z525 15),(R u15 Z525 15)⟩,(R (R Z1389 u95 95) u123 123),Z2233,Z3596⟩,⟨Z721,Z1617,(R u98 (R u82 Z2586 82) 98),Z3817⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3953,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1000 82),(R (R Z1901 u97 97) u117 117),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z377,(R (R Z4055 u93 93) u109 109),Z377,Z377⟩,Z1231,Z2094,Z3385⟩,⟨⟨(R Z564 u79 79),(R Z4158 u117 117),(R Z564 u79 79),(R Z564 u79 79)⟩,Z1413,(R u112 Z2267 112),Z3642⟩,⟨(R u15 Z782 15),(R u34 (R u1 Z1663 1) 34),Z2652,Z3854⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3994,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1077 18),(R u98 Z1948 98),Z3088⟩,⟨⟨Z406,Z4075,Z406,Z406⟩,(R (R Z1283 u93 93) u121 121),(R u98 Z2151 98),Z3460⟩,⟨Z611,Z1439,(R u126 (R u112 Z2369 112) 126),Z3718⟩,⟨(R u112 Z823 112),Z1755,Z2693,Z3890⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4014,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1158,(R (R Z2009 u111 111) u119 119),(R Z3123 u128 128)⟩,⟨⟨Z471,Z4110,Z471,Z471⟩,(R u82 Z1323 82),(R Z2195 u59 59),Z3521⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),Z1503,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3784⟩,⟨(R u82 Z909 82),(R Z1794 u97 97),(R u126 Z2793 126),(R Z3913 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3937 u121 121),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z970,(R u98 Z1841 98),Z2898⟩,⟨⟨(R u15 Z318 15),(R Z4040 u109 109),(R u15 Z318 15),(R u15 Z318 15)⟩,Z1213,(R u112 Z2054 112),Z3321⟩,⟨⟨Z532,(R Z4143 u117 117),Z532,Z532⟩,Z1394,Z2252,Z3614⟩,⟨(R u15 Z726 15),(R Z1630 u31 31),(R (R Z2615 u55 55) u59 59),Z3829⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3957,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1010 82),(R u34 Z1910 34),Z2975⟩,⟨⟨Z384,(R (R Z4060 u93 93) u117 117),Z384,Z384⟩,Z1235,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3405⟩,⟨⟨Z586,Z4163,Z586,Z586⟩,Z1421,Z2281,Z3668⟩,⟨Z789,(R u34 (R Z1729 u2 2) 34),Z2656,Z3862⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3998 u109 109),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1088 18),Z1959,(R Z3093 u59 59)⟩,⟨⟨(R u1 Z420 1),(R Z4083 u109 109),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1293 18),(R u98 Z2158 98),Z3465⟩,⟨Z617,Z1444,(R u126 Z2375 126),Z3724⟩,⟨(R u18 (R u1 Z838 1) 18),Z1766,Z2699,Z3898⟩⟩,⟨⟨⟨Z244,(R Z4020 u23 23),Z244,Z244⟩,(R (R Z1177 u95 95) u119 119),Z2017,(R u126 (R u125 Z3211 125) 126)⟩,⟨⟨Z497,Z4116,Z497,Z497⟩,(R u82 Z1331 82),Z2205,Z3559⟩,⟨Z687,Z1514,Z2488,Z3791⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1800 34),(R Z2802 u117 117),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z3943 u23 23),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z974 18),Z1860,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z333,(R Z4045 u117 117),Z333,Z333⟩,Z1218,Z2064,Z3328⟩,⟨⟨Z547,(R Z4147 u121 121),Z547,Z547⟩,Z1401,(R u112 Z2256 112),Z3619⟩,⟨(R (R u15 Z747 15) u31 31),Z1646,Z2630,Z3835⟩⟩,⟨⟨⟨Z139,(R Z3982 u23 23),Z139,Z139⟩,Z1032,(R u34 Z1922 34),(R u126 Z3004 126)⟩,⟨⟨Z392,Z4065,Z392,Z392⟩,Z1247,(R u34 Z2126 34),Z3418⟩,⟨Z594,Z1427,(R Z2300 u61 61),Z3684⟩,⟨Z815,(R u98 Z1739 98),Z2673,Z3875⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4006,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1107 82),(R Z1983 u55 55),Z3111⟩,⟨⟨Z429,(R Z4097 u121 121),Z429,Z429⟩,(R u18 Z1303 18),Z2166,Z3491⟩,⟨(R u15 Z621 15),Z1455,(R u63 Z2399 63),Z3739⟩,⟨(R u82 (R u65 Z864 65) 82),Z1772,(R (R Z2721 u55 55) u61 61),(R Z3902 u93 93)⟩⟩,⟨⟨⟨Z281,(R Z4026 u23 23),Z281,Z281⟩,(R (R Z1181 u95 95) u119 119),Z2030,(R u126 Z3221 126)⟩,⟨⟨(R Z510 u66 66),Z4120,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1344,(R Z2220 u123 123),Z3575⟩,⟨Z695,(R u126 Z1539 126),(R (R Z2538 u97 97) u121 121),Z3800⟩,⟨(R Z938 u23 23),(R u34 Z1811 34),Z2872,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3947,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z985 18),Z1872,Z2922⟩,⟨⟨(R Z347 u79 79),(R Z4050 u93 93),(R Z347 u79 79),(R Z347 u79 79)⟩,Z1226,Z2076,Z3339⟩,⟨⟨(R Z559 u79 79),(R Z4153 u117 117),(R Z559 u79 79),(R Z559 u79 79)⟩,Z1406,(R u112 Z2261 112),Z3635⟩,⟨Z777,(R (R Z1655 u95 95) u128 128),(R Z2644 u123 123),Z3842⟩⟩,⟨⟨⟨Z172,(R Z3986 u93 93),Z172,Z172⟩,Z1052,(R u98 Z1938 98),Z3082⟩,⟨⟨Z400,Z4071,Z400,Z400⟩,Z1256,(R u34 Z2134 34),Z3439⟩,⟨Z599,Z1433,Z2338,Z3694⟩,⟨(R u112 Z819 112),Z1746,Z2681,Z3883⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4010,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1115 82),Z1997,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4106,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1311,Z2179,Z3498⟩,⟨(R u15 Z631 15),(R (R Z1473 u31 31) u61 61),(R u112 Z2474 112),Z3756⟩,⟨(R u82 Z902 82),Z1789,Z2753,(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4030 u23 23),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1199,Z2041,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u15 Z518 15),(R Z4126 u109 109),(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z1364 u31 31) u59 59),Z2226,Z3582⟩,⟨Z717,(R u126 Z1545 126),(R u34 (R u18 Z2560 18) 34),Z3806⟩,⟨Z952,(R u98 Z1827 98),Z2876,Z3928⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
