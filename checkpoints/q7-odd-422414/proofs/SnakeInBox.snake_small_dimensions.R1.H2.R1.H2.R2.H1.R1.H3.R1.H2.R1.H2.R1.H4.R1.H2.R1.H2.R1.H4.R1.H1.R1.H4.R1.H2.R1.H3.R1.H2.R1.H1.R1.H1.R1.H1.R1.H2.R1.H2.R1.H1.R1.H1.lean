import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2546959 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 62126769446957) (lf 63227757748243) (lf 8658067569)) (node (lf 113811198713999) (lf 4362543145) (lf 120410684874907) (lf 3293509)) (node (lf 14698111115) (lf 96718788228421268019740704) (lf 1612345848116068390) (lf 3219847)) (node (lf 15637881001) (lf 7315497035) (lf 13577380161132188991536) (lf 126457662455886))) (node (node (lf 10134610055) (lf 106114751733905) (lf 7852466261) (lf 3547567)) (node (lf 97316511015053) (lf 103366643826858) (lf 123709890977949) (lf 3539287)) (node (lf 10335993998) (lf 56630151012359) (lf 131957033582760) (lf 117657408552976)) (node (lf 102816082649227) (lf 12322848423588720623630) (lf 1666395641519816786) (lf 1785946))) (node (node (lf 5033385995) (lf 133603213615283) (lf 12617996333166656897094) (lf 3244331)) (node (lf 14161240211) (lf 106115557187757) (lf 9298167940976408625308) (lf 3457383)) (node (lf 1417385) (lf 5973352521) (lf 129758144512170) (lf 128653330300956)) (node (lf 11879686315) (lf 62127843434569) (lf 139104664576213) (lf 133057014022256))) (node (node (lf 1171471) (lf 16443187381) (lf 5973401673) (lf 3359035)) (node (lf 5973155849) (lf 9298010295745849426076) (lf 15101296856) (lf 3375473)) (node (lf 1035923583082487942) (lf 12175256455500821782538) (lf 139104127639757) (lf 131953878499386)) (node (lf 97318524510351) (lf 132506252353741) (lf 14020102025498824900700) (lf 97318524510351)))) (node (node (node (lf 9799024774) (lf 106114751783085) (lf 118211795902611) (lf 8657969217)) (node (lf 11745222791) (lf 1531963) (lf 120410617757850) (lf 3342667)) (node (lf 8043618171440365453450) (lf 12953551024) (lf 15504007367) (lf 3359103)) (node (lf 58827026571307) (lf 7315628109) (lf 132507057856689) (lf 1687630))) (node (node (lf 13355901063) (lf 7084346957107568115856) (lf 14832804051) (lf 3211535)) (node (lf 936845489248256136) (lf 1548349) (lf 121510733389981) (lf 3318163)) (node (lf 10335993998) (lf 127007486189767) (lf 59930565173323) (lf 128652524994576)) (node (lf 837765199746654346) (lf 114912858300559) (lf 16443662563) (lf 131956428636256))) (node (node (lf 10403045515) (lf 133052988022930) (lf 14564384979) (lf 3408175)) (node (lf 99516339626131) (lf 139100906021045) (lf 6376087639) (lf 3342697)) (node (lf 1368103) (lf 14564270279) (lf 1941613) (lf 105564793733166)) (node (lf 11879686285) (lf 62128917192781) (lf 138554908754132) (lf 2064508))) (node (node (lf 43431850270727) (lf 3825524759) (lf 123709622509769) (lf 3506491)) (node (lf 50031738707987) (lf 4362592303) (lf 63229100089443) (lf 3506545)) (node (lf 3825541159) (lf 129206509478091) (lf 139104127393965) (lf 117660629778496)) (node (lf 96768768688294) (lf 123709085524113) (lf 139104664527069) (lf 96768768688294)))) (node (node (node (lf 4764852231) (lf 97318524493969) (lf 120410953375891) (lf 3195139)) (node (lf 7600842263877932630150) (lf 11584834534455804051498) (lf 68725987057755) (lf 3457359)) (node (lf 85837127663781805736280084) (lf 1679561) (lf 1908841) (lf 3473791)) (node (lf 58827026554891) (lf 14832771277) (lf 132506990739632) (lf 126458199326806))) (node (node (lf 110512261177481) (lf 3959857203) (lf 14564368533) (lf 3375389)) (node (lf 5570224147) (lf 68723839311931) (lf 139103322218701) (lf 3490145)) (node (lf 35736342732817) (lf 118211393151111) (lf 1630362445917470762) (lf 95667980976156)) (node (lf 1417261) (lf 114363102478478) (lf 134706483716275) (lf 128658296356966))) (node (node (lf 13624369291) (lf 3825639445) (lf 14430134423) (lf 3522863)) (node (lf 712727) (lf 106115557138589) (lf 53332555800657) (lf 3457387)) (node (lf 6912532487) (lf 14027399305) (lf 68727060930637) (lf 1425454)) (node (lf 1433647) (lf 132505178595533) (lf 1990887) (lf 1433647))) (node (node (lf 9961593089371192508422) (lf 1396149973103722518) (lf 51133398278219) (lf 3375425)) (node (lf 10537361547) (lf 1581121) (lf 133606435250403) (lf 3506547)) (node (lf 7046897705) (lf 129206509461643) (lf 1135039063399170220) (lf 128655746220096)) (node (lf 1450033) (lf 8855378520966094717072) (lf 139104597409980) (lf 1450033)))) (node (node (node (lf 79187223900077411688054791) (lf 132503030849681) (lf 1089990970819895442) (lf 3350935)) (node (lf 44533509398537) (lf 103916399648939) (lf 68725718491165) (lf 3408215)) (node (lf 990878240020267148) (lf 1630279) (lf 1621357445551554600) (lf 95667175669776)) (node (lf 102816082665643) (lf 14832738445) (lf 1990771) (lf 1753174))) (node (node (lf 1812062219) (lf 7718002739) (lf 48934106587207) (lf 3260709)) (node (lf 10403111059) (lf 68723839311925) (lf 139103053652125) (lf 3342691)) (node (lf 6509830161) (lf 1035945575462789254) (lf 130307900334251) (lf 117658213859356)) (node (lf 3288702989) (lf 53331750412365) (lf 68727329415253) (lf 138553901154406))) (node (node (lf 42333143965709) (lf 12685058227) (lf 53332287348821) (lf 3424567)) (node (lf 14429642887) (lf 139101174472861) (lf 106390194929471083827036192) (lf 3244397)) (node (lf 127004935774343) (lf 50033081294923) (lf 13429788193594314162220) (lf 119859250413626)) (node (lf 11142112670088899674126) (lf 114912858284177) (lf 2072701) (lf 11142112670088899674126))) (node (node (lf 96216999387271) (lf 466997) (lf 12765570287405265141786) (lf 3522881)) (node (lf 102814874558603) (lf 35737953509409) (lf 1892455) (lf 3342709)) (node (lf 12416589993) (lf 1053962173263995018) (lf 70926084153425) (lf 138551351017536)) (node (lf 26941189333009) (lf 63228026200147) (lf 1056863) (lf 26941189333009))))) (node (node (node (node (lf 1138823) (lf 35737416572945) (lf 63228026183699) (lf 8658067553)) (node (lf 11745222795) (lf 12886417588) (lf 120960977617098) (lf 3342661)) (node (lf 14698373275) (lf 106115490054320) (lf 1612345298024710182) (lf 3375485)) (node (lf 8560118009301034123400) (lf 6241787981) (lf 13577380161132188794928) (lf 128656685744206))) (node (node (lf 11208351879) (lf 132504104607913) (lf 5973385237) (lf 3383707)) (node (lf 792713258540826760) (lf 103366643826842) (lf 139103053766869) (lf 3359067)) (node (lf 1261718) (lf 56630687883271) (lf 128108541313192) (lf 119856431841296)) (node (lf 129205167055019) (lf 12322848423588720590862) (lf 1666395641519816754) (lf 138553095848026))) (node (node (lf 5033517067) (lf 133603213598867) (lf 12617996333166656897046) (lf 3309867)) (node (lf 14161436819) (lf 106115557187741) (lf 6510338139) (lf 3506535)) (node (lf 1482921) (lf 7047094345) (lf 129758144315562) (lf 131951865233436)) (node (lf 12684992683) (lf 62128917192783) (lf 139104664576181) (lf 1966192))) (node (node (lf 25839664226315) (lf 12685058197) (lf 6510288981) (lf 3391803)) (node (lf 1269787) (lf 9298023808193998979228) (lf 15101296848) (lf 3408241)) (node (lf 126455112851590) (lf 12175328513094859710474) (lf 139104127639725) (lf 1523770)) (node (lf 97318524477583) (lf 123709085556881) (lf 14020102025498824900668) (lf 97318524477583)))) (node (node (node (lf 1105927) (lf 97318524526737) (lf 133605361361107) (lf 8657838145)) (node (lf 13892706439) (lf 33539064487979) (lf 1810525) (lf 3359055)) (node (lf 1286173) (lf 12953518256) (lf 15504007335) (lf 3383707)) (node (lf 58827831877675) (lf 14027432139) (lf 132507057660081) (lf 138552290541646))) (node (node (lf 13356032135) (lf 8855301943827497320616) (lf 16443416787) (lf 3490065)) (node (lf 936845489248239752) (lf 35738222026805) (lf 139103053766813) (lf 3375457)) (node (lf 2214830097) (lf 113812943986823) (lf 59930564976683) (lf 131951059927056)) (node (lf 1053944579064430763) (lf 113813078204559) (lf 16443662547) (lf 133055940280416))) (node (node (lf 11476787339) (lf 1482805) (lf 119311441748119) (lf 3440943)) (node (lf 117108525670547) (lf 103916399599773) (lf 6376087631) (lf 3359083)) (node (lf 3154452519) (lf 15638012103) (lf 68727060930667) (lf 113261375242286)) (node (lf 15906250925) (lf 53331750395921) (lf 138554908754100) (lf 15906250925))) (node (node (lf 43433863553039) (lf 3422871575) (lf 1008925627905638600) (lf 3522875)) (node (lf 50031738707979) (lf 516155) (lf 194620672491619) (lf 3391859)) (node (lf 7046766631) (lf 129207314784459) (lf 1135039063399416012) (lf 119859653066816)) (node (lf 96768768688270) (lf 132505178546321) (lf 139104664395965) (lf 96768768688270)))) (node (node (node (lf 2617434119) (lf 132503030849705) (lf 133605361344659) (lf 3285391)) (node (lf 1187857) (lf 11584834534455804051482) (lf 53332555816989) (lf 3490127)) (node (lf 85837127663781805736280076) (lf 1745097) (lf 62129454243913) (lf 3506559)) (node (lf 58827831861259) (lf 15906513101) (lf 132506990543024) (lf 128657222615126))) (node (node (lf 109962438189190) (lf 7717953587) (lf 16443482325) (lf 3490077)) (node (lf 5570256915) (lf 68723570860085) (lf 123709890863261) (lf 3514795)) (node (lf 53328528777233) (lf 127007486173319) (lf 1630362445917274154) (lf 102265050841116)) (node (lf 3288703019) (lf 114363102445710) (lf 16309313715) (lf 131956831289446))) (node (node (lf 13624500363) (lf 7852204085) (lf 14430036119) (lf 3277107)) (node (lf 5838659603) (lf 139101174472885) (lf 106390194929471084095537232) (lf 3506539)) (node (lf 10847144907794660253702) (lf 15638143177) (lf 68727060930605) (lf 105565599039546)) (node (lf 26941189349415) (lf 114912858316945) (lf 1990871) (lf 26941189349415))) (node (node (lf 9731956875) (lf 1396149972701069334) (lf 12765570287955625001034) (lf 3408193)) (node (lf 12550643867) (lf 35738222010417) (lf 15705358563) (lf 3539315)) (node (lf 11879653543) (lf 129207314768011) (lf 1974385) (lf 131954281152576)) (node (lf 35737416622125) (lf 8855446076609772716176) (lf 139104597278908) (lf 35737416622125)))) (node (node (node (lf 9597689991) (lf 106114751766673) (lf 1744981) (lf 3449251)) (node (lf 44533509529617) (lf 103916399648923) (lf 123709890978005) (lf 3424599)) (node (lf 990895282651873428) (lf 47834058006599) (lf 132506789404873) (lf 102264245534736)) (node (lf 96218878664843) (lf 1695823) (lf 64329148555347) (lf 123159932829786))) (node (node (lf 2885804043) (lf 7717937171) (lf 48934106587159) (lf 3309861)) (node (lf 12013723795) (lf 68723839311901) (lf 9298167940976811344076) (lf 3359079)) (node (lf 6510092321) (lf 1646665) (lf 130307900137643) (lf 119857237147676)) (node (lf 7315267629) (lf 62127843434573) (lf 68727329415221) (lf 131957099724906))) (node (node (lf 112709673787531) (lf 16443154611) (lf 5973401685) (lf 3473719)) (node (lf 117657878806662) (lf 139100905971869) (lf 106390194929469984315408416) (lf 3309933)) (node (lf 127005338427527) (lf 58829979639883) (lf 139104396091627) (lf 123157785346106)) (node (lf 11142112670088899641358) (lf 132506252353743) (lf 70926889558077) (lf 11142112670088899641358))) (node (node (lf 113809185431687) (lf 4362543145) (lf 121510733439179) (lf 3547567)) (node (lf 12550627475) (lf 96718788228421268288241712) (lf 57731273252903) (lf 3252619)) (node (lf 11879653513) (lf 1679437) (lf 70926084153393) (lf 117661569302606)) (node (lf 35737416622097) (lf 63227623530515) (lf 1056831) (lf 35737416622097))))) (node (node (node (node (lf 1204359) (lf 62126769446953) (lf 12470404365078758055954) (lf 8658067521)) (node (lf 13892706443) (lf 12416614568) (lf 120960977617050) (lf 3162439)) (node (lf 120409073868947) (lf 106115490054320) (lf 15638257891) (lf 3391869)) (node (lf 1400875) (lf 7315529805) (lf 13577380161131920359472) (lf 131955220676686))) (node (node (lf 13355835527) (lf 132503030800529) (lf 7852499029) (lf 3522823)) (node (lf 936828446616682632) (lf 103366643761306) (lf 121510733455517) (lf 3391835)) (node (lf 1261710) (lf 12027736546106405347334) (lf 131957033337000) (lf 123154966773776)) (node (lf 129204361715851) (lf 12322848423038629232654) (lf 1666395641519685682) (lf 126458870415456))) (node (node (lf 9597722763) (lf 102266662445202) (lf 12617996333166656798742) (lf 3457325)) (node (lf 1946329107) (lf 139101174472891) (lf 6510338135) (lf 3539303)) (node (lf 1482925) (lf 7047159881) (lf 1062978719843958954) (lf 1277980)) (node (lf 15906218155) (lf 53331750412305) (lf 134706483601589) (lf 138554572243056))) (node (node (lf 43431850270731) (lf 16443220149) (lf 6510288969) (lf 3440955)) (node (lf 32437539397651) (lf 4362592315) (lf 15101264080) (lf 3457393)) (node (lf 1384489) (lf 12175328519691929477130) (lf 139104396091597) (lf 138550948364346)) (node (lf 96218744414351) (lf 132505178579089) (lf 14020102025498824769596) (lf 96218744414351)))) (node (node (node (lf 1543626759) (lf 132503030849709) (lf 120410819158163) (lf 3162371)) (node (lf 113811198697607) (lf 33539064422427) (lf 53332555817045) (lf 3408207)) (node (lf 51129505521691) (lf 630857) (lf 15503777959) (lf 3408255)) (node (lf 32438747488267) (lf 14832738507) (lf 132506789224625) (lf 119861129461846))) (node (node (lf 7305658333200028598407) (lf 8855234388183685070992) (lf 14832836821) (lf 3522833)) (node (lf 1204243) (lf 35738222026797) (lf 139103322218709) (lf 3408225)) (node (lf 4362346525) (lf 127007083520135) (lf 58830516477995) (lf 1179664)) (node (lf 1053937981860438154) (lf 114363102478534) (lf 16443662515) (lf 1835104))) (node (node (lf 13624270987) (lf 4094074931) (lf 14564384967) (lf 3457327)) (node (lf 116560313360530) (lf 139100906021037) (lf 6376054863) (lf 3391851)) (node (lf 3154436103) (lf 14564335817) (lf 62129722712141) (lf 123156980039726)) (node (lf 12684992653) (lf 62128917192721) (lf 134706416484532) (lf 12684992653))) (node (node (lf 43433863536651) (lf 1396149973103820838) (lf 119311374647496) (lf 3277117)) (node (lf 10404368996933625331722) (lf 4228341807) (lf 194621209362531) (lf 3424627)) (node (lf 3825606697) (lf 129207314800843) (lf 1080994218401956012) (lf 123158187999296)) (node (lf 96768768655502) (lf 132506252353681) (lf 139104127525053) (lf 96768768655502)))) (node (node (node (lf 4764917767) (lf 106114751783057) (lf 981902380739747986) (lf 3293443)) (node (lf 26940249612303) (lf 11584834534455803985946) (lf 68725718605853) (lf 3539279)) (node (lf 103914386186381) (lf 1745101) (lf 62129454243881) (lf 3539327)) (node (lf 10994736874783114616842) (lf 14027432077) (lf 132506722107568) (lf 131955757547606))) (node (node (lf 109962438246537) (lf 63225475784723) (lf 14832803989) (lf 3178789)) (node (lf 10134659219) (lf 68723570860061) (lf 139103322218653) (lf 3162467)) (node (lf 53330676293661) (lf 963883583378350214) (lf 1630361895557480490) (lf 105563585773596)) (node (lf 4094009387) (lf 113813011087502) (lf 1099011914909499570) (lf 133056342933606))) (node (node (lf 15944059559947) (lf 7852236853) (lf 972895731106496662) (lf 3359031)) (node (lf 5838659591) (lf 106115557073053) (lf 106390194929471084095537184) (lf 3539307)) (node (lf 96218610196615) (lf 14564270217) (lf 13429734148749316948012) (lf 113262180548666)) (node (lf 25841409253391) (lf 123709085573321) (lf 1892567) (lf 25841409253391))) (node (node (lf 113809185431691) (lf 1515577) (lf 12765570287955625000986) (lf 3473729)) (node (lf 14698127515) (lf 35738222010401) (lf 16242229475) (lf 3277173)) (node (lf 12416524455) (lf 981897982156300426) (lf 62129722695729) (lf 133053792796736)) (node (lf 26941189365777) (lf 1728595) (lf 139104060407996) (lf 26941189365777)))) (node (node (node (lf 10134560903) (lf 132504104607917) (lf 7852433491) (lf 3482023)) (node (lf 82209907356971112272592904) (lf 103916399583387) (lf 123709890977997) (lf 3473751)) (node (lf 990895282651873420) (lf 56630687948871) (lf 132506789404841) (lf 105562780467216)) (node (lf 129204361732267) (lf 43435743043599) (lf 64329148555315) (lf 126458467762266))) (node (node (lf 5033287691) (lf 11289920815357093109778) (lf 48934106488855) (lf 3326245)) (node (lf 14161207443) (lf 95509714816837451367415836) (lf 8265136760400524181660) (lf 3408231)) (node (lf 434221) (lf 5436416071) (lf 129207851638955) (lf 123155772080156)) (node (lf 7315365933) (lf 44535523155985) (lf 1675403390463148084) (lf 1917034))) (node (node (lf 918828891648401546) (lf 12685090997) (lf 53332287348809) (lf 3506487)) (node (lf 5972959255) (lf 139100905906333) (lf 123709890961617) (lf 3342701)) (node (lf 95668787273862) (lf 50033081278475) (lf 132507057873101) (lf 126456320278586)) (node (lf 11142112669538808283150) (lf 123709085573265) (lf 68727329366109) (lf 11142112669538808283150))) (node (node (lf 11745239183) (lf 532537) (lf 121510733439131) (lf 3178821)) (node (lf 14698111123) (lf 96718788228421268288241696) (lf 1612345848116297798) (lf 3449251)) (node (lf 15637815465) (lf 5436448843) (lf 62129454063665) (lf 119860592590926)) (node (lf 62126769446959) (lf 63228026216531) (lf 778303) (lf 62126769446959))))) (node (node (node (node (lf 1204363) (lf 62126769446929) (lf 120410953392339) (lf 8657969249)) (node (lf 113811198697611) (lf 12886417576) (lf 120960977551514) (lf 3162443)) (node (lf 120409073868939) (lf 12953551032) (lf 15638257831) (lf 3416479)) (node (lf 32438747504683) (lf 5436448781) (lf 132507057856721) (lf 133054732320846))) (node (node (lf 11208417415) (lf 132504104607889) (lf 14564368595) (lf 3162383)) (node (lf 936845489248256140) (lf 102816283967642) (lf 139103053766861) (lf 3490139)) (node (lf 1228942) (lf 118211393167559) (lf 1925227) (lf 126453501706256)) (node (lf 129205167022219) (lf 114912858300615) (lf 1666395090623021106) (lf 128657893703776))) (node (node (lf 10403029131) (lf 133053390684339) (lf 12617996332616565440534) (lf 3359023)) (node (lf 3557007381) (lf 103916399665309) (lf 6510338127) (lf 3309929)) (node (lf 12081004712) (lf 14027399367) (lf 129207784521898) (lf 138548935098396)) (node (lf 12685025453) (lf 62127843434513) (lf 139104664330421) (lf 1982578))) (node (node (lf 25839664226311) (lf 3825623079) (lf 123709622509781) (lf 3473723)) (node (lf 50031738724379) (lf 532543) (lf 1859683) (lf 3482023)) (node (lf 3288670247) (lf 120410416455883) (lf 139104396091565) (lf 113262583201856)) (node (lf 792729753094504590) (lf 132506252353737) (lf 14020102025498287898684) (lf 792729753094504590)))) (node (node (node (lf 2617368583) (lf 106114751783081) (lf 133605361377491) (lf 3187075)) (node (lf 13892968591) (lf 32439015923739) (lf 53332555817037) (lf 3440975)) (node (lf 51131384602653) (lf 178126521466952) (lf 1044962122311188646) (lf 3441023)) (node (lf 58827831894059) (lf 15906480331) (lf 132506990739664) (lf 123159664394326))) (node (node (lf 1140924423) (lf 1466419) (lf 16443449557) (lf 3162395)) (node (lf 3422740499) (lf 35738222026781) (lf 123709890928797) (lf 3440993)) (node (lf 6509830173) (lf 127008023109831) (lf 1630362445917470794) (lf 138548129792016)) (node (lf 1053944578930204810) (lf 936862535504150670) (lf 134706483716307) (lf 138553498501216))) (node (node (lf 11476885643) (lf 7852171315) (lf 14430134471) (lf 3506479)) (node (lf 1237015) (lf 139100906021021) (lf 1843297) (lf 3441003)) (node (lf 6912598055) (lf 15638077641) (lf 68726792478765) (lf 131953073193006)) (node (lf 15906349229) (lf 123709085573325) (lf 138554908508340) (lf 15906349229))) (node (node (lf 43433863536647) (lf 1396149973103820822) (lf 1794139) (lf 3350935)) (node (lf 10537361555) (lf 516143) (lf 194621209395299) (lf 3473779)) (node (lf 7046832169) (lf 120410416439435) (lf 1135037413930401964) (lf 126456722931776)) (node (lf 96218677297294) (lf 8265082710607389065360) (lf 139104597410012) (lf 96218677297294)))) (node (node (node (lf 4765048839) (lf 132504104607919) (lf 1089988771796639890) (lf 3326211)) (node (lf 44532435656719) (lf 11584834533905444192282) (lf 68725987057693) (lf 3342675)) (node (lf 846763051944411276) (lf 14228750536) (lf 1621353597059530792) (lf 85771570872336)) (node (lf 10994736881380184383498) (lf 15906611405) (lf 1085497268139327664) (lf 133055269191766))) (node (node (lf 1138699) (lf 3959840787) (lf 1761367) (lf 3227941)) (node (lf 12013707411) (lf 35738221977629) (lf 139103053717661) (lf 3309923)) (node (lf 4362346513) (lf 1035941177416278150) (lf 130307900334283) (lf 113260167282716)) (node (lf 7315234859) (lf 1712209) (lf 2007157) (lf 1884262))) (node (node (lf 24740957921293) (lf 12416622771) (lf 1777753) (lf 3408183)) (node (lf 14429642899) (lf 139101174472877) (lf 106390194929471084095471648) (lf 3178861)) (node (lf 127005338443943) (lf 1663051) (lf 13429788191944845393964) (lf 117660227125306)) (node (lf 11142112670088899674150) (lf 132505178595529) (lf 16242229462) (lf 11142112670088899674150))) (node (node (lf 9731956871) (lf 4362543157) (lf 12765570287955624935450) (lf 3506497)) (node (lf 102814874558611) (lf 35738221944865) (lf 16242262243) (lf 3309941)) (node (lf 15637749927) (lf 1053955576194228362) (lf 62129722499121) (lf 1572928)) (node (lf 35737416622121) (lf 50033618231379) (lf 1139544861982818492) (lf 35737416622121)))) (node (node (node (lf 13355786375) (lf 132503030833297) (lf 6241853525) (lf 3514795)) (node (lf 82209907429036952849072136) (lf 846779546229620890) (lf 139103322218715) (lf 3490135)) (node (lf 990895282651824268) (lf 47834057990151) (lf 132506789159081) (lf 113259361976336)) (node (lf 129205167038635) (lf 12322848423588720623686) (lf 64329148424243) (lf 131956025983066))) (node (node (lf 2885902347) (lf 102816485367955) (lf 47834326425623) (lf 3162407)) (node (lf 12013756563) (lf 106115557187765) (lf 9298154428528259072156) (lf 3424615)) (node (lf 160532187676712) (lf 7047028807) (lf 129758144512202) (lf 126454307012636)) (node (lf 90673421238059478307651596) (lf 53331750412361) (lf 1675407238955171892) (lf 138554169589866))) (node (node (lf 918828892453707914) (lf 12416622741) (lf 6510288983) (lf 3522871)) (node (lf 5973155873) (lf 7084401006900703232156) (lf 123709823844560) (lf 3285391)) (node (lf 126455515512999) (lf 58829174300683) (lf 132507057873069) (lf 128655343566906)) (node (lf 97318524510375) (lf 132505178595473) (lf 68727329235005) (lf 97318524510375))) (node (node (lf 13892722831) (lf 466985) (lf 121510733373595) (lf 3227973)) (node (lf 12550627467) (lf 96718788228421268288176160) (lf 1612345848116297766) (lf 3187075)) (node (lf 12416524425) (lf 6241755211) (lf 13577380161132188991568) (lf 123159127523406)) (node (lf 62125695688721) (lf 50033618214931) (lf 210015311609918) (lf 62125695688721))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f2e39281ff0e99 0x1f360ff82070e91 0x1f3438c81fd0e39 0xf0c263839e8e33) (w 0x1f3e1a683168f9b 0x1f461da83470761 0x192a35dc70b0d75 0x1c2c33847d38dfa)) (q (w 0x1f5e1e983b08fab 0xc0233cc6210cf1 0x1c2c32347d9840e 0x188c38485fe8c8f) (w 0x1f7638586aa8fb7 0x17fc355870b0e11 0x19823f0c4d90fbf 0x1f8e35586618e16))) (q (q (w 0x140c360c61d0d81 0x1f9e1b684828fcb 0xecc3f4c38b0f9d 0x1fb638586e08fd7) (w 0xf6418b47ef8e12 0x1bec36c43d987a6 0x1fc618785570cfe 0x7ba315c6b30c55)) (q (w 0x53c0eb47f38346 0x1fde32386e08feb 0x7f418047f983ae 0x1c4e38985fe8ff7) (w 0x1ff609380b90249 0x7623f5c7eb0769 0x90c00447ff831e 0x200e15882fa9003)))) (q (q (q (w 0x912402c2610b9d 0x1984338480784ae 0x202e2ad858e9013 0x1fa2406c2d90239) (w 0x121427084e3084e 0x156c29f480f890e 0x204e10b830a9023 0x1ab638287070d59)) (q (w 0xa8a40ac3db09c9 0x23c0924817859e 0x206e04180089033 0xbfa311c6230e05) (w 0x1acc358481d85ca 0x135c40fc6770d63 0x208e37386909043 0x1a4a412c3e709c9))) (q (q (w 0x209e32786938d66 0x1a8a30dc61b0cb1 0x19a2351c6ab0e16 0x1c1c33148298c3e) (w 0x20a641486a69057 0x22410c82105fd 0x1a0a416c0ef01e2 0x20be31e830f0c32)) (q (w 0x12b4418c3d5062d 0x20ce27084e50962 0x20c241ac32f0759 0x1c3c2ff4837893a) (w 0x12c425683168e1f 0x20ee0e583089073 0x1e3241ec2d70bea 0x203a41fc4cb099a))))) (q (q (q (q (w 0x18743264841893e 0x211604280089087 0x211e3bf808f0e99 0xed2424c27504e1) (w 0xf3c18b484b88a6 0x213e0808008909b 0x1c2c32a485181fa 0x214e13886558ce2)) (q (w 0x1a6a30fc61f0cb9 0x1b9c388469b8dfa 0x76c326c5ff0c9a 0x1946310865090ab) (w 0x7aa42bc69b0d1d 0x824184419b8336 0xc5a42dc2d710b3 0x1c1c382485d894e))) (q (q (w 0x217e04781288e0b 0xafc430c20f028d 0x2196042812490c7 0x8240a3486781fe) (w 0x21ae04781ea90d3 0x18e411e86130ca5 0x184e33e830e847b 0x186609f86190c79)) (q (w 0x94618782510d06 0xa8a31ec0830249 0x40c0944653858a 0x214041874a90db) (w 0x3fc07d80088e97 0x21c6041812890df 0x21143b3487381fe 0x23c1778748908b)))) (q (q (q (w 0x1db243ac2e70ece 0x20ac32b487785ce 0x21ee139829310f3 0x1a2a26dc6ad09b5) (w 0x13c42a046238c46 0x21f607e81228d5b 0x1aac345c70b0d15 0x1a9243fc3a30e17)) (q (w 0x220e34c88818e0e 0x1dda442c6050eed 0x180c3d648878c12 0x222e30387ac9113) (w 0x22363bb860b0f59 0x138a32cc7d30cb1 0x23c1e783b1071a 0x223e10e83088fa7))) (q (q (w 0xe3418b489185ae 0x120a449c4e3075a 0xabc3a3489586de 0x1f5438448978562) (w 0x1cfa3eac5ff05fe 0x1dd244cc75d055e 0x1efa44dc76b07fa 0x1e9a44ec7410576)) (q (w 0xd3c291489f89d2 0x1f0a450c5930b22 0xd4c2ca488b9116 0x187437248a3869a) (w 0x1ebc24a879a8c3b 0xe4c2b846e58e7a 0xa140bc8308914b 0xeca453c2610506)))))) (q (q (q (q (q (w 0x13143d648a98666 0xa1c0a182829157 0x5040a282848507 0x22b60fd8300850f) (w 0x1994457c6fd0dd9 0xed41c583789163 0x1b2a45ac3b31167 0xe4c2b746cb8fda)) (q (w 0x6043f6c5950b22 0x12241c68376916f 0x36c09448b9890a 0xcc401648bb8096) (w 0x22f60a7879c805b 0xed245fc7070cad 0x97417048c18662 0x160c36585329187))) (q (q (w 0x231606b80088d97 0xedc1d948c781b2 0x1e542e987c09193 0x17542e987b49197) (w 0x2e406c884e8f6b 0xa8a427c127024a 0x21ba466c25704ba 0x233e093812501b2)) (q (w 0x2443ec0d710f9 0x213c042808b11a3 0x131c3c487990f42 0x213e45587ad0986) (w 0x9b2455c0cf024d 0x772469c1dd0cb2 0x70c0d646598cb2 0x183246ac2a3054e)))) (q (q (q (w 0x431a88d78dfe 0x6240c888d9827e 0x236e05d81228323 0x22e246ec7070dd5) (w 0x35c09148df8822 0x238e067812291c3 0x1e64472c5d50f6d 0x23a60c781dc91cf)) (q (w 0x1e62475c5990bad 0x174c3cc48ed8baa 0x183400048ef8f8e 0xd1c19c460d8c1e) (w 0xc00380da8c1f 0x23ce07a812491e3 0x1b8a47ac82b0d79 0x23c409446e38e0a))) (q (q (w 0xac286816291ef 0x23ee01483b291f3 0x2247ec10111ed 0x183c1d848ff81fa) (w 0x7040d7460f876a 0x240e01381269203 0x1c1c32449058012 0x7b2484c663120f)) (q (w 0x1302480c1ef1202 0xd4401a490b8852 0x1d42016c15f005a 0x121201ac763031e) (w 0xcc445a415f8206 0x24361eb8316916b 0x48a310c6210cd5 0x33c094466b817a))))) (q (q (q (q (w 0x24460148126921f 0x140a489c08b076a 0x22c0934915829e 0x13c0288546922f) (w 0x246e1b683b49233 0x16442c9834f07dd 0x12c0268546923b 0x24862ad8540923f)) (q (w 0x17ca491c1a303d5 0x9b2492c5b70552 0x156c2f7492790f2 0x24ae04480089253) (w 0x24b6027804b0249 0x120c42ec4a310b9 0x4142088488925f 0x24ce01480089263))) (q (q (w 0x9ba49ac42f0b99 0x1baa49bc2fd0caa 0x41424246eb920e 0xc9c42e88949273) (w 0xc9e1b783b5089e 0x17ba227c6e70da1 0x7aa368c5f504ca 0x7aa44ac1c3038e)) (q (w 0x9c0b1493b82e6 0x24f60f581ef02e6 0x24fe480804f03dd 0x17d42f782650b99) (w 0x250e11c82929283 0x1b324a2c18f0a65 0x252632b89478e0e 0x252e09484510911)))) (q (q (q (w 0x9124a6c40b0905 0xf5c1d9494f84b2 0x254e2c5856c92a3 0x1b3e37686fd0d9d) (w 0xa42376c3550305 0x146c2c749558c42 0x1fde3fb81d892af 0x1b324acc1490a1d)) (q (w 0x40c15346cd920e 0x256e21985f4920f 0x1a1a4aec51109f9 0x126c41b46878dfe) (w 0x257e1b68488906f 0x1f624b0c3550155 0x17ca3ecc5fd0bf2 0x7ec3954963858a))) (q (q (w 0x1d3e0e881fd0e9e 0x4a24b2c54b0bcd 0x12224b3c08b004e 0x152c2c14969881e) (w 0x1afe37e86be92d7 0x120a37ec49d062d 0xad439a496d893a 0x25c6216831692df)) (q (w 0x21124b9c08f0761 0x1212422c7670116 0x5f42914975871a 0xc5a4bbc58f0b26) (w 0xc5a4bcc46708d2 0x22fc352497b8692 0x22fe4bc84e48d4b 0x1bf24bec50f0bad))))))) (q (q (q (q (q (q (w 0x13a43b8497f8936 0x6940f749818ede 0x261622785329307 0x21324c3c3a90249) (w 0x73c41d484d87aa 0x23c1da483b914a 0x26260f8830a914b 0xc2c4c5c25d0611)) (q (w 0x50c0a2822d131b 0x88401980a4931f 0x19f24c8c073014e 0x19f6187800111ae) (w 0x201c1228259060d 0x8c411b88d8900f 0x17ac13285ce91af 0x1e2426587a08b9f))) (q (q (w 0x26560bc82849327 0xc5a4cbc309060e 0x1cc092499987ce 0x13941c884e09337) (w 0xc4418a846d133b 0x1df4264877a933f 0x2e4093483f907e 0x20be417813e9343)) (q (w 0x268e18581c7060d 0x2696271834d09c1 0x17ba4d3c2a90be9 0xd3c27249a9885e) (w 0x17ac13282e29357 0xc601883168bd7 0xcd24d6c0bd01b5 0xdb41d649af8692)))) (q (q (q (w 0x26ce24f85f29363 0x195613786550601 0x122211ec23d027d 0xf8c271497592ea) (w 0x26de3ef84d4936b 0x11cc4dcc8810e19 0x175427a49bb8bfe 0x1a9413749bd8ba6)) (q (w 0xbac1fe823908ea 0xd641ae867c8d4b 0x120c0288376937f 0xaec17e49c1890a) (w 0xe5c2b749c38c0a 0x271e08182a2938b 0x40c244853d054d 0x272e11185909393))) (q (q (w 0xf0c1d0870b09a5 0x273e2a5852e939b 0xffe1ff83f70cf9 0x27124ccc3e11331) (w 0x27462ca858f0396 0x274e12d82650541 0x2ac053801b0065 0x275624884768037)) (q (w 0xec249dc93b03dd 0x14fa4ebc0510092 0x276e1b489d98ac2 0x9bc30fc61f0d3d) (w 0x277e16c830693bb 0x26da386c70d0bfd 0x12444db49e1892e 0x1a0e341830e93c7))))) (q (q (q (q (w 0x134a4f2c0850251 0x1a7a384c7090fba 0x188438a469f8d66 0x236a3eec5ff052e) (w 0x19ec32f49e7817e 0x17fc13787150cbf 0x27ae09d89b693d3 0x27b61d880250759)) (q (w 0xc2a4f7c2b50525 0x60418549f184ea 0x27d6111859513e7 0x1b9c388c7110bfd) (w 0x27e61db84e293ef 0xce24fdc65f04e5 0x135a4fec3ad13da 0xe4c26f46a38d46))) (q (q (w 0x1fbc2ff49ff872e 0x1abc34d84428fdf 0x19fe33f830e8d5f 0x198e33187070e19) (w 0xd5c2a14707852a 0xda44fe4a01830a 0x281618b884d1407 0xc3a4b6c36b12d9)) (q (w 0x1c242ff430f8d02 0xe8438584d68d03 0x1c2e43f84d88e13 0x1222353c6b30d4d) (w 0x128c2f7487f820e 0x14fc0298374940f 0x198c1494a098a82 0x282e25685ee8cc7)))) (q (q (q (w 0x1f7c26b4a0d8b82 0x1a464fb8690941f 0x26e62ff89b908e9 0x27de271842d09c9) (w 0xa8a508c49b0fcd 0x17ba509c0f30586 0xc741cf4a159072 0x1f3618e87cc942f)) (q (w 0x28660918049024d 0xc0250dc0910251 0x10cc2e74a1d84fa 0x260e04189828b9f) (w 0x200a4eac4c313a9 0x21447e480385ca 0x273630389cc91fb 0x278a43dc2eb10f5))) (q (q (w 0x185400049e38986 0x185e30b80008c2b 0x62000c6110001 0x18d409f40198c4a) (w 0x189631b813e8c23 0x4fa31ac639027d 0x19140df413f8c76 0x17fe38a85fe837f)) (q (w 0x18ca0dfc6e7037d 0x19ec31646338d66 0x6633d80188c5b 0x1a1231bc6ff0d69) (w 0x1bfc31346398dfe 0x18be37f862e8c4f 0x231dc6ff0c7d 0x1bec31240018e02)))))) (q (q (q (q (q (w 0x18fe37d867e8c4b 0x185231ac6df0c69 0x1aa418746158d52 0x185e3378616861f) (w 0x200a322c39312a5 0x131c4e6466f8c0a 0x19fe30189e28cf7 0x1382342c4c90d49)) (q (w 0xeb2352c429084e 0xd6c50b46a98632 0x1ad6440868c8d67 0x72c0a085230b29) (w 0x39c4f746df8ade 0x1bee15782fc8dcf 0x26ea37fc8810e19 0x8406d470186b6))) (q (q (w 0x6b238ac1250246 0x30446a4803809e 0x1f6c3384953800e 0x27363f785829377) (w 0x25da4f1c36713f9 0x1341bc49ef8aca 0x287e1d983ad142f 0x163c2ca81cb0add)) (q (w 0x288e0e7856c9443 0x282e5058a258be6 0x19f2513c0f30545 0xc22514c31f0636) (w 0x1fbc2bf4a2b85aa 0x1fbe4dd83008aff 0x332516c0bd0829 0x46408e80b504c6)))) (q (q (q (w 0x185c35c42638246 0x1a4634883a0945f 0x6b2518c4b31369 0x140844a338096) (w 0x28de0c5882e946b 0x273251cc6ff08ed 0xe2c24149cd8a96 0x7c415483089477)) (q (w 0x28fe35a8472947b 0x922520c275060d 0x290e15282a101f6 0x164a374c6a70dd1) (w 0x7c44f84a458a92 0xc19c83b2948f 0x11d2524c379009a 0x167e2f286e70b3e))) (q (q (w 0x151c373c1c50ae1 0xc12526c53f1497 0x29460f88a4f84ea 0x22529c0d10885) (w 0xc6c4df4a558046 0xc3c3634a57863e 0x29662ad8a088d8f 0x15562aa830f0db5)) (q (w 0x28bc27546db837a 0x14bc227869c94b7 0xd6c18e84e90882 0x1dc093469d87fa) (w 0x275c4f6800894bb 0x18445549ed8902 0x154c2a8882e9157 0x20be07188e28aa7))))) (q (q (q (q (w 0x297e10e82c10611 0x2932512ca250bdd 0xac43ea4a4d86da 0x1254073859e94c3) (w 0x298e13285f48b3f 0x1a02532c38d0a7d 0x12e418b46818786 0x29a62fa8a67896e)) (q (w 0x26a2535c6190db9 0x29b64a089a9885a 0xc22537c13b05f9 0x13ac2d14a71844e) (w 0xd2c1a3858e94e7 0x164c1a7859094eb 0x29e6113859494ef 0xe7a53dc4f10a7d))) (q (q (w 0x185a53ec38306fe 0xe8c1cf803d001a 0x29fe11081468c2f 0x14fa540c6b709d5) (w 0xd92541c55d06d6 0xd961d1839f007a 0x2a161c4837f0a5d 0x1352543c6190d91)) (q (w 0x4bc398481f903e 0x2a2608181228e63 0xa92545c373090d 0x1abc26a4a8d858a) (w 0x2a3e1db858e8d5f 0xa94548c2590491 0x202a54ac2a71527 0x9ba54bc34d06a6)))) (q (q (q (w 0xa9254cc65f045e 0x19c418040f981f2 0x121c06084169537 0x2a7e4cc84e2953b) (w 0x2a862c7835309c9 0x254a551c31d0881 0x70440149538186 0x2a9615083090546)) (q (w 0x2a9e160819f0549 0x2aa654f846709c1 0x2882555c4f51411 0x2092556c3110a36) (w 0x15944a04aaf952e 0x2ace1bb84869563 0x270420b80070182 0x12a42528316956b))) (q (q (w 0x151c1cb86e6894b 0x19040ca44a98a7e 0x1a1c30941958c4a 0x1b1c28b436586ca) (w 0x10b41c887ce8c83 0x1f3e2ae858e8dcf 0xbf254eca9d0905 0xac440e4ab78562)) (q (w 0x27661b589d8903b 0x168638788af0b41 0x2ae654e87e909c5 0x202a55dc1c10451) (w 0xff45514abd9332 0x1f3e4cc87ce9547 0x2ab255fc21f0b2d 0x73c2f94ac1869a)))))))) (q (q (q (q (q (q (q (w 0xe5c1c784829587 0x11ae18a846a958b 0x17c2563c391062d 0x18dc3084ac98ace) (w 0x1aa61ab86a89597 0x4922cfc2b50b3d 0x2b3e0718acd80fe 0x2b461d6834913f9)) (q (w 0x2a72569c4270fcd 0x7140d4436786ce 0x184c343836295ab 0x1a1e2b185f086c7) (w 0x2b5e219842b0fcd 0xd9a529c45f14a5 0x8cc2d14ad9862a 0x541924adb8b76))) (q (q (w 0x250200ac4430882 0x2b4a192c3170ac2 0x3044f64ad3885a 0x1f9e1b687e7090e) (w 0x18624f6c3130979 0x57256ec201040a 0x1bdc2de4adf8046 0xe344b846f7861e)) (q (w 0x95421086f692e3 0x2b861b883b084ab 0x9562f382550bc1 0x163a3ebc3690fad) (w 0xf444864ae3871e 0x280e1888a02921b 0x156c54b89a9062d 0x20d450b83b295cb)))) (q (q (q (w 0xc44235432f865e 0x285e028812488d7 0xe3c36f4ae7876a 0x2b8e5718a208dbf) (w 0x272a36fc6df12ed 0x90c1534ae98a3a 0x2bb6206848495d7 0x1bc2577c1930a69)) (q (w 0x1fc1d946f18d3e 0x2ac618a8ab095e3 0x288a0b9c17302b9 0x288e2f985ef0726) (w 0x15b24f7c9ef062d 0xcac1d94af3862a 0x2bde1fe844295eb 0xa8a57cc3fd0881))) (q (q (w 0x220c2234afb9002 0x20a414a4afd88e6 0xd9e24e83669053 0xc9257fc83909c5) (w 0xd2450f43259072 0xd2454b8a1e9603 0x127c2714b038622 0x2c1e41c84e0960b)) (q (w 0x28fe1ad8a3f0d65 0x17c2584c5c30be5 0x1a4c3694b0b8b86 0xc5c1cb858e961b) (w 0x2c4621389c0961f 0x17c2589c261060d 0x9842f84b158396 0x2c6603f8126962f))))) (q (q (q (q (w 0x2c6e1a9817d0a49 0x150a58ec0e708e9 0x108c1284b1f834a 0x4440b681b9070e) (w 0x6140ec41b98226 0xe1e0d182a684a3 0xde2211c21503d9 0x179a1e9c3b507a6)) (q (w 0x15442f34b21856a 0x69c15344998932 0x7cc0fb86108aa3 0x12cc25783169647) (w 0x7cc0fb813e964b 0x2ca60818488964f 0x2cae1528259054d 0x5ca596c4ad0be9))) (q (q (w 0x7a20b9c02303c6 0x1e40f641e3842e 0x141c2c681ec80f3 0x2cbe04383b48a0f) (w 0x2cc649d816303dd 0x1bf2599c2590be5 0x30424146fd885a 0x8640f64b35890e)) (q (w 0x2ce60798124966f 0x2cee21684270909 0x28b259ec08f0765 0x16d42eb4a2d884e) (w 0x22cc59e4b3f89e6 0x2d064d2846c9167 0x11b25a1c2410541 0xe3c1ba4b45885e)))) (q (q (q (w 0x138a5a3c5470a82 0x86c5154b4987ba 0x2d2e12182a29457 0xec41d9838d12f5) (w 0x2d36168830692f7 0x2d3e014845301b5 0x13c653d84f11495 0xa82525c15703d1)) (q (w 0x164a53dc2a5017e 0x73402e4b51838e 0x7ba0e6c1190236 0x21742424b538292) (w 0xf3426d896496ab 0x2d5e1eb83ac89b7 0x160a5acc5490a61 0x840044b5b8a92))) (q (q (w 0x8344504b5d8176 0x19440ec4b5f8282 0x25ac0c787f696c3 0x2d8e4e787ae8fef) (w 0x24da5b2c38b07dd 0xabc2fe85f904fa 0x195613e8654926f 0x225b3c8530601)) (q (w 0x2ec0044b6981b2 0x121c2148ac696d7 0x5040d74ac78912 0x13c4808b3102c6) (w 0x214c17e4b6d9662 0x2dbe0d08a9490a7 0x19562fe85f90ca9 0x17f42fc827d10a5)))))) (q (q (q (q (q (w 0x2d9e13e8b6690a7 0x49a573c08515cd 0x4dc3ec4b7181b2 0x249e493829296e7) (w 0xc1a484c9090521 0x2dde1168b7582f2 0x2b562a38ad50a7d 0x16925bcc1010249)) (q (w 0x7fc38d48b19162 0x2df611c85a496f7 0x16921f9c39107e5 0x19440eb45a591ba) (w 0x2e0611c826c96ff 0x1af25c1c1fd1439 0x73c2b84b85928e 0x242648481dc970f))) (q (q (w 0x2e2607a84ab090d 0x8bc3238251054d 0x17e45c186550ce2 0x121a128c1fd0bfa) (w 0x191e43f84170852 0x1e9232ac429082d 0xcac4a8487f829e 0x28841a583b28657)) (q (w 0xacc148495187ae 0x22a2159c2eb0462 0x25c42714a218116 0x13944fb897a9717) (w 0x2e3e1ee8b49171b 0x13243d04b9180fe 0x27dc4cf84be9727 0x4925cbc4e3172b)))) (q (q (q (w 0x8e449b4b998116 0x2e6e1a58338926f 0x4925cec8f1024d 0x15c46c4b9f81e2) (w 0x12c42b6405580aa 0x17c42f982a1038a 0x15041c785469743 0x2e9618e83a29747)) (q (w 0x7725d3c3c70b09 0x53c42a464d8c9a 0xdac24e848690ab 0x2ea624b84d4893b) (w 0xe825d5c55f0a81 0x40c1524bad8786 0x15045c382a4975f 0x25542ff4b879746))) (q (q (w 0x11da5d8c2b112ab 0x17f42fd84930d46 0x190e30a86428d47 0x49a434c20f10d1) (w 0x12452a4bb38112 0x51a52ac1eb03d2 0xd6c3514bb58582 0x2ee607f82a4976f)) (q (w 0x2eee1528a7b14a9 0x2ef623e84290831 0x17d42f884330b99 0xd6c1e286a2977f) (w 0x2f06041892a8d47 0x49c48b808f02c1 0x2f0e07f800882c3 0x1c225e2c0c30911))))) (q (q (q (q (w 0x17f42fd83c506b6 0x1dbc18e87688e13 0x2f2612e82a0978f 0x2f2e0bc817503d1) (w 0x10525e6c2cd1485 0x256c2e64bcf8852 0x2b0e56185ee92b7 0x1e2c3df84930e11)) (q (w 0x2d7a5e8c7a30e8e 0x22541524bd38ace 0x95c5e44bd58332 0x5e40ba81e69793) (w 0x172e4ad85ca97af 0x256e1e283cd0f09 0x2f6624884930e8d 0x16525edc86f0eb5))) (q (q (w 0xf143854bdd9332 0x1d4a385c5fd0bf6 0x1cca5efc2e705d6 0xe825f0c75b0926) (w 0x156c2c84be38d16 0x2240ba816297cb 0xa125f3c1eb03d2 0xbac3b1498b9316)) (q (w 0x2fae027893c97d3 0x85c2928b1b1355 0x604142825d0612 0x2fb607788e09357) (w 0x13c0d74bef9782 0x23825f8c12517ae 0xf0c5db48e181f6 0x3640448128976f)))) (q (q (q (w 0x1a2c4df83a097e7 0x2fd617387708d17 0x1dac3bc84910e11 0x23845e088ce97ef) (w 0x2da65b4812697f3 0x225fdcbf917d1 0x125c3d14bfd80a6 0x1cb25eccbd90e76)) (q (w 0x1e243a287bd0d46 0x49402582a497ff 0xbbc3a84c0181fe 0xa9a5fdcbfb1807) (w 0x267425f4c058492 0x95c14f499d89c2 0x4945ae82a2853f 0x2a41ca805e96bb))) (q (q (w 0x17ec3574c078146 0x30045ae46af8bfa 0x2ed615f8bb496bb 0x30061ae835907fd) (w 0xf1c23b86e90b05 0x15b2374c35b0a96 0x17c40d18c09872e 0x9845e48c0b8be6)) (q (w 0x4ce0998708981b 0xf1c4b286230741 0x303e5b581228c47 0x172608c0fb0249) (w 0xe6608b811b0732 0x300c609cbc10249 0xa9260bc0f3182b 0x2d1a60cc30903c2))))))) (q (q (q (q (q (q (w 0xb9c3b74c1b8346 0x307e1738734983b 0x1dda610c45709c9 0x240c3f94c2385ce) (w 0xafc5e48306984b 0x30a60d18546984f 0x1fca615cc2710d1 0x2246124c2d804e)) (q (w 0x30ac0f34c258012 0x174459f41e78112 0x300c61287bc9857 0x1ba2612cc1501fe) (w 0x1ea439287af0dca 0x1ba62fe85fb0efe 0x1b2a351c12f0d45 0x1b2e2fd835b078e))) (q (q (w 0x30be2e884f70a1d 0xfc24bec4f712f9 0x267c272899d0626 0x28b4615499d9742) (w 0x8544d5899d12fa 0x25f61838c03042e 0x1d0c3c286a30f51 0x149c09c8bfe8d47)) (q (w 0x1b2a4cecc03042a 0x1ba43bf85f10a92 0x8540f886a3133a 0x2eda351cc03042e) (w 0x1c9438f872b025e 0x1e844be86a30e2e 0x9c45981e7030a 0x38c60b81270052)))) (q (q (q (w 0x149c60a810301fe 0x85c10a8089184a 0xc1c130825717f6 0x300c6118869057e) (w 0x295414e830883cf 0x300c6118c1503ce 0x79e60a80ff0012 0x1de2351c2e70ed5)) (q (w 0xb9c38e46cb85ce 0x25f660881e68dd3 0xd540c1c2830305 0x12cc18b84e506a6) (w 0x28fa4cec4e3095e 0x1da43b5877507fa 0xd3c0c149ab8bfa 0x12bc259831706a2))) (q (q (w 0x4641ca81cc8307 0x2fda0c1c99d0306 0x60c43b813905ce 0x48c05e80b51172) (w 0x7840f2814717ea 0xa9c16582c70346 0x79c07d80070546 0x1ba443a808f00c2)) (q (w 0x1764601897d00fa 0x2d440b86ca816b 0x11b205ac1e701f6 0x14cc2a481839352) (w 0xedc1d0868d128e 0x21dc27184e1134a 0x307c2fe849306b6 0x19ac45c43518916))))) (q (q (q (q (w 0x26940c14817800e 0xb9c4d5499d89c2 0xd1c1a7850f183a 0x26742f588390b6a) (w 0x14cc29a854909ce 0xedc1d0868d128e 0x17ae351835b0bfa 0xa0c41c83530dd9)) (q (w 0x2f42f584e309ca 0xd4409988770246 0x51c5fa88170d46 0x6140d181e103ca) (w 0xa8c15382cd0592 0x1840f388e101f6 0x1f43748875011e 0x2d460f8c0312fa))) (q (q (w 0xc4418984be8507 0x16d4173877486a3 0x14d42f284e70b36 0x22044a3870508e6) (w 0x138a2f5c5fd0bf6 0xf1c3b98593138a 0x1a341d082e7076e 0x125409988770bd6)) (q (w 0x1a8c13280bd06b6 0x2fd440b82e30246 0x6140d1819903c2 0x17f415182a70552) (w 0x23c03081e701f6 0x25f403e86e910ea 0x1b2c05a8c1f1806 0x79c07d88db0506)))) (q (q (q (w 0x4ce0f08308816b 0x3062141c2c5151a 0x2f6437245eb81f6 0x1ebc1ad86228d47) (w 0x211c3d387a90e4a 0x1fb43c2462380c2 0x51c22f818109b6 0x4e42fd87090ef6)) (q (w 0xc6c18f868a89b7 0x135438583f70d56 0x34422f83c50d5e 0x2f4426d87930f06) (w 0x2b42fe85fb0272 0x6043f6872a87ef 0xd6c0a3845f0cf6 0xfdc394871f0e42))) (q (q (w 0xd444d243f78f42 0xc5c1f889f686a3 0x267c2b7859106a2 0x136c3f6862289b7) (w 0x1e6a311c1470302 0x51c311818109b6 0x7442fe85fb07ee 0xa0c03e806111c2)) (q (w 0xafc16182c10552 0x23c0d188170bd6 0x2d418581e701f6 0xfde601897d03c2) (w 0x1a8c0a3818109b5 0x78440b830b07ee 0x23c03e88e10346 0xb0c16080fb0506)))))) (q (q (q (q (q (w 0x79c4be85eb057e 0xa9a05ac0b51806 0x79c07d80b511b6 0x17c460485f2816b) (w 0x1fb2141c26103cf 0xc1a1fbc1e90346 0x2f3a26dc2bf181a 0x17ae2da85d308fa)) (q (w 0x1e2311c15b03d9 0xfa418b407982aa 0x9c0f6468b87c6 0x217425e46af8042) (w 0x10cc53383911072 0x1b9618a83ee8d97 0x6ba374c3c309ad 0x2f2c376c1ed0096))) (q (q (w 0x1c260bc81750282 0x1c2e2208857073d 0x2ab2390c2c50609 0x24a2423c3131332) (w 0x17d243ac55b14c6 0x1a42365c5f10d96 0x7aa348c4cb06b6 0x266426f487780c2)) (q (w 0x26762ad85f092fb 0xc5a4d5c35b08ed 0x152c2bf4a2d87d6 0xb6c2f9457f8c02) (w 0x298e1a98524947f 0x76a5d0c18f0a61 0xdb41d84bb7904e 0x222644487c897a3)))) (q (q (q (w 0x4ec305827d0fdd 0x13a43f287108fdf 0xbb40738a388fcb 0x28e61a7852485db) (w 0xfc25ecc45f0f59 0x1e625fac313062a 0x117c3bd4bf797b2 0x7b402581e897f7)) (q (w 0x2bdc37885a697ff 0x5dc0f646f187fa 0xc444a84c0982fa 0xc441bc87d092a3) (w 0x305611f82a2981b 0x305e00480fb0251 0x305e60b80ff0251 0x306624584850d45))) (q (q (w 0x213260ec4a1101d 0x30962718c1f88ce 0x30c64cc868b0459 0x2082619c5c7062d) (w 0x1bf2410c2af026a 0x72c32246fd88d2 0x2ef60608bbc8c8b 0x2072503c5c1140d)) (q (w 0x18044b5481d8c0a 0x2596300896492d7 0x1aca57bc4c915ed 0x132c55146b38996) (w 0x2c0e1a68b029547 0x29ba374c6070dd1 0x10b44bd4a6f8c16 0x2e0e1738b8292f7))))) (q (q (q (q (w 0x136a49bc12d126d 0x3f440b44db828a 0x26460018990902f 0x1a024f1c31113c5) (w 0x132457e46818c0e 0x1266300849895fb 0x2d9a530c2e514c1 0xb945d84b6785ce)) (q (w 0x1c2e266870a85cb 0x27aa3f7c2e70fdd 0x131452949eb8c16 0x2be62648af894a7) (w 0x1ba25d6c4c71759 0x1b9c4bd46e9898e 0x2dbe0038b6e9763 0x1a025c1c6091705))) (q (q (w 0x132c38044c7898e 0x1c0604788b28d03 0xb92530c60514c1 0x133434e42e58c0a) (w 0x1fde30087f68d3b 0x15b261ac2af0fa9 0x1ac1d14c37838a 0x30e6262831d078a)) (q (w 0x2f9a61dc2610609 0x7aa61ec30b035e 0x3bc1cc4c3f8386 0x32600382d10192) (w 0x243a1cccb17060d 0x122c242490f80c2 0x310627484fe962f 0xc1251ac0031469)))) (q (q (q (w 0xc9c47e4c43850e 0x13945d884e2864f 0x1e2c1e2872e9763 0x1c5c1e28736988b) (w 0x14c0e281ae988f 0xc442b74c498a76 0x312e18e85008adf 0xce22b7c56f0a45)) (q (w 0x14c3074c4d981a 0x31460978734989f 0x2e7a629c04f14a9 0x14c0d44c558106) (w 0x27a62bc5410a7e 0x2a1c28b4c5980d2 0xcae045832a8a2f 0x1dfa62dc35509c9))) (q (q (w 0x49a62ec725078e 0xdb43e84c5f80fa 0x15045d1857098c3 0xc1b8860e98c7) (w 0x1e6c57b878e98cb 0xd6c23c47ab8f56 0x31a61ad853498cf 0xa8a5ddc1a31775)) (q (w 0x200c1514c6b8172 0x159c2e58ac898db 0x31be25989789593 0x1e82638ca7b0011) (w 0x19b2639c745092a 0x2f14151466d8c6a 0x31c02a4bc5820a 0x1560898111018a))))))))) (q (q (q (q (q (q (q (q (w 0x3164b286e312d5 0xa0a063c61d12d5 0x2bcc2e64111828a 0x2efa089c1e7177e) (w 0x1502371c1130396 0x1fb2579cc630396 0xfd458b456f8ade 0x31d61078a4a962f)) (q (w 0x8e41374c778346 0x31ee16482a298f3 0xa5a63ec4e5109d 0x120c07183f51162) (w 0x29ea458c2eb090e 0x53c3c04c7f8332 0x2e8436785a29903 0x75a367c23909d2))) (q (q (w 0x1e6a375c5a30dd6 0x9b2641c77f06b6 0x13a40a78ba11292 0xa824a4c23905de) (w 0x10743634c85858a 0xcfc0b785190702 0x140c29a85a70b46 0x63c4a481d709fe)) (q (w 0x113c360884309d2 0x9b432b88dd0cb6 0x1b1e177814f0472 0x7a2643c2c50be1) (w 0x1cf2644c149030a 0x2e02645c7250256 0x209c1d04b8185d6 0x2dfc2ff4c8d83b2)))) (q (q (q (w 0x323e0a787b696ff 0x1c42648c3df0b29 0x198a649c2eb0c02 0x2240f7466385d6) (w 0x325e0108122992b 0x9ca64cc1fd05fd 0x94c09f4c9b846e 0xff45be425382d2)) (q (w 0x1724486880a96fb 0xc741ad87b08b93 0x1dca64ec3a30742 0x1ec238cc74f0e32) (w 0x76c3ff874f829e 0x328630487c2993f 0xc22651c2150611 0x22c57a4ca58436))) (q (q (w 0xf1c4e64af5909a 0x20a423b4ca78c02 0x5560aa81ec9053 0x3cc5aecb5d0245) (w 0x32ae1b985469953 0x22009c01302a5 0x1ec454415381ee 0x32b603e812480f7)) (q (w 0x14c23f8c3890fe1 0x124426b4caf889e 0x32ce04381ea9963 0x32a265ac0f11335) (w 0x14f42444cb78586 0x1f6a209c4130b6a 0xfb42c94cb985d6 0x84c10681469977))))) (q (q (q (q (w 0x15741b48542997b 0x32fe1ee84e486d3 0x330627084af0d15 0x2cc4001802b0e01) (w 0x14ac23b4cc383de 0x2e406d4cc58bce 0x278e1e789e2998f 0x4221b3c31506cd)) (q (w 0x2e7609287fd173a 0x32c630083cd1961 0x279e12c89e70489 0x2172664c51d17c9) (w 0x124c58e4ccb94ee 0x107620e85be999b 0x24aa2dfc63b0c21 0x48c09380ef01e2))) (q (q (w 0x18ee5a084e081df 0x17ca08fc431023d 0x1384271868b085e 0xabc17587d49257) (w 0x333e271884e9683 0x198a4a1c2eb1285 0x23c40844cd18472 0xfcc1d84cd38172)) (q (w 0x9842f943f38fa2 0x6045f287088fa3 0x283a66bc30b19ab 0x298266cc2eb0926) (w 0xcfc28c4cdb83fa 0xc5a66ec4ff0a06 0x228e2c988a3072e 0x337e4fb8a9f09ca)))) (q (q (q (w 0x16dc5394ce187da 0x5340a588d694e7 0x2552671c187031a 0x9c24aac2eb031e) (w 0x249a523c1db148e 0xa1c461492785d6 0xc2c067884899cb 0x212603081f1024e)) (q (w 0x10762d1841d0b4d 0x18dc673c6f909d6 0x277a674c6110c32 0x7c40ed4ceb84ea) (w 0x33be0c381d699db 0x339a678c5c10be5 0x156c2c946b98d72 0x33ce1f684e299cf))) (q (q (w 0x17aa451c42d1145 0x150a2f5c5b50182 0x28b267ac1c10396 0x63c14843e587ca) (w 0x33de12e85f0945b 0x33da66ac21319a9 0x13a42d34cf784c2 0x164c53b86ca99f3)) (q (w 0x33f61f5895699f7 0x1562535ca6b0ab1 0xfac2ca4cff8702 0x33f45344d018a36) (w 0x33f628f831694d3 0x27024a2c35b1289 0x31c33a4d038856 0x1f2424887a0818f)))))) (q (q (q (q (q (w 0x3e60d080f89a0b 0x341e26b83c50f11 0x7b2522ca450f85 0x2343114d09811a) (w 0x9ec10183008c47 0xaf633682bc8407 0x2452336c2bb0e6d 0x2340f74d0b863a)) (q (w 0x341e683872c9a1b 0x343e3a284970f91 0xf0c3954d119a0e 0x1f0a4adc95b0e3e) (w 0x345626b8d13879a 0x7aa68bc6010f51 0x9f43bb420b8416 0x2eae0cf8baa9a33))) (q (q (w 0x1ef268dc1fd0fa9 0xa8268ec7c30ab6 0x7ec3964c6d98da 0x122c4d34d1f85fe) (w 0x1d9c035871c934f 0x1cbc24887229a43 0x1d0c15d87c49a47 0xade15b86189a4b)) (q (w 0x349e0a78bb71749 0x772694c643032d 0xe1436d4d2b830a 0x11da2f0c5e10bca) (w 0x1c34507888106fa 0x1fec69246db891e 0x96c0a34d2d85fa 0x34c601a87bc9a5f)))) (q (q (q (w 0x1bda699c2af0e2d 0x19641394d358686 0x346e3048d1a8cb3 0x1e12625c14f1895) (w 0x17d269bc7830a96 0xff42d34d398956 0x4d461a4d3b8472 0x73c3f64c358c16)) (q (w 0x3ac30a4d3d8b22 0x124c39a4d3f81d2 0x350e0e081469a83 0x53c6204d4582fa) (w 0x352616b8ac89a8f 0x1c6a676cced0615 0xb4c0a34c399872 0x63c3de4d4b85ae))) (q (q (w 0x88c6a54d4d8ec6 0x51416981e69a9f 0x181c30187c49aa3 0x1d840c787ba9aa7) (w 0x50c0a2822c9aab 0x24260c78908845b 0x1c7a5bdcb7b0ec1 0x32926abc78503fe)) (q (w 0x156c5744d598582 0x357618e87b29ab7 0x1c5a6afc3c30fc1 0x32926b0c12f0272) (w 0x125c3c54ca585ae 0x125c3a14d638e6e 0x12443e447c58f8a 0x51a6b3cd071acb))))) (q (q (q (q (w 0xf0c3e14d698436 0x1f7c6b5c4d70f12 0x1df403587228fbf 0x35b40ff81da9adb) (w 0x1cda6b6c79f0e46 0x4e46914d6f825e 0x131c09787429a47 0x10d406644c79ade)) (q (w 0xc0a066c117023a 0x5146a4411d8436 0x10d62ad8c568607 0x1e822a2c3750a89) (w 0xb5408e4d499ace 0x1aac1e28be2823b 0x79e58a81e697c7 0x340a343c2d70d0d))) (q (q (w 0x17cc2fa85cd0ad2 0x158c2e586868ad3 0x2f843ac468785ae 0x121c4858488962b) (w 0xdac2548a9c9217 0x125c6234d03862a 0x3c44324c45988a 0x1d5e22f8756988f)) (q (w 0x6a26b3c45f0e71 0x1cc5bc41a9925a 0x285e0398a16925b 0x223a5bcc4c7136d) (w 0x1ac3c4488f85aa 0x74438c4d6f8e5a 0x35a61108d688e33 0xa52149c2eb0525)))) (q (q (q (w 0xbac14b429585d6 0xa461758290852f 0x2e923ffc2eb0ffd 0x9740884ba5899a) (w 0x33362618ccc8223 0x31aa343c1450d0d 0x5140644c6b8176 0x1fee30487fa8193)) (q (w 0x22b2261c4c31961 0xb9c10148ad85d2 0x282e2568a0a8407 0x1fda564c1451591) (w 0x21419347f785d6 0x20a61758828864f 0x1f7242ac2ef10a9 0x182c41047dd85d6))) (q (q (w 0x327e1758c9e9043 0x1c1a64ec4c91939 0x131468a470785d6 0x196617786589963) (w 0x2fc22cfc2eb0b3d 0xc4c57a4bf18282 0x13162628d1095eb 0x31e202ac12b00a9)) (q (w 0xba43fd4c7985d6 0x132e26589aa8ff7 0x282a4d5c2eb1459 0xbac4104a0b8b82) (w 0x132626486f09043 0x349a378c6011399 0x2a0c68149cd85de 0x191e0268646945b))))))) (q (q (q (q (q (q (w 0x2aca372c3130dc9 0x22e420b8429062a 0x2860508308882f 0x21742f98ab11865) (w 0x2ace09c871a9507 0x1e9a619c1c10359 0x1c3234d038a96 0xedc28885968c8f)) (q (w 0x35540ff87289a23 0x32d40044d15831e 0x13944fb846c9a4f 0x35ce4cf83f11ae3) (w 0x26626bac0490121 0x47c2704d778936 0xc743ce411f895e 0x48a6bcc44515ee))) (q (q (w 0x17ca6bac1271aea 0x35c26bdc4e1126a 0x2e92580c4e51602 0x267c5804d7d878e) (w 0x1fde1e387f69603 0x6e27289610035 0x1e724b0c1cf18c5 0x22826bfc73f01ce)) (q (w 0xb5442c456f8ade 0x1f2e3e587a890b3 0x36063d981ff0e4d 0x79a3fbc1ff0fed) (w 0x6141484d838b9a 0x1bb40f44d858552 0x361e24987a08ddb 0x35ee25a82d91af5)))) (q (q (q (w 0x138c18486450be9 0x1c726c4c4b505b2 0x4042434d8b8272 0x4ec3a9436f86de) (w 0x1d603a8c649b1b 0x32aa632c2cf1951 0x35043b54cab834a 0x1dac63387669a83)) (q (w 0x26ec4564c678ee2 0xff467c49bb85d2 0x24840e18ac899f3 0xe3c4bb4d8f886a) (w 0x364650f83ad0622 0x10d22afc55f16bd 0x332a5afc9210386 0x96c5994ccb8bda))) (q (q (w 0x2f1e5e387669667 0x183a6c9c35b0f01 0x31a26cac0510092 0xa4a6cbc76709d2) (w 0x2b1c4d848099012 0x162c4c64ac786da 0xc442b08a149b33 0x219608088648ac3)) (q (w 0x66e434819b028d 0xbf43ec8d330e35 0x5140e785688fb3 0x270420389410ada) (w 0x2bb22b4c84f093e 0x13343c44a1581fa 0x17e43ec4aed8f32 0xd4c57147d98bfa))))) (q (q (q (q (w 0x2b8e568836d0dbe 0x24e2570c08515c1 0xe4c53644118822 0x34ce270893992f2) (w 0x1fe62fe87f912d5 0x15a251dca3b1381 0x15a6427894113fe 0x2506067827518f1)) (q (w 0x25b22b4c9990ad1 0x21324ffc9790892 0x366e1ed83cf1416 0xd244d88ac115c5) (w 0x2b8e10e81469583 0xcbe41a838d065d 0x1d8c3e1806b0fed 0x1f243de872d0ea2))) (q (q (w 0x40c5ae47f78f12 0x225c15d87651b3b 0x36452e4d9f8552 0x25e4207896c94bb) (w 0x213a6d0c467064a 0x36409146fd8dfa 0x333c37e89929b47 0x2ef409146fd98fa)) (q (w 0xc5420589c09b4b 0x213c4bf84e29b4f 0x1c5a37ec6fd107e 0x224a6d4c12d026e) (w 0x213c27289f7089a 0x4dc395444d8dfa 0xcc406c84548dfb 0x213c2268d709127)))) (q (q (q (w 0x213c23484e4889b 0x2e4c3cc8dab889a 0x2a2e0808a8a9b5b 0x1ce639c84cd0e6d) (w 0x29405481c900bd 0x1e5c26687868393 0x104e2098aea8f2f 0x2b026d7cdab15d9)) (q (w 0x213c54f8815093e 0x36bc6d6844d0626 0x36c0914ac19b56 0x23c5e887bc9b63) (w 0x323c382875112ca 0x367c4e188530ce6 0x122c2508745025a 0x36b46d7884f0bfa))) (q (q (w 0x9f456087c30ba2 0x1f246d5879901a2 0x36b44278ccf093e 0x173c40283068bfb) (w 0x22c0918b6b167e 0x127c4d8847b08fe 0xd2456887eb11fa 0x17f43bb8c7d134a)) (q (w 0x1134189884f0ba2 0x11ee6d58daf1b5a 0x18404782510ea1 0x4b43b18103024a) (w 0x1f0c3a280d1126e 0x36ac6d787990f8e 0x213c250847b1582 0x5d418542519b5a)))))) (q (q (q (q (q (w 0x143c0b9815d0bfb 0x2cf404584f70bae 0xd4c1a487eb1362 0xc4c128877718fa) (w 0x36ac6d78dad089a 0x94642784e308f6 0x133406889370ea9 0x9422a444d8f32)) (q (w 0x1152266c12708f7 0x94442784dd1b4a 0x20c5f5863c8ce7 0x81c0638b728fd7) (w 0x1f0a063c251076e 0x31c3de480587b6 0x213a429c27d0f92 0x213a47ec251183e))) (q (q (w 0x20cc427493789c2 0x2b0612883cf12f2 0x2dce427880504a1 0x2f460478b6d0249) (w 0x2f4409287fd1785 0x21bc5ae4bc3811e 0x3143fc82a91a62 0x1ef439687c903fe)) (q (w 0x224c5e18751191e 0x24dc245884d0852 0x9441ee83b711fa 0x264c2ea8b73109e) (w 0x1fe64bc8832818b 0x213c4c983cf018a 0x3165c9879904a2 0x49a5b9c1a11661)))) (q (q (q (w 0x2aa25e1c7fd01b6 0x94442783e712fe 0x11262248a3a97a3 0x2f460628bd10f85) (w 0x1f1a224c449126d 0x33941844beb8ba6 0x13445c4c1f8616 0x31408188cf0912)) (q (w 0x1fdc3f58008919f 0x19cc06c8451119e 0x126c4bf868b068e 0x21f45e8857304a2) (w 0x174c2ea80c5109e 0x112606282510892 0x103c20389390ad1 0x213c224849f1476))) (q (q (w 0x213a203c0c504a2 0x24da224c251106e 0x314203844911fa 0x20c4224caed080f) (w 0x94442783910936 0x9c48b4569818a 0x213c40284488fd7 0x1c2414247f784a2)) (q (w 0x2cfc50a8806900b 0x17442368427085e 0x11241ea8407126e 0x15a40628251109e) (w 0x1ddc68c80c69063 0x1ef43968831018f 0x944427844907ba 0x9c28748cf8fee))))) (q (q (q (q (w 0x49c58d80db11fb 0x3d41d483a7183e 0x109c59d8a150906 0x31449b85d708da) (w 0xf541ed8569080e 0x13dc128884f0892 0x233c3fb80c7074f 0x11241ee872d0f7a)) (q (w 0x1fda063c251109e 0x213c1ee872f10a6 0x31e063844904a2 0x31c3bb8831074d) (w 0x40c4c38486818f 0x11242b480c5018e 0x10bc27040c584a2 0xf6c0628a25109a))) (q (q (w 0x213c2b48449079e 0x25fc6d340c584a2 0xe9e2e9883e818f 0x1f0a203c5d315d9) (w 0x944427849b1332 0x15a606c8bfc8893 0x21f433985410a7e 0x25fc1a380c5137a)) (q (w 0x1e5a3fbc251109e 0x1fda226c739089a 0x19d4103861d16b6 0x11246d487d90e5a) (w 0x9441db85f90d16 0x213c24d84a104fa 0x264c2508407089a 0x15a42544449909e)))) (q (q (q (w 0x21f44de86730a82 0x26641a3883b018a 0x213c24d825112fe 0x11243bb840715da) (w 0x27fc49b44499326 0x264c062884f15da 0x200420944498892 0x842e988f101b6)) (q (w 0x367409181250b9e 0x24da226c0c50206 0x1214243840b0fd2 0x9441d38103089a) (w 0x247c09243a78892 0x222b4c919089b 0x31454882a7034e 0x1a2c0d180908bf3))) (q (q (w 0x17e400380bb054e 0x367409181250042 0x40c128884f0936 0x264c081880f018a) (w 0xe9e224884f074e 0x13c4502840b1421 0x174c3cc8b9306da 0xf541ed83cf018a)) (q (w 0x1126128884f074e 0x364278c08b0251 0xdc446281268bf3 0x10a425488930752) (w 0xf6c06284e1109a 0xf3c4bc8251109e 0xe9c4de884f04a2 0x246a254cb930f32)))))))) (q (q (q (q (q (q (q (w 0x2cd4004808b0666 0x293427a897f06de 0x31422484a906da 0xe9c1ea83db079e) (w 0x245a1b7c251109e 0x34cc12843a781b2 0xdbc24f836f109e 0xf3e4c98407109e)) (q (w 0x101e63c88791285 0xdba1e7c3cf15d9 0x1e6442783cf1582 0x2b4c27044499726) (w 0xf3c224849f109a 0x213c12880c506de 0x225c40482fa818b 0xdbe096873284a3))) (q (q (w 0x132a1e7c0c50fb5 0x18043e144498dfe 0x19ce1758ab68953 0x298233aca3d12c9) (w 0x38c2654739818a 0x1bfe06286fe8f2f 0x20a23ecc12d0e75 0xd6c06280e7056a)) (q (w 0x19d633a896a8fb7 0x12ea3f4c8251649 0x135a25dc3110626 0x3141e2806b17c6) (w 0x4ec09b87248fef 0x3140a7864c9013 0x1dfc22487a68c9b 0xe5c4bb4449818a)))) (q (q (q (w 0x27cc2c848298722 0x20fe1f484e49063 0x6a2427c34709c9 0x31465c48538386) (w 0x224e0628a0e90f3 0x1e7a467cd030f51 0x273a48fc77d0786 0x32843b9493786b6)) (q (w 0x3146b54887910e 0x264e2ad8a76930f 0x1c8a4f6c31113d9 0x7f417d49ff8262) (w 0x181c3058772940b 0x20246c5876c8c17 0x28461118ae2941f 0x1cb251dc21d0b2d))) (q (q (w 0x11a441c4a4d878e 0x28ee2b38a3a94c3 0x1e2a442c8850f91 0xba464c466d8cda) (w 0x2b0625487c8956f 0x51a576c14f0e4d 0x2bea58dc2410332 0x2c6c1514afb81f2)) (q (w 0x200446a4b1b854a 0x2d6e6c6875a966b 0x1eea0aac21302a9 0x54c57d4b938786) (w 0x207c5c140f981f2 0x1dfc3b387850276 0xd6c5c94153818a 0x207e06283a50746))))) (q (q (q (q (w 0x22467c8cf0f5d 0x263c4ca4afb8342 0x1eca4c7c309060e 0x345c3d74995829e) (w 0x3143874b939aa6 0x1f7e06287de8e1f 0x25da4dcc0c51371 0x54a5e8c55b0d96)) (q (w 0x11020a9c77f0c16 0x31426c4441818a 0x135606284d489b3 0x11d223bc0c508ed) (w 0x3142394475818a 0x135e06284d688e7 0x1112269c0c509a5 0x3142234445818a))) (q (q (w 0x110e0628442888f 0xe8223cc0c508f1 0x3141d143a1818a 0xe7e062839e8747) (w 0x26da1d2c0c50749 0x3144f4460b818a 0x17fe06285fe936f 0x1c4a386c0c50e19)) (q (w 0x3143884713818a 0x185e06286168e23 0x167a3eec0c50fb9 0x31453e459f818a) (w 0xd96062836493d3 0x1f8200ac0c50029 0x31417247e1818a 0xbb606282ec85cb)))) (q (q (q (w 0x15fa53ec0c51639 0x3143f2457f818a 0x168606285a08fcb 0x1fba4f5c0c513d5) (w 0x3145a047ef818a 0x20860628820963b 0x198a5a0c0c51919 0x3146534663818a)) (q (w 0x2ff60628c9297c7 0x255263ec0c51989 0x3143784955818a 0x32360628cda8de3) (w 0x33623eac0c50fa9 0x3145bf4c93818a 0x2156062885496ff 0x1b6a4e6c0c51399))) (q (q (w 0x31438346db818a 0x32660628d068e0f 0x346a61ac0c51869 0x3146684ca1818a) (w 0x32e60628d78994f 0x35225d4c0c51751 0x3144f04cc5818a 0x2de60628b7893c3)) (q (w 0x319a4ddc0c51375 0x3146af4c67818a 0x19403483fe818b 0xd6c35983a5077a) (w 0x7ac3a84065863a 0xef634f844480d3 0x27742214ccf8d86 0x53c32c49dd8bf6)))))) (q (q (q (q (q (w 0x5e44e285968cb3 0xad43ae4cd18282 0x3444ee4cd98e7e 0x33962c684e499b7) (w 0x340e0f5802302c5 0x333e18e8ccf1a15 0x1e4e1ad8c9d0f25 0x341e3ce8ba50f19)) (q (w 0x119623184650d05 0x345e1ad818f1681 0x1b8426b83890b05 0x135a1c4c3c90d56) (w 0x2d421dcc3b9091e 0x20742ab43c98ace 0x5c428b4557831e 0x9dc15582fa96a3))) (q (q (w 0x61c0c68615027e 0x76c0ec814b029a 0xb9e17386790ca2 0x1f4616c87d1132d) (w 0x28040ec4d1b93be 0x3fc2a84d338742 0xe4e1c985428aa3 0x314a382c7050e19)) (q (w 0x19e42ff4c53800e 0x354e0d1893a9a93 0x1f72650c2e91941 0x175419b4d5f831e) (w 0xd341a489b0866f 0x1ad635a83a09ad7 0x2f445c4d7988f2 0x2d43a94d8d820a)))) (q (q (q (w 0x24ec0a34d9f85d6 0x305a6d2c1a117aa 0xff44dc4c1782b6 0x1f3c28e89ee9b4f) (w 0x36ae188831507c2 0x11e267eccfd1579 0xe341ba447987fa 0x33364408ccc9b5b)) (q (w 0xff46d7c5b50f8d 0x20544464db387ea 0x21c6274db5910e 0x6ae0d581af0006) (w 0x7a2627cbc91485 0x39c4934d039a06 0x36e611c87609b6f 0x221424f834d09c5))) (q (q (w 0x221c581888d1b6a 0x1d421a6cdb5110a 0x2bfc4424db583de 0x221c44683db069a) (w 0x2bfe2e887c6869b 0x1baa6ddc6a70995 0x1bae2fd814f0472 0x2a7a6dec34d0f11)) (q (w 0x223426e88851352 0x9f411c8cda9b7f 0x3706368814699b7 0x346439a82391b6d) (w 0xb2416d876319b6 0x143c0a48157028e 0x22141fe870b0632 0x13dc2f988e70552))))) (q (q (q (q (w 0xedc22b88850b32 0x336e27c888d09ba 0x2fc16f80070399 0x336c57f42df848a) (w 0xd6c21785870ace 0x2a7c21389c10f42 0x1ef46de834d09ba 0xf846df88850ab6)) (q (w 0x8c40d4cdb911a 0x90c14c81eb03d2 0x16d42f98b3305be 0x10bc2c5856707da) (w 0x137454f84270862 0x336c279888d07c2 0xa664428dbf0ab6 0xa643e3869d0f31))) (q (q (w 0x27043d08cdb0f6e 0x1ef454f8979084e 0x36fc2a4855b1b7a 0x137422b834d110a) (w 0xe8214cc88d07c2 0x1cb46b781fb176e 0x143c0a487770bf6 0x15242c3869d0f6e)) (q (w 0xa643a883ed069a 0x1e641fe870b0632 0x1ef46de835b076e 0x22341f0888515ca) (w 0x209c0ee429988ae 0x1e8414c8a6c9037 0x119c57284f71382 0xf8426e834d110a)))) (q (q (q (w 0x223214cc88d0f8e 0x109c14c48279332 0x238c2224299904e 0x1acc14d868f0d36) (w 0x17443db82df063a 0x22145998dbd08ae 0x17cc2b387a11856 0x28343cc87bd1382)) (q (w 0x2b9421784270862 0xfb414c8a9f12f2 0x22141db84dd07c2 0x27dc14cc88d069a) (w 0x6dc14a42df911a 0x127c55a468f837a 0x29b42458472904f 0xff434c85491102))) (q (q (w 0x1e841ad8aa30d3a 0x25e43db8799104e 0x1e244468457110a 0x2ac234ec7bd069a) (w 0x197c1384aa38962 0x34640688af70d42 0x209c28787a10292 0x13dc1a983490f32)) (q (w 0x2b9434e831712f2 0xd3444285fb1546 0x22343e382df08ae 0x1a7611c89dc85bf) (w 0x2ad6446829909c5 0x36ca16fc5d105bd 0x111457e86a11532 0x1e842fd8d1901a2))))))) (q (q (q (q (q (q (w 0x17a42c74a998f32 0x13cc3db831d1532 0x1ef43cc835b05be 0x298454b83530f42) (w 0x2ad42458839093e 0xd3444282990f12 0xa66443888d08ae 0x9ca16fc4b509c1)) (q (w 0x20fc583434d8472 0x20964128b069533 0x221c14c8885111a 0x1c0298c048533) (w 0x221e1098146910b 0x1d42446c31912b1 0x9d414486c70e12 0x2a6e1e78a9a92b3))) (q (q (w 0x2ad664f88550eb9 0x111a23ac3fd08e9 0x217450a4afd87fa 0x352417e4a15862e) (w 0x2ede47889e4960f 0x1db2602c55b0d95 0x282264fcd611012 0x1c3a66dc53f0716)) (q (w 0x1b826a4c5a3115e 0x160a6d9c585079e 0x6741054db7840e 0x36f634f84468417) (w 0x2a6a6dfc7050bc5 0x1e4c1d04dc383fa 0x16962d2870c8f27 0x164a6e2c8230e21)))) (q (q (q (w 0x6040a34dc787be 0x26164c287109b93 0x372e0798c971671 0x1652248c49109a9) (w 0x5141154dcd8a3a 0x113c388422b8286 0x152c3008dbe9b9f 0x73c0e58bba9b7f)) (q (w 0x2eee08188408397 0x8f26e8c2c50611 0x124c23b423d815e 0x37560ad8d0c9ba7) (w 0x17c26ebc07d03d9 0x2f724e9c2c913a6 0x376641c84ad0a36 0xc1a66ec26719b9))) (q (q (w 0x5cc1d94ddb989e 0x156c40141738a1e 0x200e67b8bc9119a 0x10524c2c35b1309) (w 0x306214847d0182 0x319a23ec22313e5 0x228c271489b9136 0x1c1638285e693e7)) (q (w 0x2c42633c3531029 0x1382588c31712fe 0x2922588cb1112fe 0xeb2524c9fd071a) (w 0x34545bd4ddd871a 0x23625bdc1db03ba 0x11743414d158316 0x37143594ddf88b2))))) (q (q (q (q (w 0xf041dd86828d67 0xf060bc8d428777 0x28e26e2c309060e 0x3786287858d1812) (w 0x378e30184971125 0x23c598850d03dd 0x26864d088188a1b 0x1c4a6e9c0e71ba5)) (q (w 0x4621dec31d077a 0x7360e684e3072a 0x1f825b8c08916e1 0xac43824de585d6) (w 0x379e1ff84408e0b 0x36824d1c9a30531 0x12543a04da188d2 0x373c29a4de98f7e))) (q (q (w 0x15440d38a928a6b 0xa8c2e784849527 0x27122d5c5ad0b56 0x17fa2d6c1cf0bda) (w 0x87445049fb93f6 0xa64444888b0ace 0xc126e7c5d10282 0x159c4504deb850a)) (q (w 0x8e43ee4ded8282 0x75e0fe81d68fbb 0x31e26f7c2131495 0x321230fc4450c3e) (w 0x16cc2798c870a72 0x16f2643c5d10b52 0xac438285e3084a 0x363a2dec3cf0e06)))) (q (q (q (w 0x2b5c49445e389ea 0x2b5e1eb890d10ba 0x2a4055804500bd 0x4144a988b89be3) (w 0x5f44054df3800e 0x23346e24df599ce 0x3cc16782a513be 0x37e60c28b409bef)) (q (w 0x12b43458b770611 0x33260f88cc896ef 0x2ee2513c2cf144d 0x4bc3a34bb9834e) (w 0x1b9c4514dfb8f5e 0x35262748d489147 0x1e0c3c08cf90ef5 0x1e923bdc77d0f0e))) (q (q (w 0x2c5c2214783913e 0x1e1e387869b0c16 0x2bf244fc1fd12d5 0xe2c1c9496b863a) (w 0x2bf61748d9e8727 0x1df258bc2990e26 0x31743d4477d9972 0xaec38b495b92b6)) (q (w 0x1cc6398874c98bb 0x2d423a6c1a30a81 0x8541854b518686 0x117c06884449973) (w 0x268604789a09bfb 0x36525f4c0b517d1 0xe2c1d94d958006 0x2c0c41c438b876a)))))) (q (q (q (q (q (w 0xf6c4198b0509c6 0x1dd467c876a9607 0x37fe3b8876f0ed2 0x1dc43b78d490ee9) (w 0x129c56c47758532 0x2f360a28bcc95b3 0x2ae22b6cc370ada 0x1384582842f1272)) (q (w 0x2ae66358128885f 0x35526a4c90d0b29 0xc543e74e0183fa 0x282e18a8a0a8f9f) (w 0x2ac25d4c6031751 0x181433944a7894e 0x18263048ab68ce7 0x1fd2558c4b509c5))) (q (q (w 0x180c24847f585de 0x242617589088923 0xe223edc4950fb5 0x1c6c643898c0e) (w 0x1bee17586fa956f 0x1d320ebc2e903ad 0xbac61a41cb8396 0x28b64ec8a2c986b)) (q (w 0x3342414c3111051 0xbac68b4cd18302 0x14602888849a2f 0x200a382c2eb0e09) (w 0x15b42b54803828a 0x15b630189e08ad7 0x3692301c5650be9 0xba468f488581fe)))) (q (q (q (w 0x2a4e0038a9293c3 0x1dd2174c2e91a59 0xbac12847759b3e 0x6de0db855684a3) (w 0x155e1ee807f0761 0xbfe178829905fd 0x19325dacbb50531 0x1814382464d85de)) (q (w 0x41e08386468c0b 0x2212062c6070189 0x137449c46078106 0x16ae2d585b48c8f) (w 0x17aa1c7c38f06f1 0xb141518963190e 0xb2616481468e0b 0x159c6364885859a))) (q (q (w 0x1b340ee49398bea 0x147c2cb4c878a66 0x34b6081880e9a3f 0x2702526ca4d0f85) (w 0x2a7c1f0842715ca 0x1e4c68349c1960a 0x2c261698b088f27 0x341e10488950611)) (q (w 0x87418481cf0b25 0x1ad635a84769b1b 0x36963d080e70e89 0x332701cc730f91) (w 0x35f43ce40cd808a 0x1e363c687230f3e 0xb5c2568d830611 0x115c222483d907a))))) (q (q (q (q (w 0x360e035872a9afb 0x182a702c7e10eb5 0x1362622c7e1188a 0x15c450444d988be) (w 0x164c6a2858e9413 0x2e8e5d1855d19b6 0x340a07cc2cf01f1 0x233c4c2419d833a)) (q (w 0x2e4c3cd877f0f4e 0x2e4e13e8772919f 0x1f0a5d1cba314b1 0x2c341d04d45818a) (w 0x1f246a585f2961b 0x38262e187c89c0f 0x225c39982bb0ec9 0x28fe2e18a3e912f))) (q (q (w 0x41608282430825 0x1222209c31d0881 0x253232ac4870caa 0x26c41b6884d106e) (w 0x155c5c58cbe929b 0x24022abc35107ba 0x40401380291236 0x494093810310a2)) (q (w 0x31242c849b1811e 0x248e047892310d6 0x77e29e81df1bc1 0x77c0f7850b0a81) (w 0x141c45289230b16 0x1e120efc08f167a 0x53c6da45079aba 0x1b9c58749238292)))) (q (q (q (w 0x3442214b0f885a 0xdfe1bf83649717 0xa4401f81b30329 0xd040dc41958526) (w 0x299c30183168373 0x22fc4bc8cc08c07 0x7fc4e64a319462 0xd6c1d049cd80d6)) (q (w 0x32fe0268dac9893 0x37c2660c2d7132d 0x226a018c2210062 0x1c1a37fc2990dfe) (w 0x88c6e6489b831e 0x250c4928b7c9abb 0x265a492c8dd1056 0x283467e4b7d85b2))) (q (q (w 0x9f43b54cfd8ab6 0xbf43048b929be3 0xf1c6db4e0b8532 0x1eec67c87b29b6f) (w 0x1e563ca87c10f3e 0x13923cfc1fd0b05 0x1eb23e0ca631472 0x29f2531c7891a8a)) (q (w 0x220e1fe8af71106 0x9ec5918cef0c21 0x1b43264cef84ee 0x34c64d4d45831a) (w 0xdf41c2852e9937 0x5c40b484fe870b 0x1ddc68c8a6e82d3 0x12de25b8cf094df)))))))))) (q (q (q (q (q (q (q (w 0x2dfc33882670cdd 0xac40c783cf12aa 0x27ae4f58c5099e3 0x27ae4f5813b1a81) (w 0x1db4706c12d0e79 0x13a43ae49eb93d6 0x23c6614e0f8ebe 0x38460c787f49987)) (q (w 0x2b4e5698d6b062d 0x138a2a3c9bd0a8d 0x1a4c1d24d6b964a 0x385640083869c27) (w 0x29662ad8a6514b1 0x31a401f83210cf9 0xe1419e840307f2 0x1a0427484cb074a))) (q (q (w 0x113c411835b1892 0xe1638986a70e22 0xfe61ee83db0e31 0x1c1a33ec2bf1685) (w 0x2cba532c66319c6 0x30144054b2f86e2 0x3d464b88f29687 0x1e9c3c18b62992f)) (q (w 0xaec39f47a98f52 0x319c2914b638f72 0x33e439445218a42 0x1a7c22145238e4e) (w 0x23ee01088fa98cf 0x2c7a70bc0bd0011 0x2e44af4b1f86e2 0x21c5b9495f817a)))) (q (q (q (w 0x1a9c23b40878006 0x25864b0854096e7 0x1a720e5c1cb18c5 0x1cc090469d87fa) (w 0x117c3d24c6381e2 0x2f040788b689c33 0x58a609cbed1826 0x85403e81ed0bfa)) (q (w 0x26340a34163800a 0x31660178c588bfb 0xc2c4c68a5f1b91 0x16f637c85bc9b93) (w 0x14c41728add0b3a 0x2ff4227854b0566 0xac46df85ff0c42 0x2b742de4e1b85d6))) (q (q (w 0x34d42c045bd85d6 0x14c41728e1b0b3a 0x2ff4227861d0566 0x36fc21285ff0c42) (w 0x18141c182eb0562 0xd0c51b459d8a96 0x160413d83830b3a 0x2ff430e866f0de2)) (q (w 0x36fc21285ff0cf2 0x152c30282eb0562 0x166c22088ec8687 0x3422244418d3e) (w 0xd8420286150746 0x169c4e784710166 0xd1428987b70882 0x1a7c3498683067e))))) (q (q (q (q (w 0x23745fe844f0e26 0x10942b984a90e1a 0x181417582b11b7e 0x1a243b181930a96) (w 0x13a428b41938d2e 0x15f40c9830d150a 0x2b743028bfd089e 0x15cc254854b0b7a)) (q (w 0x814100813f0ec6 0xeec43587888327 0x8e44a181930afe 0x2b742de8751030a) (w 0xd0c0f881fd1c36 0x15cc25485ff0c42 0xbac1588dbf084a 0x1d8c3de854b0c0a))) (q (q (w 0x9bc41786628327 0x197c0c982770462 0xbac2b984a90bfe 0x9ca0c9c7630562) (w 0x38c0f4814911c6 0xbac2ff865f03e2 0x2634402430d8ec6 0xc1a1a1cd310616)) (q (w 0x2f8c3e48d4b0506 0x82410787c3028e 0x1ef417581f1042e 0xd0c07188190f12) (w 0x1cb2141cd310ec6 0x38c1418343995a 0x38c1a142839a62 0x4dc3ea43439a62)))) (q (q (q (w 0x1ddc1a1830d05d6 0x34c40c282830532 0xa0e3b1828d051e 0xa365548d77117d) (w 0x255c1d685370a1d 0xda418b851b0652 0x72e0d181ca861b 0xc1a1a1c15b1929)) (q (w 0x97c08b434584ae 0xda629d8ae886c3 0x26dc1d6c2a91481 0x7640ed8ce314ca) (w 0x9c21ddc5ff0ca2 0xc2c154827514ca 0x197c1dd81f10612 0x3d460e43bb8bfe))) (q (q (w 0x3f44af8122880b 0x12341df8682884b 0xee4232860b0fc2 0x2a6a1dcc7130d62) (w 0x27a140c1f70502 0x27cc40a409f8c56 0x11061ab89d4877f 0x378c58386330371)) (q (w 0x6e624b87130ada 0x142c478891910e1 0x260c0018b310baa 0x3782254c083034a) (w 0x375445483b50a7a 0x234311833302b6 0x15fe0448c2c8a2f 0x2ec22cecccb1251)))))) (q (q (q (q (q (w 0x264c60245bd87b6 0x187610b83088c0b 0x1a0e0a081770dd9 0xe7a344c1991799) (w 0x10f41d1447188e2 0x22ca34bc0c50786 0x3032402c3b500a6 0xce619c860f00a6)) (q (w 0x35ca302c60519cd 0x1fa24c1c4b5134a 0x127c24349d59146 0x336066812493e7) (w 0x169a51bc0e70e69 0x183431f823507f6 0x156453586d70db2 0x440dd816f0aea))) (q (q (w 0x7745bf833f007a 0x1b042ff86511882 0xe0438688dd0e22 0x1fb211ac4e90a6a) (w 0xe0610b8d3d1886 0x24da1fdcd19160d 0xad4331455989d2 0x2a5c0c146018c02)) (q (w 0x322414841838ab6 0x3004223463f9702 0x123424786128daf 0x11c623884d2891f) (w 0xa42309c8f118c5 0x74e11c8b8103a6 0x302a406c4ab1019 0x8240a3867d0b86)))) (q (q (q (w 0xb146e88217041e 0x83c26d8146926f 0xb14184821709b7 0x22344c9370d12) (w 0xb144cb432d865a 0x32c43d64937828a 0x175a520c88b0e5a 0x265c13082570e0a)) (q (w 0x19522ebc2c5060e 0x1e82382c103178a 0x29ae2238a6587fa 0x271a3d5c0d10f55) (w 0xb14183899704ae 0x49c5a788fc950b 0x27b4292800900ee 0x263c0bc8df701f6))) (q (q (w 0x30cc29c89631006 0x984466804f0612 0xc1c4cb8cf71792 0x1a242eb8a85058a) (w 0xcb619688388a4b 0x143c56f890302b9 0x14943e080fb065a 0x13c61989630a72)) (q (w 0x200c13088cd19ee 0xc244cb8bc902f2 0x1a2416285d7060e 0x20945308aa8865b) (w 0x175e068869c8a4b 0x2c0c412849f1381 0x23c401080909007 0x35d247ec123024a))))) (q (q (q (q (w 0x240e47e8a35198e 0x9040bc8937028d 0x32141838309189e 0x61414c8d4d058a) (w 0x24de613829882f3 0x22da4b1c01103b5 0x2b0452f81470446 0x6140bc89370532)) (q (w 0x2a1611181469383 0x270418589a31582 0x5e40c28299126e 0x20c6111883082f3) (w 0x1ef40c781790ec5 0xa6c627830482f3 0x243c13949378532 0x27061838298921f))) (q (q (w 0xc1c12b89970531 0xc2414c4a978532 0x234e2fd88d295bb 0x2b7e2808b850a65) (w 0x1a2c27184b10061 0xb144f34b858532 0x236a5e4c299178b 0x236e12382490536)) (q (w 0x2f265608bc9152d 0xa640a382c113cd 0x7324f3ca9704b2 0x2dc4fa89d507da) (w 0x253c1708007017e 0x2de14c814104b2 0x8432c87b501b5 0x48c09280cf00c2)))) (q (q (q (w 0x166405b829b0486 0x279c54b822f02f2 0x2a5c12c88db1792 0x2dc0e38a84816f) (w 0x2f2454b82590532 0xa6e24f8484816f 0x2a5c14c8bc5016d 0x53c4878908816f)) (q (w 0x199430d85d10f6e 0x91c3b180bf0522 0x8bc2fd82c5129e 0x222414c82590552) (w 0x5e454b80b70f7a 0x7744558270816f 0x199c33288430c36 0xa1c45b42478bf6))) (q (q (w 0xc2c12e828504b3 0xf6c1df46598532 0x196632c8adc877f 0x31b23dac3db0761) (w 0x88c05b81d1176a 0x22de14c8659043a 0xf6c29089d109c5 0x13a418e88ee91b7)) (q (w 0x243e1ad8c69074a 0x2aa41db8ba50f31 0x2714550494f89c6 0x1e844a78d7712fe) (w 0x236c3c4806b121e 0x192432789470d26 0x7c411187b70fea 0x1cb410e81791112))))))) (q (q (q (q (q (w 0x1ef414c8659044e 0x1e846d284ca91b7 0x243e245897f164a 0x2c424a7c9f91a2d) (w 0x2aa44a787a1133e 0x7643248881121e 0x7c42fd839b00d6 0x1964113872d02f2)) (q (w 0x22dc3b187bd0532 0x196644488db108e 0xc5c4bf832f133d 0x1e241ed89f709c6) (w 0x222446d88470cb2 0x240a32ccb03065f 0x298419688a3044e 0x74414c8659104a))) (q (q (w 0x211e19784b5093e 0x1494401832d1205 0x196427183ed1b12 0xcbc42381d10532) (w 0xb4c2e385f28cb3 0x159c2b28147062e 0x71c0a348478532 0x1b462fa85930da2)) (q (w 0x2c242ca84f702e5 0x211c0a3851b0652 0xa646ae86d10ace 0x14c427487c69147) (w 0x1b440a385491612 0x1b4614c8223043a 0x152428086a9190d 0x1b442ca85930a22)))) (q (q (q (w 0x192432589470d7e 0x228c3db814f03ba 0xcbc3de81790bf6 0x2ba46e045018f12) (w 0x2b7a354c8470532 0xec41d983570632 0x1edc0a7850100c2 0x164c6ae85110a92)) (q (w 0x1e243de81790b2a 0xa421d8c2990446 0x140611c8c4111ea 0xc9c61781590011) (w 0x187c3d08319142a 0x56627c88e70d3a 0x166c1ab88b10f41 0x14c4299844315ee))) (q (q (w 0x199c334844f0d3e 0x9d418282a90522 0x3443b1823902b2 0x1754473832d17ee) (w 0x2ba42e885490f8e 0x88c3de84f90a3a 0x113c5ac41598532 0xa4428886670b22)) (q (w 0x256418282a90a02 0x88c2b984e90472 0x333434c43278532 0xb6422187a10e8a) (w 0x17cc1fa840b01a2 0x1704615879917ee 0x1ef419387c70ba6 0x31b2193c2990f5a))))) (q (q (w 0xc9c3b1859b858a 0xc5c0ac87b7191e 0x5041d883d107ae 0x1e2405b817903a2) (w 0x56614c832f0cb2 0x1b3c0a38e090f8d 0x17d42db85490ace 0xa646a585d91c0e)) (w 0x24e43b187bd0f6e 0x74405b81591a96 0x193c299065e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242899462),(9,10847144907794660253719),(10,846849518089030855946956030024),(12,130868802688602808906743815),(13,8301971678660090011788),(22,38219666114402621207803238471070498951),(24,524949448326762068645235622033),(26,102266259202091),(40,1089982722804711563),(42,703177749821736581388625387526),(50,6774589757921262547334129345167377),(52,96768432914478),(58,8671005660219421368459),(60,792729753027223687),(61,1040445877024596103),(67,1035941726299480203),(79,129660245848911147956289544),(80,869298091907473549),(90,1531967),(91,128654873993263),(96,121510397894811),(98,4169401058206027333664),(99,73450877631245545411035336),(100,869294244422115472),(102,6936786505969716838539),(119,11745337494),(124,9335146978822566682758),(130,9003105611887026856083),(131,8929210537654111821963),(136,1139542662825058485),(137,76473487395749536770457772),(142,869295894763380881),(143,1013427026764472460),(153,869298093920968847),(159,222104838832168),(169,594278926303804251265594671151),(170,1085463728806281351),(172,72846414698892739257942063),(175,120960977617083),(176,1035941725024346262),(177,1035934028912550033),(180,1612345298024603689),(185,70126220951338424833982641),(188,128651517878315),(193,1139543212648243414),(200,32340684347767820887670790),(201,1053944575775612993),(202,6368939076971017257972522568499240),(205,7121253956603356496011),(206,8671005639326553186472),(212,102266259734699),(213,70730646913613845308473515),(219,60486364449180741304786930597185806368),(220,21270183473939125378862925483224571930),(223,128452353101016640017219596),(228,62871669594184056575180936),(229,9298240006267967332527),(230,68010194627865137105731722),(233,777520040665260331767880359983),(235,11142342363015744405542),(239,8892389116447922110639),(241,1085473624813813926),(243,9335151511563211866289),(257,11806492703663296086033),(261,1058442131310518414),(277,1080969475833340078),(278,1080963428250927248),(282,174245177230202167180350143428537725829158),(286,34456525915544702910005271),(291,11622029761578428350502),(296,5111553496100502555621359379415066),(297,1819518574713471015),(298,7707632599820830025495640416026696),(300,9298244509315087335593),(305,990908476791406732),(320,4722659250933439209504),(321,128655343050779),(323,1515693),(326,1085491219953017036),(328,1414163272303001642),(329,1414163272303001626),(330,1414163272302936090),(331,1414162721943142426),(332,1572993),(333,1139534415481421978),(335,6936818046562083356826),(345,1414199006430928938),(347,15089729419808250069021),(350,37478951172067865624117276),(356,1139514622124327080),(367,139103322177693),(370,562985691509047338),(371,1072094762045709454547922075662),(372,6490995067489639504846907622416416),(374,38689020838445948128845853),(383,11806208975238779502624),(385,1139543762806513837),(390,596758131850806291503309471910),(391,222656742391880),(402,9335142501614574272712),(403,72846414743956773078155311),(405,132505044328583),(406,139102583791803),(407,1135039612953042991),(411,968387183005720710),(412,4746653365566915461945483857084550),(417,127005338452103),(418,106115490029747),(422,11437499273745889804310),(424,1135030815786868892),(432,6936809037162194616460),(433,32039633624114613744893962),(434,6774587278111916776881606179225670),(435,8929237562002467578061),(436,72846451641939178571522217),(439,837755296960430113),(447,55497418989722276008234279252146061382),(448,9298244509318241591471),(450,2596433187819015570080188353462286),(451,1058448728716075162),(452,15200626076826045120544),(453,113813212414094),(455,1067481769178652810),(457,129206643695786),(460,1139540461050364085),(463,1504246261309063238),(464,1504246261309063182),(465,1504246261309030414),(466,1504245711217672206),(467,14430101639),(470,12952510521),(476,123315156404074242401353760),(477,477883543078046457602920071182),(478,38689426653311919024750614),(479,132506252337328),(480,101716906614955),(484,1139543210836074669),(487,27717009470),(489,579421832554398342737652990090),(492,116562259992721),(498,132505379938449),(505,72543814313632103021019278),(507,623994626140594960057253593254),(508,8301976199303757439023),(509,7084126220795060387872),(511,27506272503542194532073478),(514,15101288605),(515,4243021385370190430230),(520,990912328974688403),(521,12618036865563303231567),(523,599233709255209296722970951818),(526,112443752373284640605503538),(529,869290946491195534),(530,129207314800787),(535,9335156016261747146971),(538,76473450479738993033724076),(544,12766061198457352970266),(545,1540279456911474710),(546,1540279456911376406),(547,1540278906820018198),(548,4746638506656493238599231621021722),(550,129207784128651),(551,3481963),(562,224306882355276),(565,123159866687693),(568,58492806456285887931575897983376023622),(569,1558296054712647754),(570,12765664863547799822362),(571,1558296054712582170),(572,12765664862997775466522),(573,7969961829221199372423),(574,132506789093545),(583,1747449987975569480),(584,12987070831177367224352),(588,14020088508100255383581),(590,1058469622188712090),(594,121510733349021),(595,1139543762806726861),(596,15772016779),(603,1139544310683238557),(605,1135030266232520905),(609,106390084321065885076029457),(610,7140032164530623563781103084560416),(611,594273484292513736098753003553),(612,34760233285634986286137366),(613,12765628834750780792858),(614,972895731106103431),(617,12987084341976316444752),(618,12987084341976316444704),(619,12987084341976316379168),(620,12987084341975980834848),(621,76473413397078220184346796),(632,113809789468807),(640,284758551638698825639736459302),(643,8855473096552094556231),(646,932354536018100358),(651,1058472919918043271),(656,1049465172115710120),(657,7505070978808051422927532427984912),(658,139104395993303),(666,4722848421910810181674),(674,584378731273512068515273982090),(675,129207046324394),(680,129205167079563),(681,37783101318056363772248104),(682,33853944816845430664527916),(683,9298172442926432616593),(684,896306371617738378730550288463),(687,1085496718249025709),(688,1139544861915750605),(692,15772434571),(693,8929305125893824938171),(694,4612122915973915475997),(695,76171219020333934464827560),(703,1058448728514551943),(717,76473192036149335736828076),(718,76473561187229983072297136),(719,7708172398800220013494626989596701),(720,4722888963654916128830),(722,4722888963653842223154),(725,73450582456313818746601626),(726,130307833176253),(734,132506252337294),(735,162181455118376),(740,74055635761024430757281999),(741,1103514965451964596),(743,16443482301),(747,38992100843584694522437688),(752,63140926257732844179407098236942032968),(753,76473487400253688972263598),(757,9003105606939358675099),(764,118211392782471),(766,106114684649640),(767,28992077886),(768,4612194957624229470234),(769,9335137985368885264541),(770,1139543212648005808),(771,102816418226315),(772,11806425149670160719904),(773,4722803382616941117472),(774,213856219643910),(775,8486466158039661658246),(776,213308745809960),(777,117658281451659),(778,222652312666118),(779,123624987840968476690931730),(780,224853617901608),(781,3449143),(782,132504104698031),(784,3547451),(785,1040445325188653191),(786,218256548134952),(787,3186959),(789,3514641),(790,3547409),(791,3186971),(793,3514653),(794,220455571390504),(795,3187043),(796,3187015),(797,123709823828180),(798,11745312907),(799,6369444191570174390306302847287346),(800,3874275668825586860072),(801,164378196393990),(802,130307833077937),(803,9335142496116479287505),(806,576517380306714638),(808,3547439),(809,1139516821147631770),(810,8929210537655118545042),(812,1085496168157290543),(815,3547447),(816,3383611),(817,576493741612089370),(821,14161232019),(822,9298086840439994327101),(823,11806479192865622130736),(825,11806479192865622130720),(826,940945658153299779342303985744),(828,3547457),(829,34155733486843123370377230),(830,1094480824873951402),(831,4612122917624927993888),(832,38689574245281106435366974),(833,8634125667475641458857),(834,284754017687187866719887769622),(835,1139543762403860653),(836,139101174456495),(837,123709286916241),(839,1414190210337841178),(840,38689574240771459292577806),(841,3514703),(843,6774604611388197632482549650612238),(845,3449175),(846,319423290110645817527809540118),(847,3514711),(849,1135030266030686301),(850,15101239507),(851,3514715),(852,626470506182420864441274138753),(854,1094504467595583658),(855,96768768532615),(856,3514721),(857,316944992623171196288982704190),(858,27808651518889292021841934),(860,1010270902270495160034423898162),(861,3383655),(863,3449191),(864,3481959),(867,34760749866534888649719855),(869,1139540462124204220),(870,2973999),(875,6936809415833072724191381408628742),(877,38689205305888334693007386),(879,76171219020333936612565192),(881,76473487395749536770457777),(882,1008923428546789520),(883,14832836817),(884,12987016787981905813536),(885,2616718075720597477497947250090026),(886,8633913992795529773222),(888,4612194984014522073136),(891,4317051569790144544820),(893,96718788228419618752167965),(894,1080943082922844193),(895,4908922545916147892858507464523802),(896,8634058125027579388042),(898,8929210537655118823611),(899,576493741612023834),(900,1053944579802652841),(901,26599578134329822517215302),(902,27918336062),(903,28186771518),(904,28455206974),(905,28723642430),(906,14362558610),(908,1080969473349263407),(912,1139516821147680944),(920,1008901984511967265),(924,562985691509030944),(933,78624410157102),(934,1062978719843836079),(935,1053968763755814951),(939,963872581348958266),(954,73148646198845036336513074),(957,7505090787060779112545627602010162),(958,6937153602761000305435512970862614),(961,8634112177563386011744),(963,4442229027421021012352150330933270),(966,6774919088359793276237139554197518),(969,827014676889565655717609332750),(970,7505090788874315469965556129333298),(971,12765845015779298992207),(975,111225898279994890608189487),(980,7342856270845887814182767992504394),(981,846824135148410040490903928919),(986,1085491219147604110),(992,131957033541800),(994,9298239962829606887517),(997,8855446057364291846193),(998,100949475365906288218857546),(999,1085496718383653069),(1000,1139531664957317277),(1001,123708951339183),(1002,4722659250934311682080),(1003,1058459725644046478),(1004,981870486714064929),(1005,37782879876059936313393181),(1006,576523978181787674),(1007,72543149811950203609530400),(1008,4722803380417380991008),(1009,2892091),(1010,38689869460746876463071270),(1011,1058466873409667279),(1012,1085491220087242909),(1013,13892903047),(1014,9298244509318241452204),(1015,6510092336),(1016,37480722275694266527842348),(1017,1058448728514674830),(1018,1360143715536330794),(1019,316941969902739739749866799121),(1020,1139534415212961996),(1021,11806425149669892284448),(1022,1204366),(1023,11142315338119512449038),(1024,1094477525801844870),(1025,139104395993307),(1026,70730204160225930347110542),(1027,106115355795602),(1028,123154966519841),(1029,1139543212648366288),(1030,9335038895728836690060),(1031,123709823869082),(1032,1139543212648317130),(1033,132504104665263),(1034,132506252411087),(1035,128657558978707),(1036,13892968602),(1037,12359597778403638689806),(1038,11806479192865622065184),(1039,827016490425324027076103684110),(1040,29319845686888028321480733),(1041,3481935),(1042,139104395993304),(1043,5132048863433349210006662137102540),(1044,132506587996365),(1045,3416379),(1046,10537361542),(1047,221207),(1048,132506990420137),(1049,139103322177743),(1050,1040449725382910154),(1051,1013431426891784399),(1052,139103322218696),(1053,1135039063399211201),(1054,626470808745980225565427663021),(1055,123709555286161),(1056,139103322202266),(1057,3481903),(1058,864771402401169472),(1059,76473450488742894693056641),(1060,11437850554516153614351),(1061,968387732895359118),(1062,123709286916303),(1063,123709555286215),(1064,14698111110),(1065,103916332499115),(1066,576517380373864462),(1067,2810191),(1068,106114617548957),(1069,139101174358189),(1070,139103053766856),(1071,113811198787734),(1072,869293696008708268),(1073,7121294495597676847276),(1074,14698537099),(1075,13893066891),(1076,106114953126063),(1077,113811266068650),(1078,120409073827982),(1079,12550627462),(1080,96217603424395),(1081,102816082477195),(1082,1139543212648267957),(1083,96768768688143),(1084,27717009467),(1085,2213875028713502097430),(1086,14698602643),(1087,1035951066040360999),(1088,3416411),(1089,284754017687192385712879280150),(1090,139100906021032),(1091,1085466478122492076),(1092,16913268865),(1093,16107962497),(1094,1044962122310148135),(1095,132504104575133),(1096,139104395731117),(1097,4722803382616404246560),(1098,103915594293390),(1099,1135009371148263485),(1100,8486340029205837258813),(1101,4722848401019082498074),(1102,9298212941231439749181),(1103,111225787599529898595065903),(1104,1085497268004847784),(1105,626470506293150879476965040257),(1106,113813011087535),(1107,16443211961),(1108,1040445877024571527),(1109,188431),(1110,96718788228417968880746513),(1111,3449203),(1113,70730204160225930346872970),(1114,70730204196259672953536647),(1116,8634062630277010899082),(1117,7895976663756162818182),(1118,1035947767102824487),(1119,123709488234700),(1120,968387732895285383),(1121,9298010295746184970396),(1122,118207634555014),(1123,14429642890),(1124,113812742193233),(1125,131949046661206),(1126,102816753819802),(1127,5111761502069503500065462410526762),(1128,120410952777862),(1129,38989923943113869064716302),(1130,8633918497494601515146),(1131,2176945508470663233542),(1132,1918659564040838266886),(1134,3416435),(1135,70730241089747271422206090),(1136,14429937811),(1137,1261591),(1138,1761382),(1139,835670),(1140,91277847263391892178780174),(1141,15436791923),(1142,1892438),(1143,933974),(1144,14362534027),(1145,14698127502),(1147,117658080100491),(1148,13356040359),(1149,114363102060679),(1150,963883581633151120),(1151,120406926246022),(1152,8633913992245169733770),(1153,65894353303304627207504016),(1154,91819019976842),(1155,120409074057386),(1156,32340979549720044529565710),(1157,76170591763467142023053466),(1158,132505379938511),(1160,13355827335),(1161,13893189767),(1162,1612345298024710191),(1163,13892763783),(1164,129207784136843),(1165,1058466322848465038),(1166,72846488503903778604712080),(1167,8855419053355559501905),(1168,1139543212648317098),(1169,93468018663463),(1170,1032518465439183130984138104858),(1171,2213875032012842385434),(1172,1139544862318485724),(1173,1139534415548350609),(1174,14698029195),(1175,1139531116342493384),(1176,986406529451647123),(1177,109411541598346),(1178,134706416525492),(1179,73146911975209734174367873),(1181,96218677321870),(1182,1035924132972388494),(1183,8633913992245169840270),(1184,1396217599444803643),(1185,1414193508939948058),(1186,109411771653779054783848495),(1187,3416427),(1188,34760602292582298973306927),(1189,986406529451376782),(1190,8966176089445030813894),(1192,9298244509316563935374),(1193,1053958323832209555),(1194,4722848401019082522671),(1195,1085497268072218825),(1197,1080987069696835665),(1198,1612416766616289350),(1199,1058466322848080019),(1200,9298240006267967348906),(1201,91276519097812537777111047),(1202,14020088508102268911676),(1203,113810661916807),(1204,1094495120404332698),(1205,103367400792108542871592982),(1206,1058469622188753101),(1207,7084252354570109820987),(1208,121510599155912),(1209,114363102478511),(1210,120410617782426),(1211,1085497268005109960),(1212,123709622509772),(1213,995414828620832910),(1214,1085491220020134100),(1215,123709890977992),(1216,8634112159971199967296),(1217,76473413541208253613187216),(1218,38689611206323248063561770),(1219,106394327491054646451732512),(1220,12953518129),(1221,106115288662184),(1222,12953493680),(1223,1080970026058891408),(1224,7674746360701251584139),(1225,1139543212648112304),(1226,1080990361922691111),(1227,12953551028),(1228,132506252378321),(1229,10335953035),(1230,1139544862318485692),(1231,15101247693),(1232,13892968595),(1233,12349448321),(1234,15101296841),(1235,139104059367485),(1236,139104060383445),(1237,11585037196439035723823),(1238,117661905379462),(1239,977398780709625990),(1240,14698537135),(1241,1139544861244612796),(1242,123709823754385),(1243,576494840922390550),(1244,4722780864068645797914),(1245,4722659247634904252433),(1246,1859799),(1247,27506161805062804009533446),(1248,12617973889),(1249,96718677547956825762299933),(1250,1135037413930541228),(1251,120409141239986),(1252,8670992152169519997106),(1253,1085497268139204777),(1254,34155954825249611701411857),(1255,13356005721448725102666),(1256,9298244509318241820880),(1257,1139540460647653546),(1258,1085491220086915229),(1259,114363102093451),(1260,1139539913509396685),(1261,1139539913509298381),(1262,38991104701387015081836566),(1263,139101174431901),(1264,96719378807960052785602592),(1265,8486515704233438339277),(1266,113809789468811),(1268,1504253408134668358),(1269,67707889543612267416240161),(1270,1008927827197239452),(1271,9335137995265295384776),(1272,12953452601),(1273,1139534415481356442),(1274,132505111371945),(1275,15101239504),(1277,576494840519639062),(1278,8486466158589753508040),(1279,8043428983966091452445),(1280,129758143275051),(1281,8671005660219488985293),(1282,792320314938127972792055300143),(1283,1139544312226996437),(1284,623994324019996184319509495980),(1285,9335147007963584798933),(1286,1139544312227045589),(1287,123158188392481),(1288,132504104632497),(1289,106115422896285),(1291,13624287371),(1292,1228939),(1293,62266099870727869073277062),(1294,11806492703664705503264),(1295,8634058125577939419334),(1296,127007553347719),(1297,9335151511563212128465),(1298,9335151511563212128460),(1299,139100771729565),(1300,26297235985448724523532298),(1301,106114483200145),(1302,8929282601847367581901),(1303,195164521971718),(1304,123709487816849),(1305,1053937981860438159),(1306,981886983818403975),(1307,7084252335878412132379),(1308,131957033410728),(1309,9335137996364538454189),(1310,12952510513),(1311,1139544311152943261),(1312,106394327572128235501838368),(1313,1089974476467503274),(1314,114361021366381),(1315,767614105377039136410004799502),(1316,579425459774628592790428836040),(1317,1040428282691272873),(1318,131951059673167),(1319,106115489988665),(1320,106115489013809),(1321,188022998622290),(1322,792729753094414482),(1323,27506272508047443628711954),(1324,76473450479738995382894798),(1325,3911169165215450349574),(1326,14429593735),(1327,132504104689837),(1328,1139534415615697111),(1329,8855446074952719515680),(1330,119854485659731),(1331,139103053611165),(1332,76473450484245341574242449),(1333,12618554794363857715222),(1334,1139543762471190745),(1335,1441257440384892988),(1336,132504104698001),(1337,111838699712602522761609266),(1338,132506990485703),(1339,132506990485680),(1340,1085495067505336465),(1341,103366643761299),(1342,12765561280206010277917),(1343,869293696008683665),(1344,222108463186019),(1345,76473487400244890865991861),(1347,198465338834984),(1348,14698373270),(1349,129207382007947),(1350,1139516821147566234),(1351,132506990739537),(1352,133053592002706),(1353,1090000314990542987),(1354,1089973925570625682),(1356,139103322177681),(1357,4722659250934043246624),(1358,8929215044004330766538),(1359,132506252443860),(1361,1139543762806776013),(1362,8633945524590796488878),(1363,1058452027854921882),(1364,132506252443863),(1365,73148720008360226878767308),(1366,9298244509318174605513),(1367,1139543212648308937),(1368,139103322112157),(1369,837748702038147105),(1370,747786514375157155654841786382),(1371,8634062628076712550547),(1372,846779544618819726),(1373,7084346957107501006992),(1374,9335137998015416770772),(1375,8892393620597372199057),(1376,16913399937),(1377,139104597278893),(1378,130306826453197),(1379,8670956116774760267930),(1380,1139543762806472877),(1381,195166803951656),(1382,13892796561),(1383,13892722715),(1384,8486479672687237652682),(1385,1058466323519627468),(1386,8670987639222433071242),(1387,9335137998014544224463),(1388,9335142492817743012045),(1389,1666400589322141749),(1390,12617908353),(1392,129206576603275),(1393,1085473625149415592),(1394,1139543212648243404),(1395,13893157003),(1396,1085497268072095913),(1397,1094477525197996179),(1398,1035907082286850064),(1399,13355924648406880313355),(1400,114363102445713),(1401,9298240006267967250602),(1402,123708951306375),(1403,12618090910408166268950),(1404,12618090910408166268998),(1405,842269349062525062),(1406,12885418031),(1407,1892466),(1408,8634089656273358946511),(1409,139104395993295),(1410,139103322202320),(1411,4722659250934311747616),(1412,1139544311153041589),(1413,1139544312226742453),(1414,1634850650502807566),(1415,1085495068377948360),(1417,134703127953589),(1418,8265123232005697019962),(1419,28724166703),(1420,13892763793),(1421,8965964399368870363290),(1422,4722659249284238802973),(1423,1062978718568669323),(1424,114852675792881974466011165),(1425,1747432393037717551),(1426,123709890822301),(1427,1819489987075645487),(1428,120410617757883),(1429,102816485294234),(1430,1139540463198052540),(1431,1058459725174530187),(1432,1035924132972314758),(1433,139102986346675),(1434,73450877460084016599351430),(1435,1085463728604979342),(1436,12550643854),(1437,120411087610010),(1438,114363102445743),(1439,9003065076741266096306),(1440,198094285300995605387404460046),(1441,9335137998015416565948),(1442,134704738779336),(1443,8670987648019868237962),(1444,123709823770769),(1445,1094478076094660755),(1446,106115221594269),(1447,13355901074),(1448,3874275667175044186156),(1449,96218677100583),(1450,1139531116342476954),(1451,1085481323207401670),(1453,1008911882129981473),(1454,12617998490),(1455,76473450479738993235148974),(1456,15975159617400802197518),(1457,9298194926832661831741),(1458,8265082710607321956496),(1459,4722659243236253761558),(1460,118207299043466),(1461,98416425255046),(1462,70730646787495461475434630),(1463,1089973925906169995),(1464,14429839495),(1465,1932094823784333338),(1466,106115489996969),(1467,5132043908952961355352514464432300),(1468,594273484292653350436249206846),(1469,6125881982250684735367682497757198),(1470,139101174399133),(1471,4722645732437975711782),(1472,1396179110363332646),(1473,1441214007527989280),(1474,626465669777949941297994408065),(1475,76171182131347188388020378),(1476,139102919409821),(1477,188022394642514),(1478,1013431426153570446),(1479,123708950847630),(1480,15101190289),(1481,131954281152569),(1482,76170628665970186084024476),(1483,9298172442926902804636),(1484,13892796551),(1485,1049465171377447046),(1486,981902378994466958),(1487,10537255051),(1488,13355929156955920621615),(1489,76473450479738995181469876),(1490,12322888959833724805134),(1491,111225898279992691517685777),(1492,12987070831177165439005),(1493,1085496717980688557),(1494,12322934001327489499150),(1495,120409141239978),(1496,123709018464398),(1497,11745280135),(1499,117661636968587),(1500,129205234262155),(1501,139103322202299),(1502,133055739748507),(1503,1139543762470928564),(1504,11745247375),(1505,14362460294),(1507,8486466157489234174016),(1509,101716571013289),(1511,995415378779332754),(1512,9335137998015282348220),(1513,1139543212312354989),(1514,842269349196808334),(1515,833262149740863630),(1516,15033114711),(1517,1008891537675518010),(1518,1085495068646342832),(1519,12886425663),(1520,8264979100320718872634),(1521,37783101309046415067316241),(1522,1139543212648366256),(1523,1035929630933377194),(1524,63),(1525,1761394),(1526,14429692051),(1527,118209245323407),(1528,8633913997743332073614),(1529,118209245298823),(1530,1080981022584717456),(1531,15034138713),(1532,14429937839),(1533,963883576465236046),(1535,96768768655499),(1537,1425471),(1539,53199082445646305766228104),(1540,128104850071694),(1542,8634058125027780444298),(1543,98416626581638),(1544,12550561934),(1545,14429839517),(1546,846779546430816403),(1547,8523238031402606968974),(1548,9298167934925336166493),(1549,71032730812578761746538634),(1551,1135013221453136028),(1552,15101198425),(1553,1572927),(1554,1013430877001801935),(1556,1058470170803527855),(1557,9003105611336935686322),(1559,1053969871657287846),(1560,68009899714159784504950952),(1562,436884901942657053),(1563,1080994218401956011),(1564,6774785364839402055363476773617711),(1565,1103488024195801264),(1566,579425458741466788581682282634),(1567,851277098341736590),(1568,13208386729564038815782),(1570,5111677298569826727285816451121184),(1571,13892821131),(1572,12322906976431257542670),(1573,13208337187767973437487),(1574,4746653365566915461945481910894726),(1575,1089974476467544234),(1576,864776896872185889),(1577,96768768565387),(1578,11745337483),(1579,8707921672960638042284),(1580,82209907568657338397237255),(1581,123709018415241),(1582,5756032738067560767504),(1583,11745280145),(1584,1058466322848489614),(1585,86321730297995),(1586,16980074653),(1587,1932092624492707862),(1588,13355924648408021327914),(1589,103366643605651),(1590,8633923006042299809964),(1591,1013431426757615773),(1592,846779545692487814),(1593,119857237434461),(1594,1040437628540108969),(1595,8671010152272834715817),(1596,1396179110363332630),(1597,1139513522210095258),(1598,63145347830456800377835441619514777626),(1599,846779546028318867),(1600,1035941169227751463),(1601,8265123242997524987979),(1602,1139516821147631786),(1605,1008892088102420513),(1606,4612194960923368480800),(1607,15435423783),(1608,1085495067438088337),(1609,38689205305889983759122461),(1611,14698127495),(1612,106393072833234457305251872),(1613,11437373172956323430419),(1614,827014676888993628745944915982),(1615,1008911880117420065),(1616,508942496047685664),(1617,106115489980561),(1618,139101174341777),(1619,576523978249035802),(1620,12617998493),(1621,1058470171944280203),(1622,11745312913),(1623,1914089222441812010),(1625,932341891634380939),(1626,10537279627),(1627,12953542813),(1628,106115221545105),(1629,1085497267669303441),(1630,132503232192687),(1631,995415378242396303),(1632,139101174399149),(1633,8634112174271025766570),(1634,871585958027251672001020698656),(1636,9335137998015349202993),(1637,9335137990317962666160),(1639,31133455813279749587197974),(1640,76171219020328988810092713),(1641,8043744288722673426583),(1642,9335137971074227364009),(1643,76473450290565817780527273),(1644,8486340029207381065789),(1645,8707921672962785812686),(1646,891425031278863904390959751208),(1647,132506252345520),(1648,132506252083345),(1650,1085495618402189489),(1651,1139543212648169648),(1652,7504798597241389314228625806295080),(1653,139101174210617),(1654,91281020652813374028300302),(1655,960732746783191983022968004646),(1656,316950432936816307374328774703),(1657,132506252443793),(1658,129206173704365),(1660,111829881547431942942285874),(1661,1139543212715114672),(1662,76473524293741836055969961),(1663,13429788193594314154028),(1664,1085494517279621265),(1665,1035924683063902376),(1666,138553095626845),(1667,106114617548942),(1668,932341891634348167),(1669,13208332681419566997551),(1670,932341341542989959),(1671,138548934877277),(1672,1085497264380387409),(1673,131947905556497),(1674,264937001981565755049950396422),(1676,1572921),(1677,139102986444957),(1678,139104126632042),(1679,8892393607402762928297),(1680,7600923328665922953231),(1681,9298140877039728304161),(1682,9298239962829606625341),(1683,86321461862534),(1684,32038674240282247750041606),(1685,11142603570144864419854),(1686,123709823869115),(1687,134702188298408),(1688,128655344123947),(1689,55501394696099266384638696305165983758),(1691,8855491110951476633678),(1692,1139540462795194525),(1693,13651108582384393183291),(1694,9298244509318241558704),(1695,1824007880823758854),(1696,8043645193034236928064),(1697,98967926169768),(1698,4722830397065933479947),(1699,13208386729564038815791),(1700,1085495067773886640),(1701,139101174472872),(1702,128655343083563),(1703,1139543209829441713),(1704,9335151511563211907253),(1705,1058448728514699406),(1706,8855491099955487432747),(1707,8855364976073895190575),(1708,106115422855313),(1709,9335137998015349399721),(1711,4722848400468722704410),(1712,85771571437601),(1713,9298086840441269624910),(1714,138544975421531),(1715,963856088674541596),(1716,106114953126033),(1717,123709018407069),(1718,6125881977415719326687508350492710),(1719,113259361722383),(1720,123709421125832),(1721,8855450582958313373840),(1724,27506088022592307956236302),(1725,9335142496114868387997),(1726,1540350375411367958),(1727,8486484144393913065499),(1728,8855473062466562695215),(1729,8855085735304879267855),(1730,1414234198319259698),(1731,119853277749277),(1732,1139539363686260893),(1733,864770299802419233),(1734,132505111371949),(1735,76473487400253688703828142),(1736,72846414743955678869184710),(1737,8486430074260350001227),(1738,1035945575932190859),(1739,7342742365850772844723108072390698),(1740,1085497816351514805),(1741,9335147004664445804751),(1742,14698381499),(1743,12885426239),(1744,9335110970919221928151),(1745,14429667463),(1746,119857236893723),(1747,38689869393186286123597850),(1748,85771571175457),(1749,9335137998014946844841),(1750,995415378242396298),(1751,1099002567986659442),(1752,117658080133254),(1753,4722875446807511941168),(1754,93469629595694),(1755,111225898279994890541080593),(1756,1080966172868739123),(1757,15827788350986566361114),(1758,1932092074401251350),(1761,38689795484596856347287584),(1762,106115490021547),(1763,1085497266461343889),(1764,1085495616254468272),(1765,12550643847),(1766,1085494517749383337),(1767,133605696577665),(1769,12765583798203610259485),(1771,96768768655505),(1772,9335137995815923720368),(1773,1089977225313738922),(1774,995409880751382726),(1775,1837521980254511180),(1778,4722803380417380966432),(1779,6936809416135599331503817682403334),(1780,9298212941231439978587),(1781,869298094256554152),(1782,1139543212312363181),(1783,1085494515534741673),(1784,119859653066809),(1785,8634062628076712738963),(1786,1139543212648169641),(1787,139101174456477),(1788,423399674866911210705611251726),(1789,1135030261869674529),(1790,188022998622278),(1791,7505090787060779112545626662371378),(1792,72544183090809514660061227),(1793,138553096110173),(1794,554653357373225287032911642656),(1797,792354167775662746055056154656),(1798,1008892084880941089),(1799,8634112156672665083962),(1800,11142315362309506465839),(1801,1932087675817869326),(1802,73450914353572713774268550),(1803,116008611299462),(1804,1035951066443358295)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546959,get4 s2546959 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546959 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x228c2fa83d7108d 0xa641978d4b064e 0xa620acc1590f12 0x9d44e043279a96) (w 0x15cc2ea87b70d8e 0xec619783270f7a 0x33ac3a2461f91d6 0x2fdc441869d0d33)) (q (w 0x1a7614c879901a2 0x146c194815d0a1d 0x2b6448683171442 0x187c34e87a10946) (w 0x7442cc84f70762 0x19640ac848b0f12 0x2944138415d865e 0x1a84328865f0fea))) (q (q (w 0x170c59f83f50886 0x373c0a780d1028e 0x174c3db879917ee 0x2dc0bc85fb0ba2) (w 0x19641978299064e 0x57455287628763 0x2dc0e883b10f8e 0x5761978299064e)) (q (w 0x146c19481730b29 0x5ce251885d121a 0xcb2194c30318d9 0x35221d8c2990ba6) (w 0xc1459f81810852 0xa6411185ad0bd2 0x10cc2148b3e8947 0x17442518593121a)))) (q (q (q (w 0x10a614c82230ba6 0x53c15485010ec5 0x6043db86cb0e42 0x2ba42c98a770a22) (w 0x128e14c82231396 0x1e645fb85d70f41 0x25243db85d502e6 0xc1463682750ec6)) (q (w 0x1ef425185490b5a 0x1f1c14c82230282 0x5640ae842909ee 0x2dc19786590f12) (w 0x2efa0acc1d102f2 0x25a43d0415d8b32 0x3124071879906ae 0x1a4c14a8ba50742))) (q (q (w 0x774324864f1056 0xedc1f2872d00d6 0xa620b9c14f0bf6 0x102c3d044299062) (w 0x17044a385b5128a 0x147c62589ef0d7a 0xa6411185950a22 0xd6c3d044a389f2)) (q (w 0x2fdc1fa840b0e16 0xedc0b985c10b6a 0x174c3cc831d0946 0x1ef40ac80b702f2) (w 0x13cc19784290a92 0x2fdc209417389f2 0x88c56e44a387ea 0x5cc3b145018532))))) (q (q (q (q (w 0xcbc28082a9058a 0x17443db41738532 0x14ca0b9c1730a3f 0x22341d145d7961a) (w 0x24b460345e99212 0x1ac396830b02fe 0x37341db85e900c2 0x13a43d087b70a3a)) (q (w 0x208c2278531128a 0x1d8c11c82910cce 0x50415482c505b2 0x14c228ec2990446) (w 0x53c27481dd0d9a 0x147428045e98bf6 0x15240b987c709ee 0x1ef40ac81790852))) (q (q (w 0x21744234173865e 0x234a214c3270d96 0xc143b182750472 0x30bc2ea8149065a) (w 0xd1c19385e90f6e 0x175c1ad87a10852 0x1ef40ac8179076e 0x140619781730532)) (q (w 0x1edc0a7881b1749 0x1f1c2e987990ba2 0xedc2fd86450a02 0x1d8a280c15902f2) (w 0xcb40a480d1069a 0x1edc2ea850f0f32 0x186c3e384f70bd2 0x7640a3864b0b86)))) (q (q (q (w 0x17c467d81f1043a 0xd1c19385fb0a02 0x175c1ad87a10852 0x1ef40ac8179076e) (w 0xd3c19781730532 0x175c1ad87a10852 0x1ef40ac8179076e 0x16d21a6c32f02e6)) (q (w 0x28ec0a385c30946 0x174c3cc8c4b0a22 0x1f1c325869b0d7e 0x1edc0a785e903ba) (w 0x2dc0bc85fb09e6 0xa640b987bd02b2 0x286a1a7c34d065e 0x19540028007017a))) (q (q (w 0x8e414b80e30912 0xcb42e887630f8e 0xd5c1ad85d50f42 0x192441589470a66) (w 0x165453c81f103b2 0x5e40e885fb0a36 0xa643de81590736 0x10a61a7834d065e)) (q (w 0x122c251c3fd08e5 0x164c2ea88470f32 0x194435381d903e2 0xd6c29986d50da6) (w 0xc0c35445018bf6 0x166428087a110ba 0xcbc3de815902f2 0xd3c21481730532)))))) (q (q (q (q (q (w 0xd361a78aff069a 0x1ac56e82270e59 0xff4476434f8532 0x1f1c2fa848b08e6) (w 0x2c2c54187a106b6 0x8740a387bd12ae 0x1d8a214c299064e 0x17c42db8c6d0dd6)) (q (w 0x74421487b709d2 0x192444087bd016e 0x5e42fd81f103b2 0x8740a38b0b0f8e) (w 0x5641a7834d0a92 0xcbc14c8173064e 0x8e463687628853 0x14a42f885b70b46))) (q (q (w 0x1f1c21483b71682 0x51c32488dd1616 0x17ec0f8821d03b2 0x1ef405b817903a2) (w 0xc9c1a7834d0a92 0xa64197815902e6 0x17c461d81468853 0x166414c83270606)) (q (w 0x2c2c44881468a03 0x152421485010f8e 0x5cc193834f069a 0x5ce0ac8299065e) (w 0x2c2c1a6cdeb0531 0x140608481248853 0xa645858ae30851 0x30ac06088fc8853)))) (q (q (q (w 0x51c2e18b090ba6 0xa6405b81d1044e 0x5641cd84290ace 0x3043354429865e) (w 0x12b42e98c2b082a 0x2dc2e18b091366 0xd3419781730532 0x149448140c18852)) (q (w 0x31b4322839b1562 0x89c2b381d1016e 0xcbc0ac817315ba 0x171c413434d8532) (w 0x127c4d984df12f2 0x2b743228147069a 0xe6c19785670aca 0xd36060817302b2))) (q (q (w 0x2cb42f883990b99 0xd3414c832f02e6 0x2aa448140c18182 0xcbc6a580c0869b) (w 0x266468f40c18532 0x5cc25685ad1072 0xa6419780c10446 0x744679834c8733)) (q (w 0xb140b981590736 0xcbc1cc829905b2 0x56619781731006 0x2b72063c0c70f8d) (w 0xa64060822302b2 0x56646b82908183 0x38c07388410f41 0x2c4c0a341739116))))) (q (q (q (q (w 0x1fd21a6c299065f 0x210c30d81dd1092 0x5cc14a86670cca 0xec43b181790bf6) (w 0x222c14c8d890e8a 0x3042e887b7029e 0xaa45ba8adc8733 0xe663e382990732)) (q (w 0x51a20ac5c31aa1 0xa6406084151982 0x143a1ccc3990f8e 0xc2c3db817d169e) (w 0x9cc13a8149029e 0xa5c332861b18f2 0x49409380e3019e 0x5e42fd80610ffa))) (q (q (w 0x1d8c11c859909ee 0x74405b81410b36 0x1e62214c2990732 0x31e42ea84df81a2) (w 0x7c43db830b04ea 0x186c0ee81d9029e 0x17ec33386651086 0x166c3b1839902f2)) (q (w 0xa640e880b70282 0x5cc14b44298852 0x8e40bc87450852 0x2dc0a0859b0ec6) (w 0x3041cc829903a2 0x222c14c81431af6 0x2de1cc85990182 0xc1c1a682611079)))) (q (q (q (w 0xc240f3888b0532 0xc9c1cc85990532 0x140205bc0c1016e 0x2dc56041798ffa) (w 0x22bc67440b78182 0x79e12b83048183 0x17ec328865f148d 0xa144d142618532)) (q (w 0x20543c44297828e 0x110c2238457063a 0x25345cb43059582 0x140c3c4831907b6) (w 0xfd42da84e71a16 0x174c47787b7060a 0x1d8c11c87c70ba2 0xc1c5a682bf04ca))) (q (q (w 0x9cc138822f04ea 0xa6456080b70bf6 0x99635f869b0c36 0xf6c2e9858b1555) (w 0x2aa4414828d117e 0x3443cc85d51582 0x263405b864b04ca 0x16f43c442658532)) (q (w 0x9940ed806100d6 0x26340f882270e5a 0x99656082990bf6 0xc1614c82d315b9) (w 0x2dc43a8aaf1071 0x319a214c2650733 0x9c42da865d07ea 0x17ec183827504ae))))))) (q (q (q (q (q (q (w 0x1e22280c2990f32 0x139c29b8ad1199e 0x2c2c2e887b70a02 0x1d8c44187c70b86) (w 0x115c3cc832d01a2 0x30c43a2883f117e 0x12b425a88390f42 0x51424584b1093e)) (q (w 0x10a411682d3016e 0xa64132830503a2 0x10a411682d31256 0xa64132830503a2) (w 0xa641138cba845b 0xc161138ce084cb 0x10a62c3858919bd 0x162c27283491ae1))) (q (q (w 0xa6428785d5131a 0x1d8c15f82a08a03 0x147614c822f0472 0x152294cd990531) (w 0x168c3a280e30bb6 0x18cc46e84a10912 0xfd432e86570f42 0x14744ee826f0992)) (q (w 0x115c3cc872d01a2 0x138c27288bf14f2 0x122c3e482990bf6 0x1e8228ec52909c6) (w 0x115c21384c90906 0x2a7c55484e10f32 0xa4c33086308993 0x1d8c47e80e300aa)))) (q (q (q (w 0xc1c3a282a9057e 0x29e4186872d169a 0xa6421684dd12f2 0xc3624580b703a2) (w 0x13241868d9909c9 0x147413a826904ce 0xa6428084e70a6e 0x1edc0a6814b0292)) (q (w 0x15741cc822d029e 0x1402133c429016e 0x52413385390852 0x8b40a787b7016e) (w 0x8b40a787b715fe 0x26342c68d7084cf 0x53c3db851b0baa 0x2cc14942698532))) (q (q (w 0x6342ed813f0c2a 0x7642d385a3030e 0x1a34328862111ba 0x150a059c5fb0d2a) (w 0x2cc1d083570352 0x8e405b81d109ce 0x92c62b87c70ec6 0x17443e4814d0296)) (q (w 0x7440a2814f0f6e 0x1e241db859103e2 0x9a42c783db1ade 0x99c132822d0732) (w 0xd5c6fc40b3816e 0x1e82186c53f0a82 0x220463980e308ea 0x192408f88cd0e0a))))) (q (q (q (q (w 0x69c0ec805d060e 0x5142fd81850a7a 0xafc0f887c70f92 0x2dc47387b70baa) (w 0xc346ed814f0532 0x1e246b780b3057e 0x7c41db83db1332 0x9a43e785910b1e)) (q (w 0x1edc13385d104ca 0xa642fd8399029e 0xcb2059c22d016e 0x99e14c82658baa) (w 0x3443a28c211105 0x1e8424584b516ee 0x26cc2f987c70f32 0xa641a685d10baa))) (q (q (w 0x1d8c193814503a2 0x8b40a787b704ce 0x2ce14b80b31582 0xb82116c23b1a51) (w 0x151c4ea8dad00a2 0xf84554828d0ba6 0x8b2028ccdf07b6 0x1edc2e887c71286)) (q (w 0xe8c293831f063a 0x76c0ee804303ea 0x1a54421882b0742 0x9c4130865b0cae) (w 0x1e6447e80d101c6 0xc2c13a81d10bf6 0xf6c3c4806b076e 0x88c670872d19be)))) (q (q (q (w 0x2dc56080b30532 0x2414e8da2845b 0xb842a888e100a2 0x8bc1168aa913aa) (w 0x88c05b81410286 0xa6415480b31582 0x8b653285a680a3 0x1f1c49b84e7120e)) (q (w 0xa4c2e8850f0ec6 0x23f418e80e30f6e 0xd5c18c85470f32 0x20ac46e83a10746) (w 0x196c32b81851046 0x17ec028826d11a6 0x5d413a82a903a2 0x1ac1db830b0302))) (q (q (w 0x1cb466f83db0f12 0x2cc14c822319c2 0x8b2028c0b71582 0x132432b897f11ba) (w 0x8b656085fb04de 0x9861d1885714d5 0x26fc273823b0459 0x98418c831b0a1e)) (q (w 0x11bc1fe8d7906ae 0x40c170422d81a2 0x38c11687a101ea 0x50c0e8879911fa) (w 0xedc0ba82750282 0x106c185818107ce 0xf6c3c4806b1332 0x88c670872d19be)))))) (q (q (q (q (q (w 0x53456080b30532 0x53c3db85d10f8e 0x53c3db85d500a2 0x2b041118add00a2) (w 0x263a028c0b30532 0x356c0e88add0442 0xa6405b80b300a2 0x15244d48324845b)) (q (w 0x122c0df89a509c2 0x186402a818700ae 0x53413782790d72 0x21ec319861b115e) (w 0x199c334866501a2 0x1f1c4a187990472 0x1cb42e881730baa 0x149c2fd81f10442))) (q (q (w 0x1d8c27c85d902ca 0xb643a282a904ce 0x2cc0288d5b045a 0x101a02bc299016e) (w 0xa64185817304ea 0x17443cc87c701a2 0xaa413387630baa 0x15c11682d90e8a)) (q (w 0x2dc05980511ab6 0x2df414c40578532 0x193c2bc809e837f 0xbc27781db09fe) (w 0x1844396863700ce 0x1f0c0f8822111ae 0x1afc13882750616 0x149c14c85fb0c36)))) (q (q (q (w 0x8c40a78165016e 0xbe0c3818d0472 0x235c0ed80670e59 0x9d418581f10442) (w 0x6340b282990bf6 0x15ec4b1409f830e 0x18dc27784ff0a06 0x17ec3e188d70c22)) (q (w 0x8c40a780b70a4e 0x1b040c3818d0472 0x192c04f82710cb6 0x53c0b285fb005e) (w 0x196c3608d0a805f 0x16d4138878909ce 0x109c13a8b490f32 0xc2c25685d30b82))) (q (q (w 0x17ec1108b851532 0x14405981410532 0x27e02b87b7029e 0x210c13a89890fe9) (w 0xbc14a8667048e 0x1f1c04f872d0256 0x53c43d822f0472 0x5cc15480570f6e)) (q (w 0xa644cb82c50ec6 0x2cc0a181bf0e8a 0x210c676402f80a2 0x250c493866704ea) (w 0x1842e987c70472 0x33c0688799024e 0xb143b18173005e 0xa642fd89970552))))) (q (q (q (q (w 0x1d1402b87b7029e 0x2cc0a18051037e 0x33f416285e2805f 0xbc1118dab0c0a) (w 0xa64059805100ae 0x2042017c0b703a2 0x2d0c18b838d0a0a 0x156c2fa899d0866)) (q (w 0x2dc4458d5b064e 0x14601788890532 0x1bbc32888231a65 0xedc0f885fb0de6) (w 0x17243c4834f12ae 0x17d421980510a36 0x181410e81471616 0x356c193899d0ab6))) (q (q (w 0x222c4448299016e 0x99c3b14057805e 0x26742db85a30472 0x8740a38b0b0f8e) (w 0xa646ad83270c0a 0x222c05b88890ab6 0xc3202bc057005e 0x1e241a7805709ce)) (q (w 0x146c4ab85c9076e 0x10cc0a38b0b00a2 0x18144ce81f1043a 0x17ec6ad83270bea) (w 0x2dc444855b0532 0x1e82028c02f1116 0x2204071847f08ee 0x34bc62b86490ca6)))) (q (q (q (w 0x7c410e82230fea 0x17d4302899d0916 0x1edc2ad829903a2 0xd5c490818500a2) (w 0xbc444888b1022 0xb145af4057816e 0x2dc0e8829900ae 0x15e01788891116)) (q (w 0x39c14a8a0108ed 0x1d8c2458ccb0f42 0x88c15484f50762 0x1b0c35386c50c42) (w 0x352c4e5851109fe 0x53c44580b70ab6 0x1443db805709ce 0xbc44482d90e8a))) (q (q (w 0x34ac2a1409f8532 0x1cb43c48b6500d6 0x24a42e083e5121a 0x13fc3628651013e) (w 0x37d44e589930a22 0x156c2fd8d4b0446 0x53c44580b71112 0x139c14c802f0f6e)) (q (w 0x27e028805709ea 0x27c3028b0b1421 0x156c028805709ea 0x2dc017888b1112) (w 0x1874445402f8532 0x14614c802f0ea2 0x2b7410b820909b5 0x15e14c802f0ea2)))))))) (q (q (q (q (q (q (q (w 0x83c0a38111060d 0x1d4456e82170412 0xcba04fc299005e 0x1d4456e8209041e) (w 0x29f2059c299005e 0x18b44408c5907fe 0x1edc5d286950d1a 0x34434287c70ba2)) (q (w 0x1ad43cc835d06b2 0x1e241ba8a4d0a8e 0x5e403081e1011e 0x39c18382750952) (w 0x20e43a2833b0256 0x1e8424584b1096a 0x27c05989b30be6 0x14410a872d03e2))) (q (q (w 0x2b7410b80570ec6 0x14614c802f0ea2 0x144665849f1115 0x1d440478cbe80af) (w 0x2e9428f409f805e 0x34ec3c487c7149a 0x208c457808f0f32 0x199c33284e7137a)) (q (w 0x27c14a80610a7e 0x2e140b981ed030a 0x1d143d081751796 0xb6416b82a9064e) (w 0x1442f680570616 0xa640178751095a 0x33546ec88a080af 0xa64162802f0ea2)))) (q (q (q (w 0x1d8a04fc0510bda 0x144162809f00ae 0x222a02bc2990616 0xc2c02b814719aa) (w 0xb4c16b802f0ea2 0x15e14c8051058a 0x222a04fc5a90f8d 0xb5c0a382c519ae)) (q (w 0x144169802f0ea2 0xb1466b40b38532 0x14416982d7028e 0x2de14c802f0ea2) (w 0x2fd46b985d30649 0x5d40f6808f00fa 0x2dc18589a509c6 0xb5c02b81470166))) (q (q (w 0x144169802f0ea2 0x83c19340578532 0xbc3a880570167 0x1d4202bc29900a2) (w 0xa64028802f0166 0x142059c2990616 0x1c2405940b7864e 0x2dc02b8051058a)) (q (w 0x14614c802f0ea2 0x15e1848dc91a79 0xbc3a888131581 0x462059c0510532) (w 0x2441689d50196 0xfdc5ee8089183e 0xe043e7805d03da 0xfb40ba8bff0282))))) (q (q (q (q (w 0x85c05981810b2a 0x2b0414c802f0ea2 0xa5a059c0511112 0x1445608217131a) (w 0x2cc14c802f0ea2 0x146080863c805f 0x22ca059c20910c5 0x49c07f857f0052)) (q (w 0x35cc04788191786 0x51c12b89c706a2 0x82410a80b3060e 0xf1c4e640b3841e) (w 0x32e01785fe816f 0x23c49d41198cbe 0xa9c5b5885e82e7 0x6fe002800701f6))) (q (q (w 0x2254659808d0011 0x2cac1528147038e 0x7ba0b9c1bf02e6 0x5cc047886f0fd6) (w 0x6fe595860682e7 0xbc3de86910f41 0x20040448124841f 0x2a44116c2a7037e)) (q (w 0x31c4123c2a5000a 0xe1465e887684af 0x168c2ac85dd0f86 0x14bc117870f115e) (w 0x1c4422784e906b6 0x4b41fd4261805e 0x2a3416787770e8a 0x8fc3c482610f92)))) (q (q (q (w 0x95c15482470012 0x5cc11687c70f6e 0x22e43d04261805e 0x2406187bd04c2) (w 0x1f22130c173048e 0x104424585ed0bce 0x1841d2831d0f32 0x15240e781471aa6)) (q (w 0x30a460d874d06ae 0xf3c349870304c2 0x5cc3db87890e26 0x2411f822d09ea) (w 0xbc12b82a9048e 0x5ce15381bf016a 0x2cac15282cd028d 0x1e841fe88e6837f))) (q (q (w 0x51a116c17309f2 0x68c5958d5317aa 0xa9c0448c0e848f 0x91c04181a3048e) (w 0x986044886e84af 0xf1c522425784ae 0x1e841078985076e 0x48a133c02f0f7a)) (q (w 0x6140f08267156e 0x1e2413080b500c2 0x2240048257011e 0x99e03e872d0106) (w 0x30e45c80c3120d 0x1f245568d6b18e5 0x1f0c3d68def037e 0x1a041db83c7078a)))))) (q (q (q (q (q (w 0x30c3d0822d041e 0x99c0b98aeb0f8e 0x98405a87bd00c2 0x2412b808f0f12) (w 0x1f439680830112 0x2bac3e340c3805e 0x8b60178a04837f 0x36ca12bc02f0e25)) (q (w 0xc645354261805e 0x9a652b83a084cf 0x5b411c82770329 0xbc06789b682db) (w 0x8e40ea89fa832b 0xa3601782ef0fba 0xa5e576806b1901 0x1f1a14ccd830f09))) (q (q (w 0x103c3e3430d8d5a 0x90612087c68637 0x1f1a18fc5c50f8d 0x20043e343258b86) (w 0xcbe2cc84f6864f 0x1f1a1a6c5b10f8d 0x16bc3e3434f8b66 0xc060178300870b)) (q (w 0x92217dc02f05f5 0x166420c42498b32 0xe9601784d48733 0x1f1a1d8c5c10f8d) (w 0xbc2c143f78816 0xffe017858087f7 0x134a203c02f09ad 0xbc2f2440b805e)))) (q (q (q (w 0x90e12187c6881f 0x161217ec02f05f9 0x166427a4419805e 0x12a62cc89348853) (w 0x26da264c02f0c15 0x28343e344d3805e 0x135e50587c689ab 0x1c3a1e7c02f079d)) (q (w 0xbc38644db805e 0x13d6017871089bb 0x1f1a27bc02f0d01 0xbc2cf4501940e) (w 0x95601782548a3b 0x29b228fc5991539 0xbc43c45298b32 0x14e601787e08a5f))) (q (q (w 0x2dba2a8c02f16cd 0x16642e545598b32 0x15e62cc8bbc8acb 0xbb22bdc5eb0f8d) (w 0xbc3f242ed805e 0x160e5a587c68b03 0x2e9a2c2c02f0b41 0xbc58e4587805e)) (q (w 0x167e01788928b13 0x44a2d0c5991591 0x166437141138b32 0x16b601786628b53) (w 0x25522d7c02f18f9 0xbc3ea45b1805e 0xd9e2cc83668b67 0x2dfa2dac02f1925))))) (q (q (q (q (w 0xbc45645c1805e 0x171601788548b87 0x1b6a2e3c02f0bc1 0xbc38345c9805e) (w 0x80e01782028b97 0x3262262c02f0989 0xbc4c345cd805e 0x174e2cc8a428ba3)) (q (w 0x1a1a2ebc02f194d 0x166418145db8b32 0x17760178cc48607 0x2de22f0c02f1641) (w 0x166451645e3805e 0x41e2cc81068bcb 0x363a2f3c02f1375 0x166425345e98b32))) (q (q (w 0x17ae2cc8646894f 0x19322f6c02f0fed 0xbc50e45fb805e 0x94601782508bff) (w 0x2a42303cb1b0f8d 0xbc4dc460b8b32 0x187e59a87c68c3b 0x369a316c5991545)) (q (w 0x166420b4647805e 0x19262cc8c4e882f 0xb9a325c02f1535 0xbc55a42e7805e) (w 0x193e01787dc8c9b 0x278232bc02f0df5 0xbc1de4659805e 0x14d60178534877b)))) (q (q (q (w 0x2a4a32dc02f1309 0xbc6f246618b32 0x199601786b28cc7 0x15aa333c02f0f0d) (w 0xbc26c456b8b32 0x19a62cc8dfe89b3 0x1dd2335c5990ef5 0x166454a46818b32)) (q (w 0x10be2cc842e8d0b 0x3812343c02f1889 0xbc2d2468d805e 0x16ae2d587c68b4b) (w 0x1952174c02f05d1 0x16643ca46558b32 0x1a562cc86fe8d23 0x1f1a34ec02f0fbd))) (q (q (w 0x33f43e340f981f2 0x1ab658487c68d53 0x2c1a359ca3f0f8d 0xbc6db46b5805e) (w 0x1af60178d5e8d73 0x3512082c1050f8d 0x12dc3e346c3805e 0xa060178280896f)) (q (w 0x226a33ec67d0f8d 0xbc22446c5805e 0x1b1e0178dc28893 0x1f1a1dcc02f0771) (w 0xbc3cf46cd9c2a 0xeee01783ba8d9f 0x33c2368cd9b0f8d 0xbc0dc46d3805e))))))) (q (q (q (q (q (q (w 0x8d601782348373 0x1eaa017c02f08e1 0x2c2c3e344718b32 0xca62cc83288dab) (w 0x362a20ac4150f8d 0x361c3d645998276 0xc19887008db7 0x1dbc6cb876a8dc7)) (q (w 0x1bbe6a084ca8dd7 0xa9202bc21700ad 0x95a2c1c58315f6 0x1bce5f484951b76) (w 0x1ad237dcb710011 0x16bc14a46ff84fa 0x16be0738495056a 0x16bc382cc550e69))) (q (q (w 0x137438186a71056 0x1d4c5ef83cf04ae 0x694598470797f2 0x49a041c0030106) (w 0x175404181a5918e 0x1dac28e87348e17 0x1a9c415887d17da 0xf3c12b84dd0e06)) (q (w 0x2f7c3858bc117d6 0x1c2e5fc87530ef2 0x2db40948707118d 0x26c404786e30ed6) (w 0x3452371cbf90ee2 0x16ec0b480e502a2 0x31e42eb82730522 0x2fac11c868109d2)))) (q (q (q (w 0x1b043b8876f056a 0x186c26e882b09ea 0x1c143a98bdf09b6 0x2fe406788c7006e) (w 0x21c446f8008806f 0x175c5f5416997e6 0x16bc3b5816901c6 0xdc0778735056a)) (q (w 0x1c0c353882b0dc6 0x1dc41e7825709ba 0x1de45ef85d50e16 0x2faa01bcbf90ea6) (w 0x38c0f882510472 0x9f40048cad18a6 0x35c5fc836f1b52 0x315400440ef81b2))) (q (q (w 0x3be06b80d901de 0x49c03e8bef1b51 0x9f432540ef81de 0x94611c84d282d3) (w 0x1b8e27a84e9195d 0x32a382c7e3080d 0x1f6c39a47078ca2 0x19c2385c7710ece)) (q (w 0x1c1414a470d879e 0x1c1607382af0926 0x1c3e3af85810eb9 0xffe1fd8b5107fd) (w 0x1d72341c17d0d05 0x1a02388c75f1a8e 0x297400446818472 0x1c8652e8d268e27))))) (q (q (q (q (w 0x1dc23a6c6f50839 0x1af23bac76f1a8e 0x15e45f5477b8472 0x12c4235478788aa) (w 0x39e073864688d7 0x98a2b6c12f0ad9 0x136a1cac317072a 0x1e7e57b87958d36)) (q (w 0x375a29fc9bd0a7d 0x102a3d5c1570422 0x309427047c78d56 0x12cc1ea88be8f9f) (w 0xa421eac7cf164a 0x80c15b44b38506 0x1ddc3968ddf05fe 0xf3c26486710e8a))) (q (q (w 0x1eb215bc4cf193e 0x2ebc3b144cf8b3e 0x327c3a287770b12 0x87c10e8d43038e) (w 0x12ac0a0814503e2 0x21742b38a77093e 0x1f3e57f8dec8b13 0x159c2c485f5038e)) (q (w 0x1f561f58abe8b13 0xa423edc0e30bad 0x18843b182391a62 0x10a45e985e90196) (w 0xb3415483031846 0x12ca3eec5890b42 0x32c259c5d70c42 0xb3415483031846)))) (q (q (q (w 0x1d8c2c482390b42 0x1f7e2c485a1059a 0x16440e185050a81 0x71c3ef87dd0ace) (w 0x1e822c4c5890b42 0x197434f859195ee 0x2d6c5fb80d118f2 0x209444885890f32)) (q (w 0x1ddc09687448cbb 0x1f7e16e85a08fbb 0xd4c2cb81c70b41 0x1b9c216846b062e) (w 0x19742548ac30ace 0xb340ae446b828a 0x159c23584a9828a 0x19765fb89ea88d7))) (q (q (w 0x11ac3e7821d141d 0x87410f87ce843b 0x12d43ee421d88d6 0x159c2fa8891043a) (w 0x13544cc8592843b 0x71c611865d0ace 0x11ac10e82dd05ae 0xb743ee421d8b12)) (q (w 0x16845f542d785ae 0x346210ec21d05ae 0x87610e82d79122 0x11ae3b18e110f6d) (w 0x2fac2888c4b0f31 0x87c6e387d50f12 0x9dc70882bc8cbb 0x1cb42e181fb0406)))))) (q (q (q (q (q (w 0x194435f865d0cb2 0x180c06584db0cf2 0x1d443bb87bd0f6e 0x8740d885d917a6) (w 0x159c3ef84b70216 0x133a085cc2305ba 0x12dc3018957076e 0x159c2fa84b50916)) (q (w 0x1f7c10e810b05ba 0x1b0427a410b9846 0x24342c7851109fe 0x1cb464785ed0f12) (w 0xc3427387b70f5a 0x350c1ab87511242 0x181467a821f041a 0x5040a28c230216))) (q (q (w 0x12d424584b7043a 0x159c16e87df0bea 0xadc3b6410b9122 0x1d12101cc230c96) (w 0x107215bc59f0db6 0x186437a86c919ba 0xaf613b827b0c6a 0xc360a081991a05)) (q (w 0x17bc256848b099d 0x168c1c985b7062e 0x136c45784e7065e 0x28dc3b544cf876e) (w 0x133c49082828bdb 0xf244a1829114ee 0x168415481c70386 0x8742b382890472)))) (q (q (q (w 0x224461180cb0c42 0x71e2b384a90ec6 0x308c3bb8d190d69 0xf2610e88910507) (w 0x1974254c5e70e59 0x136c35f87770f6e 0x2f4c3a8821d1846 0x10cc4cc883912ae)) (q (w 0xf2415485f50be2 0x346444881c70ace 0x80c3cc44cf9122 0x7c410f82d717d6) (w 0x12f41bd83910b26 0x17c42458433099e 0x71c1e482a90bea 0x162410e810b1122))) (q (q (w 0xbea085c1b10ace 0x644154827b03ee 0x8bc119823b0542 0x100c0c841b1830a) (w 0x9b42d3827704f6 0x63c19087630362 0x13a40a78c690a06 0x1afc065865f0cf2)) (q (w 0x13d422784db115e 0x71e10b86048363 0x4e137801304d9 0x2f94101cd4f1339) (w 0x87e28b8008843b 0x134c3cf82390eb1 0xc86559875a85af 0xdee1758c031946))))) (q (q (q (q (w 0xb5c63c845f0eb5 0xdec065865f19d6 0x1e6416c832d01a2 0x1e7a16bc4b50956) (w 0xbac63c8df101be 0xbac3cc80d10232 0x12d416b84ab16b6 0x2fb439040df98ca)) (q (w 0x12d43b685990233 0x17a43d842d781be 0x1d444c7877b0b8a 0x7845a3811086f7) (w 0x1841bd8217011e 0x45a088c99703e2 0x44412f805d01c6 0x26f42ea8997050e))) (q (q (w 0x37dc1908b6905b2 0xb6418484b9096a 0x4644ef84ab17da 0xd84066411181be) (w 0x4440788b9f008a 0xb6406f8bed13be 0xa1e0ca8c628223 0x8e41438bed0e25)) (q (w 0x31945ad82eb04fa 0x37c08882d71012 0x4ec70640df896a 0x444628876c8223) (w 0x1f447881c88223 0x37c3ee428798be 0x191c417879e85af 0x25e414387991806)))) (q (q (q (w 0x2a64345835508ae 0x12b406f848b1072 0xa1e24f87a10962 0x1d12190c12b0e59) (w 0xa1e143832101be 0xc1c1b0c27509a5 0xf94263437b85a6 0xdec0a3803107b2)) (q (w 0x34439982eb0472 0x4bc3cc832d1ace 0x2342018c3130622 0x27b4496803114ba) (w 0x37c1438ca50916 0x29c42f1403185ae 0x16b41dd82a901ba 0x38c030807d0e62))) (q (q (w 0x48c09382eb0472 0x238406b87331632 0x5fc18540dd825e 0xdec0a382210146) (w 0x33c39982eb0472 0x49409380ff008e 0x297406e800900e6 0x27c206ec12f194a)) (q (w 0x197c0a38c790442 0xbac11c86a106f6 0x359c068873315ee 0x1cec06e8799065a) (w 0x122c097803110ba 0xb5c06f8287194a 0x8841b0830a8063 0x3741bd814681bb))))))))) (q (q (q (q (q (q (q (q (w 0x3443ad82eb0472 0xb5c6528799065a 0x234206ec2870062 0x2d1a189ca5d125a) (w 0x11242ea83618852 0x2f6c03e82eb0352 0x48c09388e101c6 0x329446380091632)) (q (w 0xc4e189879b14ba 0xbac398828d0775 0xa3410a81ea851b 0x38c0278bdb019e) (w 0xc4c0398125024e 0x122c01880dd14ba 0xc616b80df050e 0xc406ecd611915))) (q (q (w 0x30ba018c0df050e 0x6142a483570a86 0x14440ec83fb0742 0x98432886e10d26) (w 0x1dbc06583cf04ae 0x940308d9f0b8a 0x1d242b987190046 0x1dc38e83c71782)) (q (w 0x150c3b84023908a 0xfec1d085490a56 0x1944370869303b2 0x367c06583cf04ae) (w 0xf1c3a485730e32 0x13402580730e3a 0x21145e080230012 0xff400a402380c2)))) (q (q (q (w 0x6145a9826c802b 0x186c4a1864f05ea 0x8e426e882b09b6 0x3443cf87a081bf) (w 0xa3611c863e850f 0x33a216bc0ff0ab1 0xe9423842eb855a 0x1eb2189c69f0d62)) (q (w 0x79455c437b9a0a 0xb240f2c0fb14f6 0x55c0ad82d70012 0x3ec60783868593) (w 0x68c1a1800905ae 0x221c2d4438785ae 0x143c10c87c08723 0xa40a18da90222))) (q (q (w 0xa7443786950722 0x49c071810301e6 0x7b40f7832f024a 0xe440b487768723) (w 0x30c0f681f11846 0xcb43cc82c9070e 0x16340be8a388723 0x5f651083330a1e)) (q (w 0xe440be89a115f5 0xcbc06181ef03da 0xb263a882c9070e 0x24311815b02f9) (w 0x5f616b832f1342 0x143428581df0395 0x23c0d187f30686 0x36f412b417d82fa))))) (q (q (q (q (w 0x77e47888728397 0x256c3518bf70815 0x1aac0c280b3119e 0x85443783cf0686) (w 0x40c07980b5042e 0x15fc43740b3824a 0x5f409281270166 0x304406d40b38592)) (q (w 0x2cc0f6815b182e 0x2adc1338c2e8167 0x33c06d81810d36 0x2d4091830b09b6) (w 0x31dc0ab8a4b053a 0x5f40a380890f32 0x2cc15f8861057e 0x192418340b58592))) (q (q (w 0x2ce05980b50266 0x2205ac70d05f5 0x3fc14e817d8686 0x5f2133c12501f6) (w 0x68c3f98bb903ca 0x56c0f2800882fb 0x8bc4e3415b83be 0x77e3cf84d30f42)) (q (w 0x308c3cc8d1917ee 0x143c67287c083cb 0x8bc4e38a6b0632 0x34640ef845709a6) (w 0x7943cc84db0d36 0x50c0be832f1846 0x56c09380cf03da 0x49c635893282b7)))) (q (q (q (w 0x302449d850f0342 0xcbc0ad814702ae 0x2cc061826702fa 0x225c4b787788167) (w 0x5f624a847482b7 0x175c32385df0b49 0x19ba0efc23907fa 0x152c37141e584fa)) (q (w 0xf3410383fa84cf 0x9d4154828c8593 0xb5e3ca8442851b 0xe1e3b086c70ea5) (w 0x56e0ad88970ea5 0x13921c8c6a51099 0xe4447d89ad0896 0x2fa45fb82d68723))) (q (q (w 0x1e641c883f5019e 0xe645f542d788a2 0x1754383864c8723 0x15744e543998ea2) (w 0xf260c0822304b2 0x1704065829716c1 0xbbe1778286852f 0xdae18a836b0a3d)) (q (w 0xc541888b25153d 0xf3607186c4862b 0x1c240a344038552 0x6ba225c98d0616) (w 0x15a0f5c1eb1a0e 0x15e10b8309058a 0xe8a12cc2590add 0x5b440e426984d2)))))) (q (q (q (q (q (w 0x24ba227c2b10ce6 0x84c0f6445198c2 0x1ebc196876c895b 0xb1e1638c148973) (w 0x1b120abc1570959 0x1cd42f682ed134e 0xf942c942ed88de 0x326c0b788d887cb)) (q (w 0xacc08c87691896 0x348436185270e16 0x197c2fd806f0736 0x136c35f80cb0c42) (w 0x53c2e0865b0376 0x6ee6cf876f031e 0x1da43328d111895 0x1e62256cd9f0232))) (q (q (w 0x1dcc2bb86650232 0x17ec1cd8d21095a 0x196c2a484db0d7e 0x1dbc0a785c103e2) (w 0x1de4176818f1b3e 0x367c32d85490376 0x4a20ddc18f06b6 0x922176c0d900ee)) (q (w 0x70c0a344ad9666 0x5060a0819c897b 0xa040f9824d0c31 0x1fbc1dc84d30d6a) (w 0x25e20cec13b04fa 0x4dc2e1424d936a 0xf3c3388e0a8503 0x346436343b995fa)))) (q (q (q (w 0x1b430644c785e2 0x131c3e1406d80de 0xc2c66a8146898f 0x101460f44cf931a) (w 0x17ac270450b842e 0x152e52c88748a3f 0x1e420d3c1a71241 0x2fa412b45599c32)) (q (w 0x32e5f480ca84af 0x2e8a29ccbe90a71 0x2fa41e7454b8a96 0x15760968742879f) (w 0x1bfa269cbe909a5 0x103418b456797d2 0xdae252848506d6 0x1d42140c27d0501))) (q (q (w 0x229c6d7440d9342 0x138a2bbc307094b 0x76a258c8bf0962 0x2fa40ec41db97d2) (w 0x7765f481dc83b3 0xbfa180cbe90601 0x2fa417d42ff97d2 0x9be5f4826e85f7)) (q (w 0xbf2138cbe904e1 0x2fa413642fd97d2 0x9ce5f4827284db 0x270a264cbe90991) (w 0x2fa433f458997d2 0x136e5f484da8b1b 0x13d226ecbe909b9 0x2fa427b44f597d2))))) (q (q (q (q (w 0x16065f4858089ef 0x167a2c2cbe90b09 0x2fa45f1459997d2 0x16965f486f08b3f) (w 0x17022d4cbe90b65 0x2fa42e445b397d2 0x170e5f48d6c8b83 0x3122e4cbe90bc5)) (q (w 0x2fa42ff40c597d2 0x178e5f4861c8bbf 0x192a2f5cbe90c8d 0x2fa45bd45ed97d2) (w 0xef65f483bc8bff 0x196a29acbe90a69 0x2fa4332461d97d2 0x18fe5f486668c47))) (q (q (w 0x1a32323cbe90d0d 0x2fa4531464997d2 0x196e5f4869c8c97 0x326a32ecbe90d69) (w 0x2fa4677466597d2 0x11265f484488ccf 0x29ba339cbe90d8d 0x2fa4130467f97d2)) (q (w 0xeee5f483ba84c3 0x6e2343cbe90da5 0x2fa411a41b997d2 0x83e5f4820e846b) (w 0x1a5a0cacbe90329 0x2fa4116468d97d2 0xade5f482b6845b 0xa5a0b4cbe902d1)))) (q (q (q (w 0x2fa40d8429797d2 0xe665f483988363 0x15b2133cbe904cd 0x2fa40e5456d97d2) (w 0x9465f482508397 0x37a34acbe90f3d 0x2fa407340df97d2 0x1a5e5f486e281cf)) (q (w 0x1c3a34ecbe911d1 0x2fa405a46a197d2 0x4e5f48012816b 0x77a143cbe9050d) (w 0x2fa41c341df97d2 0x6765f4819c870f 0x9c2263cbe9098d 0x2654352c0cb0cbe))) (q (q (w 0xe461c88bce8d6b 0x1e3a194c2c50651 0x2fe4059447188e2 0x33600380cc8167) (w 0x1cb2189c4370625 0x166221bc5a9040e 0x1ac0ec46c7876e 0x1b0427a46c983f6)) (q (w 0x1972371cc410da7 0x27a46ef46f18552 0x10f6069843d0c2e 0xfec0b8854d0c81) (w 0x20dc27241718832 0x1a7c12b454d89c2 0x1bd65ab89fc8c83 0x162e1ed858b19b5))))))) (q (q (q (q (q (q (w 0xa4a1afc35f15dd 0x1c9a37fc291007e 0x14dc1f947078272 0x45c2bd80090112) (w 0xa1208bcc4700ba 0xc2c4c685950302 0x268410f4181842e 0x31e417a8290843f)) (q (w 0x136c065861b0c42 0x8d434b43f38472 0xaec0dc85a8846b 0xc7470982568373) (w 0x165606a8de68577 0xa4409282a90265 0x614327823901c6 0x1a5e24f86ac8267))) (q (q (w 0xe8e40f891f0745 0x1cb2356c227183d 0x4bc3a281390232 0x1c3665c87508e17) (w 0x8e42eb83ad09a5 0x231c48b8008875b 0x1eb2387cbed188e 0x266c004470b8e16)) (q (w 0x2a64530824c8e27 0x61c0c688d8849b 0x76c0a6814b0ec6 0x32c125865103b2) (w 0x7c4110821b028e 0x184056824d183e 0x214451881790212 0x48a125ca5d0e16)))) (q (q (q (w 0x92e52e824b118a 0x92c52e88e10011 0x19d42a3875e8497 0x1d843b286e10e06) (w 0x122c5f583ad079e 0xfb41f1897909c2 0xd440678991076e 0x38c07f804f008e)) (q (w 0x24b44cd824d024e 0x92c50b8073196a 0x4ac39940478e16 0x1ac1dd424b8e36) (w 0x92c1d68bea8ceb 0x3c40248127019e 0xc82024c04701c6 0x31bc13140f1808e))) (q (q (w 0x53c6c0424b88ce 0x26642a383990bfe 0x138427285d5095e 0x1d1406586510496) (w 0x1c2c02381d101e2 0x134022804b00c2 0x1482022c049024a 0x2c3c4b88223106a)) (q (w 0x20545548cdf08d2 0x4ac3a2404987b6 0x92e02380f18e5a 0x172c0c3818d11ad) (w 0xc8606586210526 0x1d8c0a3800b02ca 0xaa416882d50012 0xc541ca898f01c6))))) (q (q (q (q (w 0x11a44bc8c6f1ad6 0xb565f681d108ce 0xe441a388c708a9 0x13942578b250942) (w 0x92c5f682d509c2 0x116023870b008a 0x244025829f0199 0xb0c6e583d5060e)) (q (w 0x1c2c1258b3901e6 0x116022804703a2 0x1143a88c1301e1 0x3360678c78808f) (w 0x28c41268c3f1185 0x32e4651821500fa 0x1143a88bf9008e 0x85460f40458e16))) (q (q (w 0x3c643f8270808f 0x1f1a125c8bd0b85 0x214c6e2429f879e 0x13842bc81228587) (w 0x14fa16ac0d908aa 0x25e42348971072e 0xd1e0018b46862b 0x7640c2839309c5)) (q (w 0x194418a8aa90e32 0x283c4bc80610196 0x1843264315808a 0x1c6454480890ea2) (w 0x11a406c897f1552 0x1d4418a80cb0ca2 0x283c01282d50112 0xe462ea804500ee)))) (q (q (q (w 0x1c8c39481b10e4d 0xe443bb81370e3e 0x283c3a882d5062a 0x1dc04480250116) (w 0x1cd20d8c5d5008a 0xb566d4871d0256 0x2fac06c81b1024d 0x7b41e081ee8363)) (q (w 0xc560ad85d683df 0x294053817b0065 0x1c6c09b87528067 0x5ee09b872c814b) (w 0x1f721c8c0450eee 0x139402284e318de 0x102419b84548727 0x6c4345800901ae))) (q (q (w 0xf8c4bc83e907ba 0xcde1c8870b0726 0x2a6402280ef006d 0x2d201bc3e312f2) (w 0x4b413e874303fa 0x32d40ad83ed0eee 0xf8c4bc8a99008a 0xe4419b80370ea2)) (q (w 0x16c01940378e16 0x6c4272846912f2 0xe4419b803700e6 0x64c3e440338e16) (w 0x175c17a8250806f 0x16e071864e808b 0x1dca077c2190ea1 0x1a145f540238046)))))) (q (q (q (q (q (w 0xcdc07f81250096 0x9c2019c03311c2 0xccc1e9412d84fa 0x49a03dc00300f6) (w 0x16020adc08f05ae 0x14d20c9c00f0022 0x1d4201fc03f0082 0x139c4ae41998332)) (q (w 0xcde6a987508363 0x1d421c8c2b10acd 0x6043a84247848e 0xe4e3698d0a8303) (w 0x134a1cac52f0d55 0x52413843979a32 0x5431c848e8733 0x14e434f8af9067a))) (q (q (w 0xef200ac2570992 0x1a8c264433d81a2 0x1a6c34a877c8783 0x5021e9c4db01a2) (w 0xedc29c41418412 0x5b6179816c8413 0x1adc1878d3f0b81 0x137446e8d3b09d6)) (q (w 0xf5615487da861f 0xbfa1eec69b0b21 0x3dc16342eb85d6 0x116422e837e81ef) (w 0xc7437483c3058f 0x834186437f8f9a 0x1ef41ad87cc841b 0xc363e187a10f12)))) (q (q (q (w 0x137446e8db90d21 0xf3c338844e87c7 0x2672204c4dd1056 0x188a227c32505b6) (w 0x1f0c3db87bd0786 0xba233c7890f42 0x1edc1e18413063a 0xbe3c487a10f86)) (q (w 0x4a10cc21907c9 0x28bc27740138b7e 0x77470081da8827 0x15940a1822888d3) (w 0x1684302899d14d2 0x33240a342298ab6 0xaa416d82dd05fe 0x12dc30142db8452))) (q (q (w 0x18b4572882485bb 0x12866ee8a1e85ff 0x2d52257c2b10cb9 0x264c18b859d0856) (w 0x1f9a215c4a70c0a 0x19fa253cad710ba 0x9ca290c7c90562 0x288c582453f851e)) (q (w 0x159624f8803085e 0x2e4a2c8c6d11609 0x11243cd45a1806e 0x1e6c64184788893) (w 0x153c29845bf8f4e 0x33fc29a418b8316 0x1be420e828b0a62 0xaac15686190dba))))) (q (q (q (q (w 0x1b8a20ec4db115e 0x17b420e816f02ce 0x171a20ec4e90cba 0x14c620383a50682) (w 0x35c22a7cdab0d51 0x12d4518868b134a 0x170e48683b28b83 0x24a42fa838516bd)) (q (w 0xe3c2fa45c78ab6 0x202c1a58976871f 0x6c4405434b8ab6 0x171c24141b18a96) (w 0xf9442e899916ca 0x156c280899319ce 0x171e10c875087cb 0x1ed22e5c3b70fcd))) (q (q (w 0x17fe1ed89510dbe 0x24a2301cd190cb9 0x264c4868a670762 0x113c0a382131bea) (w 0x2b5c53a86f48763 0xdb45f5855b094e 0x1edc4b587a0889f 0x15841c289d8894f)) (q (w 0x814180438592da 0x704302420584f6 0x7065af8921086a 0xc062ad89d91239) (w 0x17ba21ac2e50f71 0x16dc1fa8a25158a 0x25fa2b0c5a30b4e 0x1ef22dbc4e1107e)))) (q (q (q (w 0x26941f845ef8ffe 0x9d426943f189c6 0x1a464b287648c73 0x53c0f88a4f04e1) (w 0x14fc2fd46959c22 0xb640e3469b829e 0x167404f83008d53 0x140410b81c70432)) (q (w 0x99c11a41c78ab6 0x86419181908433 0x1a8428a823b0466 0x1d740a7871104e6) (w 0x136c35f861b0ebe 0x8ce29b8dae8433 0x8d625a86b316f9 0x1d743ac896b0ea9))) (q (q (w 0x278c56942678c82 0xd4c4e843018a9a 0x153440184e31ae2 0xa1229bc3db0092) (w 0x12d4668859d84ba 0x89c679830b0612 0xeac568464187da 0x205427184a1171a)) (q (w 0x18a2250c3db0092 0x34ea000c0710002 0x23b4314c0d514b6 0x8540f546b389f2) (w 0x122c2cc41eb8102 0x257c499891a8da7 0x1b764328b1900fe 0x1c344c68175028d)))))))) (q (q (q (q (q (q (w 0x20410a81ed0416 0x634327420b83a2 0x1acc06988ec8dbf 0xf6447d80088d67) (w 0x29fa371c2d9096e 0x9d437ac30b169a 0x1edc0a782710df3 0x2fac03a81091456)) (q (w 0x1d443b183ad15fe 0x2b3c065865f0416 0x2c6405c80cf0dba 0xedc57846dd959a) (w 0x297401487570c92 0x15da324c75b10a2 0x19243bd86c50552 0x7ac3a887bd09e6))) (q (q (w 0x201c58c82d710ca 0x8222bbcacd01fa 0x214452e8a210eae 0x15dc57f877b0eb6) (w 0x21940f58751159a 0x82636e87bd159e 0x328c384825d0335 0x1d44386808103d6)) (q (w 0xb4c5f086908103 0xaa43b08147169a 0xc1c11382210436 0x2f84363419b8616) (w 0x1ec004882d13ae 0x9d4138814f0eba 0x197c3ad87590336 0x1ef41e787030196)))) (q (q (q (w 0x2e4067807f0102 0x2b2a03dcb19159a 0x14d429984ed0d1e 0x3c000814b007a) (w 0x1a540f887ff0b66 0x8c411b82a90612 0x1dec0c786bd0d8a 0x20458c80cf00f6)) (q (w 0x197c328839b0412 0x13744a380cb0c42 0x1b743de8acf0126 0x56c04784508003) (w 0x2d3c48d400f86da 0x109400489170116 0x241449f403d90ca 0x1ee40c808f1342))) (q (q (w 0x3643cc88c909b1 0x214448b808b0052 0x66e12b86b10103 0x21f43ab863f0f31) (w 0x494067808b0012 0x95c35880810246 0x2504183408190ca 0x26ac07182a90246)) (q (w 0x1d6a0f5c2390ef6 0x188432f81eb0102 0x1ec3a887bd0196 0x3862040c865007a) (w 0x18431f82098bf6 0x66c0918125019e 0x1d443de8763031e 0x2fac3cc886500f6))))) (q (q (q (q (w 0x1eb4040803d15fe 0x33c1d687628103 0x206404780e3024e 0x53c34c8b808337) (w 0x245f6873e8437 0xdc43d08dd30436 0x6a41d3854706ae 0x1a9c3a885db11d6)) (q (w 0x86e065865f04ae 0x70431b848f1481 0x5427384eb08ba 0x17543cc87a11a76) (w 0xe6c3b1821b09f2 0x136c45782570d62 0x86e3d685270336 0x2bb44ca84c30f71))) (q (q (w 0xf540914231829e 0x9cc13a80cf060e 0x323c12ec2391702 0x1d8c065865f06e3) (w 0x116418743a78ea2 0x16641a085d50f32 0x13e43d08d650992 0xe9c3b1825d029a)) (q (w 0x66c3a880cb0cbe 0x4040821b0a4e 0x34ec69f8a80861f 0x1cf4387879903be) (w 0x97428e814f029a 0xc3c3ad879b0f5e 0x95c35385270436 0x1c0c06586210cbe)))) (q (q (q (w 0x426d88af079e 0x77e040819b0ea2 0x1d4410dc1eb0ec5 0x1ef4065865f0c42) (w 0x45a0cdc1df0336 0x346c36a825f0716 0x277c16c86a9114e 0x42435788690052)) (q (w 0x20c09388070012 0x206404789a10282 0x2fdc29c411795fe 0x97e689872c83bf) (w 0x156c04f8d4b0be1 0xedc12f89f50382 0x45c3d68beb03be 0x45e0cd80810002))) (q (q (w 0x1f243e184c30e59 0x97e12b86b10f42 0x95437b813d0aa9 0x116422e83cb0a62) (w 0x1f2439684c90b32 0x1c0c12b86b11a0a 0x149c12f8573079e 0x2fac3cc81170f5a)) (q (w 0x2060cd80810002 0x206403d8beb1b29 0x7e451e8158822f 0x1a74033806303ea) (w 0x1d8c396803508d6 0x32c3108651029e 0x45c3de87b70ea2 0x2bfc0cd80810002)))))) (q (q (q (q (q (w 0x13c03d40018336 0xc2201ac8191986 0x1840f881250806 0x32c328869d0b66) (w 0x20c0044063831e 0x85c26740679342 0x143459740818bd2 0x206410f8517009e)) (q (w 0x2b8441d8b1e809f 0x4f64d085170012 0x19c10b86af024d 0x55c2fe419b811e) (w 0x55e04782171a0e 0x7d609180cf0c7d 0x21f437d421f81fa 0x10a412accab11d6))) (q (q (w 0x314472855884bf 0x1d446408995029e 0x197c3b1825d04be 0x1b4a12fc0010196) (w 0xc3e4968a8b12b6 0x97443f82550ea1 0x1d6c065865f0852 0x42c040425584be)) (q (w 0xb8464b80088103 0x50410b898d0612 0x120423d425f9956 0x191c091812708ae) (w 0x2464b80d914ba 0x20443e825f15aa 0x40422643418852 0xd0647584290682)))) (q (q (q (w 0x1d4412f887d11d5 0x32c32f825d10fe 0x95404083410eb6 0x48a040c4290002) (w 0x2fb406b8b1500b6 0x2d1c0c280090cb6 0x956214808316e2 0x6a616181450351)) (q (w 0x9540d4856906c1 0x1f421142558852 0x4040825484bf 0xb0e0d48b4684ab) (w 0x16a12ac25511d5 0x231c5a38123030a 0x97443f87510106 0x16e065865f0852))) (q (q (w 0x16c3cc80d112d5 0x1d6c3cd87a50efe 0x412b869f04aa 0xa343b1405b8102) (w 0x197c10b830b0612 0x1d8a040c0cb0c42 0x2041d3425586e2 0x256c0ef405b80b6)) (q (w 0x1adc539408184be 0x63415486150be6 0xeb4327829301a6 0x136c45780cb0c42) (w 0x8470b41df8472 0x38c0918125090a 0x2043a8814d03be 0x122c3b1825d0292))))) (q (q (q (w 0x32c358865f0ba2 0x1e64293830f04ae 0x402d85d509f2 0x1f143468d628103) (w 0x38c07a8061075a 0x95c3498123024e 0x2fec5d687c283bf 0x121c31f806106ae)) (q (w 0x33c1d680e3024a 0x1744245869303be 0x17543cc82570d62 0x402d80810ec6) (w 0x2c4c4ce40818f5a 0x42c6ad8d4b028e 0x78c6c2830883bf 0x87c00441e3842e))) (w 0x1ab4262421f97ee 0x28d992e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1008920128938000416),(7,1139539913039536303),(9,767553654031605494408383135784),(10,284757040223115862520848039968),(12,130868802688602808906743815),(13,8301971678660090011788),(17,1080969473484251200),(22,38219666114402621207803238471070498951),(23,58492969225637237557347573876740784215),(24,139103052914721),(25,1761313),(26,8634112174271025856687),(27,1135035761440989249),(30,15772377295),(31,58830448975883),(34,4243043903366783778838),(35,9298028310144023232657),(36,1085491219684516033),(39,129208120107183),(40,14698274955),(42,703177749821736581388625387526),(43,1085496166010282159),(45,71032878413545802293993504),(49,869253555914399782),(50,6774589757921262547334129345167377),(51,1058472370162229382),(52,96768432914478),(54,1751943688910684175),(58,8671005660219421368459),(60,792729753027223687),(61,1053956124741853322),(64,594282251514012630871222149152),(65,129208052736139),(67,1035941726299480203),(79,16443531378),(80,869298091907473549),(82,864793392700669985),(89,8523238031402942226478),(90,35738154893360),(91,4169428079254035619857),(96,8539201487027624505849935621881896),(97,12550791311),(98,508960090113040416),(99,70730462468694406227099762),(100,869294244422115472),(101,432),(102,1396198905330753592),(110,123155772473377),(111,52895744001406655141257242),(115,4243165518152532975645),(119,132503030603822),(120,93700237531266764281077782),(123,102816485187731),(124,9334894770645156020338),(130,9003069574291767058546),(131,8080637777418975797363),(133,16980517037),(136,123158188490785),(137,76473413581726354863652979),(139,8634112168222302527602),(140,14429692049),(142,869295894763380881),(143,1013427026764472460),(150,170428664692758),(153,11585424569236424908859),(158,76171182131349938509455535),(159,222104838832168),(160,1058472369222705325),(169,594278926303804251265594671151),(170,1085463728806281351),(171,1085494517682413743),(172,777444480735427014248030617606),(173,14161666223),(174,1139540460714754163),(175,120960977617083),(176,1035941725024346262),(177,1035934028912550033),(180,4362469408),(182,777461105199535243267045466158),(184,7464206540935222400783436843786288),(185,1035930730377855130),(188,981886983818297482),(189,9664208929),(190,104576695600647841765367834),(192,132505111371822),(193,1139543212648243414),(197,13356005718149585920045),(200,32340684347767820887670790),(201,517972787932028935),(202,10133897266),(204,102815948431406),(205,8892389115898166255791),(206,3579078221300815486998),(210,14429569162),(211,9335137998015013806219),(212,106115355754667),(213,70730646913613845308473515),(216,7261729108613627997587347983884358),(219,60486364449180741304786930597185806368),(220,4612122903327518466074),(221,569510450458629531428922548271),(223,842266599142613106),(224,9335137998015013798062),(227,5132046387855465200657222891593842),(228,62871669594184056575180936),(229,47834259308566),(230,68010194627865137105731722),(233,777520040665260331767880359983),(235,11142342363015744405542),(236,1360113478899417102),(237,1360113478899384334),(238,1360112928808026126),(239,1139543212648358081),(241,94909569039682864708804658),(242,1441220604597854256),(243,869298094323687600),(245,94912114690332047318671407),(247,833264898855452814),(250,8080367511959618904096),(257,9335151512113034830001),(258,1441214007527940128),(260,69521499170054398170972174),(261,1058459724838985873),(262,1085493966584275117),(263,1053962164941479950),(268,4746653355891856026301910760153110),(269,94912114690371080518721583),(270,9335151512113035149505),(271,554663334184302298072177369120),(276,5132046387855723333467168006447219),(277,1080969475833340078),(278,11806425149670160793647),(280,58491143576037156033423910911923773472),(281,73753219811644692762083442),(282,1139534413736157298),(286,34456525915544702910005271),(288,102816485367922),(289,102816350888050),(291,1058448727105191982),(292,98968060182643),(293,747788327764030735674075988015),(294,139103322169489),(296,63225878478870),(297,1819518574713471015),(298,11438017259729572487215),(299,428),(300,76171219020333935068840108),(302,1396221995074936870),(303,106114617491601),(304,62129386946608),(305,990908476791406732),(306,139103724642491),(307,569518312129340214870402351126),(308,826971452515142071626267508750),(310,170428060811302),(311,170428060811286),(312,170428060712982),(313,170427658059798),(320,175926222905361),(321,12885393440),(323,119854485667927),(326,479159448195151575890488477027630469275680),(328,1414163272303001642),(330,1414163272302936090),(331,8486430094597690875946),(332,8855364976076176875535),(333,1139534415481421978),(335,53332488683600),(345,1414199006430928938),(347,8265123215509063073824),(349,463918595677175822),(350,61484056214734356912435675570672967724),(353,581900130816645219526917865610),(355,454634856444941952928018416457835736555590),(356,13577312604388260847633),(362,105563586428961),(363,14161666199),(365,435603471382810547318667197493228675276832),(366,9335137978771009937522),(367,139103322177693),(370,562985691509047338),(371,130868618315751959851843598),(372,792357796324418850233786949664),(373,33800793651308058678575720917307267347614468997152),(374,118207835938951),(375,981847946591658031),(381,1441187618913452080),(382,1441187618913452064),(383,1139543212648308851),(384,8671005666267541192911),(385,1139543209829310579),(386,132506252222609),(390,827016490425869025854544945239),(393,1062220261596053075775185412128),(394,76169411023201242790191130),(397,120410953375858),(399,134704470073458),(400,2213875027064368873478),(402,139104664068210),(403,842271545871089778),(404,626470506292979724547169566835),(405,132505044328583),(406,139102583791803),(407,15705333875),(411,1058448728111824942),(412,4746653365566915461945483857084550),(414,56630755123279),(417,127005338452103),(418,106115490029747),(419,8670987648019868237959),(421,9335137998015282413767),(422,134705409581170),(423,15235178610),(424,1135030815786868892),(431,13355924648407215857675),(433,32039633624114613744893962),(434,6774587278111916776881606179225670),(435,8302021239149329752179),(436,72846451641939178571522217),(437,581898015048859899945064489075),(439,837755296960430113),(440,11438017259724807299119),(445,138553499271261),(447,479173070185680136428511368532915827367968),(448,9298244509318241591471),(450,9335110970919221829746),(451,72542633564303475236790304),(452,15200626076826045120544),(453,113813212414094),(455,76473192157763569783898250),(456,68723839295520),(457,463924643528040495),(458,2891835),(459,12885311510),(460,170435509944342),(463,1504246261309063238),(464,1504246261309063182),(465,6774919089568719059797132448415758),(466,1585320401323098144),(467,1035934029650968691),(470,869257953960738838),(472,626470506329936256491899297906),(476,8855301882247194730528),(477,7120708950670170046478),(478,463919145969901590),(479,132506252337328),(480,76170591758937147069628448),(484,9298244493372705677481),(486,698116770141528111),(487,413),(489,8486484171882576412759),(492,116562259992721),(494,15533140358010034118678),(497,594281949503914164043687813232),(498,5132046387855280674658694383124594),(504,8855450586256848289936),(505,4243043903367387815958),(507,120410819158130),(508,8301976199303757439023),(509,1657386792527724592),(511,911158025053400114022767263788),(514,15101288605),(515,1585320401323032608),(516,37783175091511413495414816),(517,1585320401323098192),(518,13892739118),(519,1711436585662906428),(520,990912328974688403),(521,4206335084793312657414),(522,9335133493863415980146),(523,579422134970316159343226077299),(524,1657386792259289136),(526,60150082112818358962683650054086393888),(530,129207314800787),(532,15436898419),(533,76473450479735144071774323),(535,9335156006915562758259),(538,76170812597398444479758378),(539,648580473110888480),(542,826973266125254944301039345687),(544,12766061198457352970266),(545,1540279456911474710),(546,1540279456911376406),(547,1540278906820018198),(548,70730425570698803507068954),(549,8633945523490546639020),(551,76473450479741194271842418),(562,224306882355276),(563,72544183289052021440389207),(564,747788327911460495553596801038),(565,11142869350696626815023),(568,103371422700298190545748056),(569,1558296054712647754),(570,12765664863547799822362),(571,1558296054712582170),(572,12765664862997775466522),(574,132506789093545),(584,12987070831177367224352),(588,14020088508100255383581),(590,1058469622188712090),(592,72846414743959527830970561),(593,12765664863547799822410),(594,8338874180604974743666),(595,103371644061172647355605014),(596,648554084227735584),(598,1139531664017473651),(599,562985691509096480),(600,139103322169552),(601,130874853887242860868624434),(603,1139527816330846322),(604,8265105218154795892800),(605,1135030266232520905),(606,103915929821352),(611,131945757794336),(612,53332488683552),(613,12765628834750780792858),(614,972895731106103431),(617,3758506006),(618,1139540463198052466),(619,9335133493865563725938),(621,420),(622,416),(623,1753111),(632,113809789468807),(634,424),(635,481935743771099215),(640,1139540462795399282),(643,8855473096552094556231),(645,76171218979795491645505711),(654,940939013525403965817992208413),(655,9335065932173900652659),(656,11807051219839836758075),(657,7505070978808051422927532427984912),(658,139104395993303),(660,1139540462862540915),(663,3383355),(664,63145469517484062153582065170546065440),(666,58830449360938),(667,8892384609550565236929),(668,53332220182560),(671,11437247061719987216406),(674,584378731273512068515273982090),(677,9335137998015014060238),(678,123709756735695),(679,9335137998014946549874),(680,292760366608547862),(681,37783101318056363772248104),(683,9298172442926432616593),(686,1080949679992610849),(687,1085496718249025709),(688,7505118023555179703296150748282930),(690,1139539363686473843),(691,4362567712),(692,15772434571),(693,8855504637148823773299),(694,68725987016733),(695,76171219020333934464827560),(700,121510196109427),(701,9003029042994028437618),(703,1058448728514551943),(704,517972787932479526),(705,6936818041062712983666),(706,63779392733266),(707,13577312602188029493265),(708,11806479192865420607517),(709,72846451619433276740608177),(710,563003285842886688),(712,9335106467319594475634),(714,6936809416135599331503817682509834),(716,53332488618016),(717,76473192036149335736828076),(718,12685090984),(719,4612194984014454849553),(720,76171182126824896995008569),(722,563012083009585200),(724,35738154827808),(725,68312389427989571186147442),(726,32989308665882),(727,940939013525403961419945697309),(728,481918149437308975),(729,26391433527334),(730,3579078221850168524829),(731,123709756735633),(734,132506252337294),(735,7018293146509753131294524483231770),(736,1139534415011225745),(737,1085484072321990798),(738,56628070440974),(739,1085497266796634158),(740,8855364982672240377944),(741,1058466873409658961),(742,12987435648586110173216),(743,16443482301),(744,12987588805058301231136),(745,846779546363838579),(747,63225945612314),(750,106394770266998495117058080),(751,175926222913568),(752,14020088505352482938909),(753,50583642456090),(754,8670987648570161209459),(755,292764765259038737),(756,76473450479738993033724019),(757,517964540790104090),(758,35737886392352),(759,11142887295272188502030),(764,118211392782471),(765,56628003291150),(767,76171219020333937753448590),(768,4612194957624229470234),(769,105557478834208),(770,1139543212648005808),(771,6936818041063652671602),(772,11806425149670160719904),(773,103915862507635),(774,213856219643910),(775,8486466158039661658246),(776,213308745809960),(777,117658281451659),(778,222652312666118),(779,123624987840968476690931730),(780,224853617901608),(781,3449143),(782,486447589735653418),(783,70729060313450380912541810),(784,3547451),(785,3948067152569081397327),(786,218256548134952),(787,3186959),(788,61479127544630898358499888814289469450),(789,3514641),(790,1139543211977056371),(791,3186971),(793,3514653),(794,220455571390504),(795,3187043),(796,12415549462),(797,123709823828180),(798,11745312907),(800,8892384609548819996817),(801,164378196393990),(802,130307833077937),(805,1080987069696376864),(806,91282533493061170858680334),(807,63225878364186),(808,3547439),(809,1139516821147631770),(810,8080637785666051260531),(811,11806208973589243494429),(812,11806564761258609205280),(813,1080977166776893472),(814,35738154893344),(815,3547447),(816,1058448727105167475),(817,436897547735752736),(818,1396163717200396307),(819,117276946628805965713367078),(820,7505070978810781986962331767668786),(821,7505070978810781986970028349177906),(822,9298086840439994327101),(823,11806479192865622130736),(825,508942495779250208),(826,58333585647707722071851025),(828,3547457),(829,34155733486843123370377230),(830,869297544567799922),(831,175934746140732),(832,70730646814484620961644603),(833,1053970418393014441),(834,842266599142604915),(835,4612167939325604266031),(836,139101174456495),(837,123709286916241),(841,3514703),(843,9335065931622668214386),(845,93695551315151163557593102),(846,11142315338119445266446),(847,3514711),(848,70730646787462470421659686),(849,1135030266030686301),(850,3758407702),(851,3514715),(854,9298244486775165911185),(855,96768768532615),(856,3514721),(857,916145448780492716805628026890),(858,8855473044871289626646),(860,13577312604387052888081),(861,3383655),(863,3449191),(864,3481959),(865,463914196288266251),(866,481918149437284378),(868,11142189240628413808657),(869,1139540462124204220),(870,71031291772857637833588850),(871,13577312604387119996975),(872,9335106467318923386994),(873,121502545084448),(874,1139540460714762354),(875,6936809415833072724191381408628742),(877,123159932805149),(879,517946395894956043),(881,5131962195236600518861283105259634),(882,1008923428546789520),(883,14832836817),(884,12987016787981905813536),(885,7342801794834034060705374474338346),(886,8633913992795529773222),(887,57493532858407334707833202927762669594),(888,103908211359776),(889,4612167953620597448730),(890,869295894696272017),(892,869289296619774009),(893,118209245233290),(894,1080943082922844193),(895,1414163272303001611),(896,8634058125027579388042),(898,240187873635531824351873859613),(899,1035907085978312737),(902,106115221299246),(904,886435798775119739300476305455),(905,84672194420870),(906,14362558610),(908,1080969473349263407),(924,562985691509030944),(933,78624410157102),(934,120906233110587044828446770),(935,1053968763755814951),(954,886435798775146760898240577583),(957,517972784979501082),(961,8634112177563386011744),(963,8154433776309922652310),(966,6774919088359793276237139554197518),(969,827014676889565655717609332750),(971,12765845015779298992207),(980,7342856270845887814182767992504394),(981,127005338443921),(992,131957033541800),(997,8855446057364291846193),(998,100949475365906288218857546),(1000,1139531664957317277),(1001,123708951339183),(1003,1058459725644046478),(1004,981870486714064929),(1006,12886179873),(1012,1085491220087242909),(1014,9298244509318241452204),(1016,37480722275694266527842348),(1017,1058448728514674830),(1018,1360143715536330794),(1020,1139534415212961996),(1021,11806425149669892284448),(1022,1204366),(1023,11142315338119512449038),(1025,139104395993307),(1026,70730204160225930347110542),(1027,106115355795602),(1029,1139543212648366288),(1030,9335038895728836690060),(1031,123709823869082),(1032,1139543212648317130),(1034,132506252411087),(1035,128657558978707),(1036,13892968602),(1040,29319845686888028321480733),(1041,3481935),(1042,139104395993304),(1044,132506587996365),(1046,10537361542),(1047,221207),(1048,132506990420137),(1049,139103322177743),(1052,139103322218696),(1053,1135039063399211201),(1055,123709555286161),(1057,3481903),(1061,968387732895359118),(1062,123709286916303),(1063,123709555286215),(1068,106114617548957),(1069,139101174358189),(1071,113811198787734),(1074,14698537099),(1075,13893066891),(1076,106114953126063),(1077,113811266068650),(1078,120409073827982),(1079,12550627462),(1086,14698602643),(1087,1035951066040360999),(1088,3416411),(1090,139100906021032),(1095,132504104575133),(1100,8486340029205837258813),(1102,9298212941231439749181),(1103,111225787599529898595065903),(1104,1085497268004847784),(1106,113813011087535),(1108,1040445877024571527),(1109,188431),(1111,3449203),(1113,70730204160225930346872970),(1114,70730204196259672953536647),(1117,7895976663756162818182),(1118,1035947767102824487),(1119,123709488234700),(1120,968387732895285383),(1121,9298010295746184970396),(1123,14429642890),(1125,131949046661206),(1126,102816753819802),(1130,8633918497494601515146),(1132,1918659564040838266886),(1136,14429937811),(1137,1261591),(1138,1761382),(1141,15436791923),(1143,933974),(1144,14362534027),(1145,14698127502),(1147,117658080100491),(1148,13356040359),(1149,114363102060679),(1150,963883581633151120),(1151,120406926246022),(1152,8633913992245169733770),(1154,91819019976842),(1155,120409074057386),(1157,76170591763467142023053466),(1158,132505379938511),(1160,13355827335),(1161,13893189767),(1162,1612345298024710191),(1163,13892763783),(1164,129207784136843),(1165,1058466322848465038),(1166,72846488503903778604712080),(1167,8855419053355559501905),(1168,1139543212648317098),(1169,93468018663463),(1170,1032518465439183130984138104858),(1172,1139544862318485724),(1174,14698029195),(1176,986406529451647123),(1181,96218677321870),(1182,1035924132972388494),(1183,8633913992245169840270),(1186,109411771653779054783848495),(1187,3416427),(1189,986406529451376782),(1193,1053958323832209555),(1195,1085497268072218825),(1197,1080987069696835665),(1200,9298240006267967348906),(1203,113810661916807),(1209,114363102478511),(1210,120410617782426),(1211,1085497268005109960),(1213,995414828620832910),(1214,1085491220020134100),(1215,123709890977992),(1216,8634112159971199967296),(1217,76473413541208253613187216),(1221,106115288662184),(1222,12953493680),(1223,1080970026058891408),(1227,12953551028),(1228,132506252378321),(1229,10335953035),(1230,1139544862318485692),(1231,15101247693),(1234,15101296841),(1236,139104060383445),(1239,977398780709625990),(1240,14698537135),(1250,1135037413930541228),(1251,120409141239986),(1252,8670992152169519997106),(1255,13356005721448725102666),(1257,1139540460647653546),(1258,1085491220086915229),(1261,1139539913509298381),(1263,139101174431901),(1266,113809789468811),(1272,12953452601),(1273,1139534415481356442),(1274,132505111371945),(1275,15101239504),(1279,8043428983966091452445),(1281,8671005660219488985293),(1284,623994324019996184319509495980),(1287,123158188392481),(1288,132504104632497),(1289,106115422896285),(1292,1228939),(1299,139100771729565),(1300,26297235985448724523532298),(1301,106114483200145),(1304,123709487816849),(1305,1053937981860438159),(1306,981886983818403975),(1316,579425459774628592790428836040),(1321,188022998622290),(1322,792729753094414482),(1326,14429593735),(1327,132504104689837),(1336,132504104698001),(1338,132506990485703),(1341,103366643761299),(1347,198465338834984),(1350,1139516821147566234),(1351,132506990739537),(1356,139103322177681),(1359,132506252443860),(1363,1058452027854921882),(1364,132506252443863),(1367,1139543212648308937),(1368,139103322112157),(1372,846779544618819726),(1373,7084346957107501006992),(1374,9335137998015416770772),(1379,8670956116774760267930),(1382,13892796561),(1385,1058466323519627468),(1389,1666400589322141749),(1392,129206576603275),(1394,1139543212648243404),(1395,13893157003),(1398,1035907082286850064),(1400,114363102445713),(1401,9298240006267967250602),(1402,123708951306375),(1403,12618090910408166268950),(1404,12618090910408166268998),(1405,842269349062525062),(1407,1892466),(1408,8634089656273358946511),(1409,139104395993295),(1410,139103322202320),(1419,28724166703),(1420,13892763793),(1425,1747432393037717551),(1426,123709890822301),(1427,1819489987075645487),(1428,120410617757883),(1432,1035924132972314758),(1435,1085463728604979342),(1436,12550643854),(1437,120411087610010),(1438,114363102445743),(1439,9003065076741266096306),(1442,134704738779336),(1443,8670987648019868237962),(1446,106115221594269),(1447,13355901074),(1451,1085481323207401670),(1453,1008911882129981473),(1454,12617998490),(1457,9298194926832661831741),(1461,98416425255046),(1465,1932094823784333338),(1470,139101174399133),(1472,1396179110363332646),(1473,1441214007527989280),(1475,76171182131347188388020378),(1476,139102919409821),(1477,188022394642514),(1478,1013431426153570446),(1479,123708950847630),(1480,15101190289),(1481,131954281152569),(1482,76170628665970186084024476),(1483,9298172442926902804636),(1484,13892796551),(1485,1049465171377447046),(1486,981902378994466958),(1487,10537255051),(1488,13355929156955920621615),(1490,12322888959833724805134),(1492,12987070831177165439005),(1493,1085496717980688557),(1496,123709018464398),(1497,11745280135),(1499,117661636968587),(1501,139103322202299),(1504,11745247375),(1505,14362460294),(1507,8486466157489234174016),(1512,9335137998015282348220),(1515,833262149740863630),(1516,15033114711),(1522,1139543212648366256),(1523,1035929630933377194),(1525,1761394),(1526,14429692051),(1528,8633913997743332073614),(1531,15034138713),(1532,14429937839),(1539,53199082445646305766228104),(1542,8634058125027780444298),(1545,14429839517),(1548,9298167934925336166493),(1549,71032730812578761746538634),(1551,1135013221453136028),(1562,436884901942657053),(1563,1080994218401956011),(1564,6774785364839402055363476773617711),(1566,579425458741466788581682282634),(1572,12322906976431257542670),(1574,4746653365566915461945481910894726),(1578,11745337483),(1581,123709018415241),(1582,5756032738067560767504),(1583,11745280145),(1586,16980074653),(1589,103366643605651),(1590,8633923006042299809964),(1591,1013431426757615773),(1594,1040437628540108969),(1596,1396179110363332630),(1597,1139513522210095258),(1599,846779546028318867),(1600,1035941169227751463),(1602,1139516821147631786),(1606,4612194960923368480800),(1607,15435423783),(1608,1085495067438088337),(1611,14698127495),(1614,827014676888993628745944915982),(1616,508942496047685664),(1617,106115489980561),(1620,12617998493),(1622,11745312913),(1627,12953542813),(1628,106115221545105),(1633,8634112174271025766570),(1641,8043744288722673426583),(1644,8486340029207381065789),(1647,132506252345520),(1648,132506252083345),(1652,7504798597241389314228625806295080),(1657,132506252443793),(1658,129206173704365),(1660,111829881547431942942285874),(1664,1085494517279621265),(1667,106114617548942),(1668,932341891634348167),(1669,13208332681419566997551),(1670,932341341542989959),(1671,138548934877277),(1676,1572921),(1677,139102986444957),(1678,139104126632042),(1679,8892393607402762928297),(1680,7600923328665922953231),(1681,9298140877039728304161),(1682,9298239962829606625341),(1686,123709823869115),(1688,128655344123947),(1691,8855491110951476633678),(1692,1139540462795194525),(1693,13651108582384393183291),(1695,1824007880823758854),(1696,8043645193034236928064),(1699,13208386729564038815791),(1701,139101174472872),(1702,128655343083563),(1704,9335151511563211907253),(1706,8855491099955487432747),(1707,8855364976073895190575),(1708,106115422855313),(1712,85771571437601),(1713,9298086840441269624910),(1716,106114953126033),(1719,113259361722383),(1720,123709421125832),(1721,8855450582958313373840),(1726,1540350375411367958),(1727,8486484144393913065499),(1728,8855473062466562695215),(1731,119853277749277),(1732,1139539363686260893),(1734,132505111371949),(1736,72846414743955678869184710),(1737,8486430074260350001227),(1742,14698381499),(1744,9335110970919221928151),(1746,119857236893723),(1748,85771571175457),(1750,995415378242396298),(1751,1099002567986659442),(1752,117658080133254),(1754,93469629595694),(1775,1837521980254511180),(1780,9298212941231439978587),(1784,119859653066809),(1785,8634062628076712738963),(1789,1135030261869674529),(1790,188022998622278),(1793,138553096110173),(1799,8634112156672665083962),(1800,11142315362309506465839),(1803,116008611299462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546959 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c08083730ca9 0x1ac4146821e8527 0x4149879904ae 0x16c04081df0baa) (w 0x3a451440818f5a 0x544928af901d6 0x247c1c184d1091a 0x122c12b869f09ba)) (q (w 0x10f431c89de802b 0x543c48539056e 0x95c34986b10ba2 0x13e43cc87630472) (w 0x15a416140158baa 0x5600a87ac81d3 0xe54075c37b0ba1 0x16c04080150ec6))) (q (q (w 0x1e8200ac7ad0002 0x15a45a3421f9a76 0x139c0f180e8851b 0x5242ea8799043e) (w 0x22bc074c23904ba 0x136c3b1865f0c42 0x5404080010196 0x14437d401580b6)) (q (w 0x1d8c0f5875100b7 0x1ef406586210cbe 0x5440b88eb002a 0x13ec3ce40818002) (w 0x7c462483a30832 0x52448086ed00c2 0x1b8412b86930786 0xeb20f1c7c3079e)))) (q (q (q (w 0x286431e80cf01c6 0x1d4442d878903c6 0x197c3b181eb04ba 0x2043de80cb0c42) (w 0x1d42040c0150002 0x188432f86fb03d6 0x1a6c3bd41e38196 0x33c3a880610f6e)) (q (w 0x40450c8051024a 0x197c43e876303c6 0x23ca080c7bd0196 0x1edc5d28d0f00c2) (w 0x17443e187890786 0x1ac434981010f32 0x1ac404080eb04ae 0x20600a800104ae))) (q (q (w 0x7c40308ba502e1 0x9d4071830b024a 0x117421e8c79075a 0x3141e186e9083e) (w 0x197c12b86b10d26 0x3161e786e10196 0x2062ea80810f59 0x1d8c3c480c50f85)) (q (w 0x404087990f7a 0x112a040c7ad002a 0x4063a880c5842e 0xc2a02dc87d00b5) (w 0xc220b8c21717ce 0x85c0b8898d097a 0xc240e181e883c7 0x1d440a48217018a))))) (q (q (q (q (w 0x18843b181eb04ba 0x543de80cb0cbe 0xdfc3cc40158102 0x27c101408197d6) (w 0x149c2da80808407 0x1ac41e187630d26 0x80c0e0408184ae 0x352a0e3c1c707ca)) (q (w 0x152c04f899d1062 0x37f20e3c55b038e 0x95c34f8203863a 0x1e6457f87890f6e) (w 0x1eb4000801517d6 0x342c273828c8003 0x192a00ac7510352 0x178439b428d97ee))) (q (q (w 0x1ffa161c78b1ac6 0x24496874b1aae 0xb0c4798c9700c2 0x19443aa878b1a6e) (w 0xb0e1e787030196 0x18a187c4ab1a35 0xd863a88341829e 0x76a1b9c9730ea1)) (q (w 0x1cfc03581ff029e 0xdee39b87430e2e 0x14e424585cb0d45 0xdfe12b86b1074a) (w 0x1d143e484970b99 0xe564728bf68707 0x13821d1c9db0ff1 0x1f421eac49f1b42)))) (q (q (q (w 0x2d1a1f2c9df096a 0x193c06781851432 0xf543b18da5075a 0x23ac1f284290746) (w 0x1d421eacbeb0747 0x5e4030808f0776 0x344222831915ce 0x95c3b1869f1b4a)) (q (w 0x2062201c4570f32 0x100a20cc067146a 0xe8c01e8833046a 0x8cc241440387aa) (w 0xc5c5a289a9084e 0x203c07e8385048a 0x127c34b84e1134a 0x115c2ca83bc81fb))) (q (q (w 0xdf41ae833b09ca 0x1e3415d8d73076e 0x5e4030807d174a 0x1e643c4831d0106) (w 0x104c03783ba82f3 0x3694361866501a2 0x1d440a78d0b0ec6 0x197c35f878902f2)) (q (w 0x32c26d86930d3e 0x5e63cc852704ae 0x100c07e82350f6e 0x8ce00083a307aa) (w 0x972122c5650b21 0x188432f81eb0e9e 0xd763b182bb8196 0x91401a83858ea2)))))) (q (q (q (q (q (w 0x1b442588b0087ab 0x1e221eac24507aa 0x4cc4918061041e 0x188432f876304ba) (w 0x12c41db85650196 0x108e28f84b0841f 0x1e04225c4cb0f61 0x83c3ae879d1afe)) (q (w 0x1a9c60984230916 0x83e2b283d504ae 0x122c07384f70e81 0x115c3b184e105be) (w 0x1e243d083fd1716 0xd743a8820f0f32 0xf5412b869f0aca 0x127c5f5863a81cf))) (q (q (w 0x39c5f5420f89ae 0x1e84032872c8847 0xc743de80d1088e 0x1e746bf844a80cb) (w 0x20fc22b833c888f 0x2694245844700ca 0x1e243b183170676 0x108c3cc8065933e)) (q (w 0x39c26b8d89041e 0x1a4c34f86a707aa 0x8ce000823304ae 0x1d42211c2390ac1) (w 0x1d8c12e805b191e 0x16e47580cb0cbe 0x103c24c842106c9 0x34415a83c7077a)))) (q (q (q (w 0x1f0c3e487450e5a 0xfc419d831d0916 0x11c4cf8d730f12 0x1e64202846f0a4e) (w 0xf3c38182570d26 0xf402d8beb0ec6 0x26406a8018808f 0x342c5d285c50826)) (q (w 0x141c14c872b0d86 0x197c0a786650f0a 0x1e2405b872c8033 0x95c34980cb0032) (w 0x104a00cc4db0d7e 0x1b0c68583bd01aa 0x16dc3c484570133 0x1d440a786650032))) (q (q (w 0x197c3cc8527008e 0x1d8c26d86bf0196 0x1edc01e805b17d6 0x16e0008233008f) (w 0x2de0a7825d0ec5 0x17418b82d1023d 0x2bd448b86af10d2 0x50404187d30832)) (q (w 0xe9c08fc20b00ce 0xc8429f87f48417 0x1cb428a81ff01a2 0x245427f83230f86) (w 0x197c328814f0ec6 0xa6626d86bf0196 0x2584191c4e70f6e 0x1e645c8898f0552))))) (q (q (q (q (w 0x1d440d4820b17d6 0x8cc02d8001023e 0x1f2428e87a08417 0x1a9c60987450ec6) (w 0x1c0c065862104ae 0x9543a84365879e 0x956065865f06ca 0x4cc2b883750a85)) (q (w 0x5040418763133e 0x1d421bac0cb0c42 0x9543db8375016e 0x2fac05bc0cb0cbe) (w 0x34436b839e84ab 0x1f0c39687a1078e 0x54412f8d730676 0xdd618e85030292))) (q (q (w 0x1e2450484e70f6e 0x1a7c3498141133e 0x1e6426d86bf04ae 0x8cc02d820b04aa) (w 0x15c42a243a78002 0x342c515861309ce 0x1d8c293801902f2 0x1e244cf84db0d7e)) (q (w 0x1d440d487b70f32 0x82c05b8255074e 0x16e119805b0002 0x1ef205bc07b0709) (w 0x82e0a7806380c6 0x1ee466c83cd0249 0x193410580610f62 0x1d443b18c1f03e2)))) (q (q (q (w 0x219405b8117080a 0x1eda05bc0cb0ca2 0xd43a887630416 0x167c39640b7816e) (w 0x1d4208bc7c30f92 0x45c1058215842a 0x1ef42028c1f03e2 0x1edc05b87630f12)) (q (w 0x13a410f876284ab 0xd943db87990f7a 0x136c457835d0ea2 0x16721aecbeb04aa) (w 0x32e4651807d17e2 0x216462a8c3c86cb 0x35cc08b835103e2 0x1e243de825506ca))) (q (q (w 0x1ef41b0835d016e 0x16c08bc7b70ec6 0x19d202dc2330002 0x23f43a880d101c6) (w 0x27c463c42338f32 0x2b941f0897684ab 0xd762ad8825155e 0x1d44105833d0ea9)) (q (w 0x2a7a105c10b018a 0x152422384d50916 0x1ec415d8945046a 0x82c3ae879d0f02) (w 0x1a9c4a380c50ea2 0x115c3cc825709ba 0x209429288031606 0x16c085800106ba))))))) (q (q (q (q (q (q (w 0x51c06480088577 0x25ec11184bf0116 0x2b844fb84e31406 0x12440a83bf1b1a) (w 0x126182803d07b6 0x1d440f88d6f0b89 0xc14202850b183e 0x2c942c58c1e8193)) (q (w 0x2fac45f842907ce 0x73219ecaa91052 0x224270882d0862 0x5d446181ed164a) (w 0xc2c18483e71332 0x78c0a0808319be 0x1e220e6c305042e 0x1afc3cc8015802a))) (q (q (w 0x12406484db067a 0xcf63db80c9839a 0xd8606880e30775 0xaec02d833d0001) (w 0xd9629b84a0867b 0x1ab40f88d31052d 0x142c2028751183e 0x31bc3f4438586ca)) (q (w 0x18c3b143a79552 0x1a0c1c04063829e 0x18c1c0c75103c6 0x1c9c062823280c7) (w 0x1cfc320888f074e 0x1ec43dc879d0b5e 0xe14031875d0f02 0xf3c35386210e06)))) (q (q (q (w 0xcf41b282570196 0x16e15d805b0002 0x15342ea836715a5 0x1bfc3598af6818b) (w 0x22bc3b182390f42 0x32c26d869f0c42 0x13c4c782a904ae 0x2e44293883308ae)) (q (w 0x17543cc8aff007a 0xaa469f85d6809f 0x13ac35b898f0f42 0x1d8c12e821f029a) (w 0x32c26d865f115e 0x13c09e87510f32 0x13e401e8b910baa 0x1d8a027caff0a4e))) (q (q (w 0x17cc07182a90bae 0x2bfc24f880f085e 0xcec2dc8552827b 0x122c4bf840f0bc2) (w 0x134c407827f04f2 0x180415a80d101c6 0x1d8c11c87c30f92 0x1d143cc83cf0e06)) (q (w 0x2bfc2ea813d080a 0x4ce09981a8827b 0x87c2738569168e 0x22bc2ea87990ec6) (w 0x13c06584db0c42 0x1d4209ecaff027a 0x2343a841a38346 0x2260448750811b))))) (q (q (q (q (w 0x1d42048c1d10121 0x7b43a841e983d2 0x84e109875083db 0x6b210bc2170ea1) (w 0x6843a841ad83a2 0x1f603e87508343 0x1d42047c08f0ea1 0x8443a841e183c2)) (q (w 0x8ce49f87508423 0xb213cc93d0ea1 0x22943a8402d83a2 0xad649d875084ff) (w 0x1d4215dc1d112a5 0x1c043a8433b9662 0xd964348750867b 0x1d421b3cbf10ea1))) (q (q (w 0x306c3a8438594aa 0xf863f98750879b 0x1d421f8cbd70ea1 0x1abc3a8440f90be) (w 0x10be59e87508843 0x1d42223cbc10ea1 0x31fc3a8444b98be 0x11466868750889b)) (q (w 0x17a222cc1d11465 0x18f43a8445d83a2 0x7060e881c088f7 0x1d42240c85b0ea1) (w 0x181c3a844878abe 0x123e6518750891b 0x187a24bc1d111a9 0x74455d449983a2)))) (q (q (q (w 0x12ae65687508943 0x1d42258c8b30ea1 0x20643a844bd90d6 0x13160e88c6c8987) (w 0x8aa267c1d11be5 0x5543a8422b83a2 0x1346683875082ab 0x1d4226cc9b10ea1)) (q (w 0x58c3a8407980f2 0x1396661875082c7 0x1d4227bcb370ea1 0x21c3a844fb8d9a) (w 0x141e6848750810f 0x263a286c57f0ea1 0x744194451783a2 0x147640287508653))) (q (q (w 0x1d420b9c1730ea1 0x74447e40c38186 0x3e607c87508a3f 0x1d42299c1d10b35) (w 0x37c3a8453795f6 0x14e63d5875081bf 0x1d42106c20d0ea1 0x20c3a8453f8b06)) (q (w 0xd0e1a187508107 0x1d422a2cbf90ea1 0x1a243a840b38166 0x15e02b87508a8f) (w 0x1f2a285c50b0ea1 0x7bc3a8454d83a2 0x154e63a875083df 0x1d422aacbb30ea1)))))) (q (q (q (q (q (w 0x56c3a841418282 0x3e007875082b7 0x1d4216dc1d105b5 0x7440d4415782ae) (w 0x8a60e882288353 0x1d420b8c1710ea1 0x1ec3a8425f84be 0x19e033875080f7)) (q (w 0x1d4201ac0350ea1 0x78c3a8419b8336 0x146028875083c7 0x1d421d8c3b10ea1) (w 0x47c3a844198832 0xdd61ba8750823f 0x520e6c1cd0ea1 0xcc3cc401583a2))) (q (q (w 0x26c04b81da83a3 0x2a400f8b9a812f 0x2d3447584a4803f 0x14f41688033100e) (w 0xd9448d83b50832 0x9c21080291b6a 0x10340ad8067024e 0x42204dc001011e)) (q (w 0x2c6403a80b90dc6 0x35820adc03d159a 0x56c3d6851705b2 0x1d8c0a7825d0066) (w 0x404d80cb0cbe 0x9d408e86f486cb 0x33c05c82710212 0xf45668b1900ea)))) (q (q (q (w 0x1e940ad870680eb 0x4019836511d6 0x25842738298823b 0x53c03a85170552) (w 0x197c08e81a90066 0x40e8809b0196 0x2f641de40758f6e 0x2e940308127019e)) (q (w 0x47638387a48137 0x37204dc09b03a1 0xc3c39f415b861e 0x1f4482412f825e) (w 0x26214cc16304be 0x1afc3c4866504ba 0x32c26d87630cbe 0x24b414c8bf7029e))) (q (q (w 0x149c00081d10066 0x26c3c4409980ea 0x2644ad82570d26 0x2663db80750002) (w 0x4240ba82d1028d 0x58c12f848f0e1a 0x42604181410956 0x354037869b0775)) (q (w 0x1afc3618d0b0826 0x197c0a7866509b6 0x197c1b881638196 0x256c04d42998196) (w 0x1d8c3c482990212 0x26412b86930a4e 0x1edc03a800103a2 0x87423e8d4a80eb))))) (q (q (q (q (w 0x66c0e0809f133a 0x401988eb038e 0x454170409980ea 0x26340538593039e) (w 0x2b341ef822714e2 0x25c396409b80fe 0xcc5fb8d230816 0xf3c355809b029e)) (q (w 0xf40cd80cb0ca2 0x1eb4000809900ea 0x1d4000809b023a 0x385c24440978132) (w 0x3d464b853b0246 0xf24461825f123a 0x78c185830902ea 0x85c243808302e2))) (q (q (w 0x48c03b88fe8137 0x45649680a7824e 0x9d408a80cf0d49 0x30e208ec2270616) (w 0x1e2412b869302c6 0x58c3bf417183a2 0x5c400081d10eb6 0x23ac04d814f023a)) (q (w 0x1d429380010066 0x5204dc0970132 0x74408484db0d7e 0x5604d80970002) (w 0x1b9441684bb04c5 0x60402e808907de 0x230c0ba83c903de 0x78c1858309131a)))) (q (q (q (w 0x17610b84870106 0x1a4c3c482991871 0x1dfa08ec1d104ae 0x17408e875b0532) (w 0x40e8809b002a 0x25c04c80750a4e 0x23cc6b040158f6e 0x1ea02ecba500c2)) (q (w 0x108a01ac03510ca 0x4bc3b1803109d2 0xa12018c4db115e 0x56c03e870d07e2) (w 0x4040d78031082a 0x543d687bd0902 0xa12018c00100a2 0x1f4386898d06ce))) (q (q (w 0x1a4c02e4051842a 0x256c38381d104ae 0xe0440b82c300a2 0xd43d687bd0062) (w 0x742018c001002a 0xc401a87ad08ce 0x424081010063 0xe040184051802a)) (q (w 0xc6000801500a2 0x1d8a028cc8f04e1 0x543de80310682 0x188432f821a802b) (w 0x543db40318196 0x26342688146802b 0x17629c821500fa 0x1cb203ac0f51019)))))))) (q (q (q (q (q (q (q (w 0x400a805d0272 0x4342d6405d8f5a 0x2840484097821e 0x23cc64b807505b2) (w 0x9d46b4830a80eb 0x38c09180cf18f2 0x197c15482d30b5a 0x29a04cc2390196)) (q (w 0xc1c13a8c79019e 0xcc3b182930132 0x5457f80cb0cbe 0x1eb403a8d610002) (w 0x2bfc149803d00ba 0x1d60008033002a 0x33c51586f904a1 0x3d464b81230122))) (q (q (w 0x94c066409991e6 0x61c30a85a30246 0x1bfc27380e301ca 0xaa44b085ad0522) (w 0x22bc06586210cbe 0x26e0a6823909b6 0x139c2d3843b0b91 0x136c457830915e6)) (q (w 0x26c183827518f2 0x97411c8745012e 0x25e0e880cb0cbe 0x45411380cf04a9) (w 0x32c32f80971ac2 0xf401982930132 0x1743b187ad0352 0x1d4000801515fe)))) (q (q (q (w 0x2584579830880eb 0x185407186de812f 0x26606780d30246 0x2641d68d3f0f41) (w 0x87c0a684eb0d6e 0x197c457876304ba 0x13e40e880cb09b6 0x1d4293800100ba)) (q (w 0x1ef2000c01515fe 0x17400080318062 0x1c52000c01515fe 0x2fdc2e440158066) (w 0x40628afe80bb 0x26e10d87bc80eb 0x1d457f803100f5 0x16a018c05b10ca))) (q (q (w 0x110a03ac001027a 0x1adc04c86150802 0x1d8c10f818d09d6 0x1840ed81d9029a) (w 0x115c0f8897b0143 0xefc0ab84e30f32 0x1d41ed85d5102a 0x136c34f8651115e)) (q (w 0x149c57f82570196 0xc402d84f90002 0x23c11984c28063 0x9740a487bd03d6) (w 0xc4065865f0c42 0xc602d876315fe 0x23c03d8b9f1739 0x2c0c09e840280eb))))) (q (q (q (q (w 0xaa419140a78002 0x2e440248517012e 0x47c0d481d1014e 0x1260188001007a) (w 0x2e3422b81f10141 0x55c40a83bf09c6 0x1a7c293804f07b6 0x22bc065865104ae)) (q (w 0xc40e8803d09b6 0x40248aff09f2 0x1260f587bc807b 0x1d41ea809b15fd) (w 0x188432f8033048a 0xc4000803d0196 0x25e05b8000809f 0x219457f804900f5))) (q (q (w 0x25c06586210cbe 0x1d203dc03d009e 0x197c01987bd03d6 0xc401e80cb0c42) (w 0x25c57f876300f6 0x1cfa018c03d009e 0x4240bc87270256 0xe8c07e82350062)) (q (w 0xf6000805b0066 0x35fc03080d10775 0x1d8c0bc804f973a 0x3f411a81d10062) (w 0x402d80330746 0x11c000403d807a 0xdd43db4047807a 0x1a4c0a08a0909ce)))) (q (q (q (w 0x44cf82570d3e 0x1afc01887890066 0x1d602d81d109b6 0x1e2403a82990f6d) (w 0x149c01880470ec6 0xf601e805b03a2 0x1c9c03583610a3d 0x324182875d0f02)) (q (w 0x74401e835d039a 0x4018805b0066 0x38c06883ac807b 0x142c28f87630f32) (w 0x77c18280310baa 0xf40008aff027a 0x1d610b81e8808f 0x22bc02380e90ec5))) (q (q (w 0x32c26d865f0c42 0xc401e813d15fe 0x2df4032403d8002 0x39c20a84d7041e) (w 0x1a9c34f86930062 0xcc000803d04ae 0x13a023c05b03a2 0x82c080875d07ca)) (q (w 0x42c401882508ae 0x401e8031008e 0x11e02d81d10066 0xf408b80630f6d) (w 0x213a023c0470002 0x143c2ea8335135e 0x1242a983430f82 0xcbc099825d0292)))))) (q (q (q (q (q (w 0x32c310865f0062 0x1d8c000803d008e 0x1d2000c04715fe 0x4cc12e81eb0292) (w 0x1ef406586210cbe 0x11c01e800115fe 0x108409340018ec6 0x5240f881ec8063)) (q (w 0x32c32f8b810bda 0x11e047827d007b 0x150403885490591 0x3401d81850c4e) (w 0x17143fa82730cce 0x11c0fe87fb029e 0x1b8433882390736 0x32c32f86510a5e))) (q (q (w 0x1eb43e187b70276 0x10a400087630eee 0x81c03e872c808f 0x1fc201ec5ed007a) (w 0x9841fd82ad0a26 0x107c01e816d0b52 0x149c263864b0b32 0x1eb43c483c30f6e)) (q (w 0x188429786e10f86 0x34c30b40498196 0xbc25383591bbe 0xc741ab8b890f42) (w 0x1240e887dd0f9a 0x95c35586930d3e 0x1f0c3db852f0786 0x1d8c3bb87ad0f12)))) (q (q (q (w 0xbe2ec8001008e 0x23ac041808f0349 0x11e017842908ba 0x38c21581e10251) (w 0x152c3b188c70c9e 0x20c0c288eb008e 0x10a4017845d1242 0x11e0008776805f)) (q (w 0x17b40f8803100cd 0x11c09d827d011e 0xb2403840318f5a 0x189c36c800d036e) (w 0x634333862504e6 0x194432f82ad0516 0x9dc33886e10712 0xee42e285b304f6))) (q (q (w 0x7f433983cf0196 0x4ec3e1839b0002 0x1eb43db8031191e 0x442018c763008e) (w 0x4645fb404991e6 0x1fc2027c7450e5a 0x1ae421b8513037a 0x13c04982070b0e)) (q (w 0x16643708081083e 0x1ddc29383cf0c96 0x1eb43c483c30002 0xbc01887b70f86) (w 0x1ddc3d6813b0bb2 0x131c3bb40318002 0x10ba02dc001009f 0x7c425e40638696))))) (q (q (q (q (w 0x1c1436d8821030a 0x18c3d08745076e 0x1ddc3b1844f0762 0xe7a031c7ad0002) (w 0xf143318599058e 0x11bc28085c70e5a 0x19612b8693063a 0x27c1db86d31251)) (q (w 0x1afc032854b0362 0xc742ad852709b6 0x1edc09d80630f12 0x1e643b187770f5a) (w 0x42c017800117d6 0x342c3bf40638062 0x16a41548bd080cb 0x2f9440581f107ae))) (q (q (w 0x136c35f84ff0a22 0x342c47740718f6e 0x1c43c484db0d7e 0xbc02387b7191e) (w 0xc403181c109ce 0x1fc1a583b2805f 0xe4c3c4407187be 0x7443db8a0f00e2)) (q (w 0x18c0e084e7005e 0x17ea017c0010062 0x38c147812100c2 0x12bc3e440318642) (w 0xbc3b1827d0eee 0x43bb87ad0276 0x3540fb8030805f 0x9c405a826d019e)))) (q (q (q (w 0x60a018c0cb0cbe 0x9fa031c2df074e 0xa413c89a90a76 0xb7c5588127109a) (w 0x2ec203ac067011e 0x12fa03dc3db011e 0x138c4fb882915a6 0x1062040c3db102a)) (q (w 0x1c9a007c075001e 0x7c40fd8cdf07da 0x24e09b872680eb 0xf63e1827d0079) (w 0x2ac425b868b0e59 0x17b43a282a9040e 0xf3c33886570cba 0x1f0c01e827d012f))) (q (q (w 0xef44558ba4807b 0x2ac43c48457076e 0x7443ee800f05be 0x1ddc3b1802f007a) (w 0x95c34987b70002 0x21342e08018801f 0x1b3c2a489a90a52 0xb7c55884b5076e)) (q (w 0x7f42ef81d10fba 0x1d8c0178527001e 0x1f0c3db80010eee 0x3e1e786e10ce2) (w 0x12ac05c84210011 0x7c4103872d0896 0x1f0c3bb808303ca 0x13ba00cc3cf0ce2))))))) (q (q (q (q (q (q (w 0x4413989150472 0x199431b860d01aa 0x76c0c681d10cce 0x7f40eb8c8d045a) (w 0x1f241588019191e 0x194432f86bf001e 0xf3c06584db0ce2 0x43bb87630a4e)) (q (w 0x159a007c7c30f6e 0x18c3ee8745055e 0x3c3bb8763005e 0xe443bb40118002) (w 0x2e9404a872c8033 0x7c466f83b707da 0x19c434981e503a2 0x1ec3c483cf04ae))) (q (q (w 0xbc00887c90032 0x1edc00087770ec6 0x144455e4011801e 0x139c21484ff09aa) (w 0x15cc2938d1d0382 0x7c467040198f6e 0xf615887390cb2 0xf40e8827d0061)) (q (w 0x1afc00c87c90562 0x323c1e784db0ce2 0x43bb87630022 0x3e017800f0f6e) (w 0x524008c0d104e1 0x197c2f681f103da 0x2bc32140198196 0xec00681b5032e)))) (q (q (q (w 0x1fd45c0826d04e2 0x33a2017c14f0b8a 0xab45c082ab0296 0x8b4017875d0472) (w 0x1f438d402f83fa 0x9f42f68019040e 0x9cc006860c8033 0x18440a785c50cca)) (q (w 0x1bfc148818719d2 0xbc17a827b04ee 0x3611c81d103fa 0x2d6a017c3f50905) (w 0x38c06f403b8002 0x25604784c300c7 0x183200cc0190f31 0x9cc33280d50dfe))) (q (q (w 0x1fc507409b8cce 0xaac0b380128143 0x19742f68b81055a 0x4e11c80cb0cbe) (w 0x9ec13b816d05d5 0x188445784090026 0x14bc06584db0ce2 0x149c3b187770472)) (q (w 0x29e000800f09f2 0x283c03e80630955 0x401d877700c7 0x155441640af814e) (w 0x34fa05bc0cf11c6 0x11413981cb002e 0x34ec27586b7016e 0x149c20287a107fa))))) (q (q (q (q (w 0x32c32f81d109f2 0x1f7411c84db115e 0x29c000800f0eee 0x12aa00bc763015e) (w 0xcc6d4844b19a6 0x2be4ff873a814f 0x9ec13b82ad0181 0x19cc6468ca109b6)) (q (w 0x1d8c11c80470f86 0x5c00784f90a4e 0xbdc0ea82e6816f 0x48c07185ad0c9e) (w 0x197c06780d31702 0x8e40e880cb09a6 0x3061b686548173 0x197c31081d30cdd))) (q (q (w 0x169a062c2b10cf2 0x53427586150802 0x4fc30882730c6e 0x1bfc071818711c6) (w 0x188445785ad0522 0xbd413d82770cbe 0x8e405c80cb09b6 0x2dc0e880470ec6)) (q (w 0x5c00784f90a4e 0x9dc0f98ce8816f 0x1d1432b8c3504f6 0x13e429385d905b6) (w 0x136c457852f0ce2 0x19c43d685210472 0x400787630a5e 0x32602380b7002e)))) (q (q (q (w 0x2b941578a990cb1 0x1f2416d862d0e8a 0x1d8c2978671007a 0x5c000800f0192) (w 0x2bc201ec047016e 0x53413940b787be 0x9f405c40c981aa 0x1d8c01e8017008e)) (q (w 0x1eb2007c00f15fe 0x38c02240178276 0xa42298338807b 0x147432780e3081e) (w 0x23c26c84e5030a 0xaac46c40b9801e 0x19740a880b10402 0x197c5c08c790bda))) (q (q (w 0xf3c33882050196 0x169c3c4835f04fa 0x251c11c84db115e 0x1f0c3db84e909ba) (w 0x405c87770f7a 0xc52058c763001e 0x2e600080e301ea 0x3c066c0370f85)) (q (w 0x205c223804881bf 0x494067803c8093 0x256c3c9403d824e 0x19ac01e806100fa) (w 0x22bc12b86930cd2 0x12411c803309b6 0x4058803b006a 0x3c01a4049801e)))))) (q (q (q (q (q (w 0x3c25980ca81cb 0x8e433440e78472 0x3a600780010ea6 0x159407480950ec5) (w 0x3c26d88af0066 0x33e413586a0812b 0x1d641338755063a 0x3d6007875d0ebe)) (q (w 0x1e4c3c683c70a45 0x19ac01e806100fa 0x25407a823901fb 0x1a4c2b283e301d2) (w 0x3c26d88af04ae 0x2c40e880330092 0x5ac0a888d88093 0x16ec2c084fd0802))) (q (q (w 0x2f1c0c5835f0b4e 0x1d9c3b889810d02 0x251c35f876f0ef2 0x136c457823909ba) (w 0x31e405c88e2812b 0x32c32f85a10173 0x1243b180e5012a 0x3c058803303a2)) (q (w 0x3f41f140e98002 0x8e4072809501d2 0xcc0e880490ec6 0x95c34980010162) (w 0x12600784db115e 0x64431a823b0e99 0x11a40eb81b50326 0x53c28a860904ee)))) (q (q (q (w 0x1d7c3a98761070e 0x43ae8e0f0e22 0x32c32883cf0ce2 0x3c26d88af0d7e) (w 0x15d45d040958092 0x1dc44c087751c22 0x1eea058c76f0ee6 0x3a61e786711706)) (q (w 0x251c02480950162 0x194426d86bf09ba 0x3d6000800f0196 0x53c70882f31701) (w 0x22f207ec2390b62 0x5342a48d3f1a72 0x8140eb83ff027e 0x1ecc44c81fd0ce6))) (q (q (w 0xaa415582ad01fa 0x3d40c7877b0b62 0x404a82390162 0x19441e786e10ce2) (w 0x136c35f80cb0cbe 0x12400784dd128e 0x2c43a940958bb2 0x1afc06586510002)) (q (w 0x3c26e894709b6 0x93c2c240b18092 0x75c21f81910b4e 0x245428a80d501a6) (w 0x1d7c3b08219029e 0x19443ae8e0f0e22 0x136c45786bf0196 0x3d60588049001e))))) (q (q (q (q (w 0xf3c338800d0f75 0x32c310865f0ca2 0x12400784db115e 0x74407a85d90162) (w 0x20bc1f9400d812a 0x4260c781018ef6 0x2540e880f5001a 0x1d52006c0b10092)) (q (w 0xe741db8061075e 0x227c234831906ae 0x1d940a78915139e 0x1d74707875f0ec2) (w 0x32c32883cf0dc2 0x13744a384db0d7e 0x340588049001e 0x12400780e8812b))) (q (q (w 0x3f421a40e98162 0x74207ac239031e 0x314158814f0136 0x3d43df87b101d2) (w 0x2c400680950472 0x194432f86210092 0x1754006c00f0196 0x663b080470032)) (q (w 0x4e27c827d0025 0x6600680470032 0x18a2024c07d141d 0x11e402180d30a5a) (w 0x95c353864f008a 0x136c45781d11a76 0x38c47183968087 0x10e11c87a10086)))) (q (q (q (w 0x1d8c01e80490aca 0x3427c800f0002 0x10a022c019008e 0x13e400085a10172) (w 0x11c065865f001a 0x1143b1800f0032 0x236200cc05b001b 0xaac15680d30296)) (q (w 0x16c401c83f303ae 0x1ef42f7818f0ef6 0x197c11c80c90ca2 0x7f40e8800f0196) (w 0x1eec6aa81008073 0x3402387630072 0x8ca006c019001e 0xe8200cc0cf0732))) (q (q (w 0x1ae403583c70a56 0x3447740398d92 0x1d14157867e808b 0xd5c01781ca80b7) (w 0xc743e6848b087a 0x1e24186865b0786 0x3943db87ad0c96 0x3c12b8693008a)) (q (w 0x7f4235402f8f86 0x19443bb87bd008b 0x4017800f0196 0x23cc233402f8f86) (w 0x12401a87dd0f5a 0xbc0e88001001e 0x19440228776805f 0x1ef401780010196))))))))) (q (q (q (q (q (q (q (q (w 0x3457f87c3001e 0x49c00c8124805f 0x11600780010092 0x1f0a04ac14d04e1) (w 0x1d8c0008d19012e 0x25e017800d008e 0x37a04dc2b10f91 0x29a04bc047012e)) (q (w 0x2c62e0868b160a 0x2e639481310e81 0x31639386230e3d 0x4c439b86230e7d) (w 0x36a2062c1d1018a 0x135c05880331306 0xbc57f8035008e 0xd604b800f001a))) (q (q (w 0x112c255807d0031 0x6600780cb0cbe 0x11a058c1370e5d 0xde0078035006e) (w 0x168401b80190df9 0x25c0078001008e 0x17043ee4019806a 0x35bc3ff403589ae)) (q (w 0x2ac46d4403783fa 0xd43de80370da2 0x1944000800d0ec6 0x3c04b802f0196) (w 0x157200cc019008e 0x135c00c86fd0b82 0x25c017800d001e 0x35404a400d808e)))) (q (q (q (w 0x3c00680cc8033 0x7c578400d808e 0x107200fcc9107be 0x1ef43db84e9057a) (w 0x17642b980e7055a 0x13744a386bf008e 0x3c3b184db115e 0x18c009c013001a)) (q (w 0xbe3b180470002 0x4e3b18013008d 0x327405c83b71561 0x10c27c84e90cd6) (w 0x18403e87a11a76 0x136c01e8693115e 0x744019823904ae 0xbc009880300f6))) (q (q (w 0x11c00780010ec6 0x19142804013801a 0x139447c842f0b86 0x6ac03482b51b6a) (w 0x2bfc085800f011e 0x1e22017c00d17d6 0x1a7c3d687b70406 0x2fac3cc8aff04ae)) (q (w 0x35f201ac013005e 0x195a01bc2df01a2 0xdc01ec74504fa 0x1d8c3db8789063a) (w 0xf3c12b86710d3e 0x2bfc0178beb0f32 0x10e01a8013008e 0x18e0068803014d))))) (q (q (q (q (w 0x1edc3c4831d006d 0xbc12b869f00c6 0xd402181d115fe 0x7a009c0470026) (w 0xaac0ac401f80fe 0x1b4361806f1646 0x1e6400f86650f12 0x7c43db8c8f0232)) (q (w 0x7ec39681f703e6 0x11ac647869d00b6 0x1ef43b180470002 0x19c40098d4d0f5a) (w 0x188432f8651079e 0xbe006800f0196 0x46439681fb02d1 0x31e404c8b26806b))) (q (q (w 0x197c3cc80c90bda 0xd413e82390196 0x1d8c02380e70556 0x340416e40358026) (w 0x17b439682a903e2 0x2bfa01bc5e70cba 0x2bfa01ac02f006a 0xd43a282af01ce)) (q (w 0x5c0238763005e 0xd5441c4017808e 0x33cc1f68a990152 0x7ec34e872d00c2) (w 0x11c2358c8f03e2 0x1ef406586510ec6 0x3400780170026 0x2a7c218811a805f)))) (q (q (q (w 0x38c3a284b505be 0x39c3bd82a9055e 0x1d8c0068017008e 0xd6009800f0f7a) (w 0xd401e827d006d 0x1d8c1e78671005e 0xd60068013008e 0x425a8cf30149)) (q (w 0x42457f403786de 0xd401b87bd005e 0x3c0238013002e 0x2a1c28c4013801a) (w 0x1ddc04d80e6802f 0xbe00980010ec6 0x9c415c81f70479 0x19c417e85ed04da))) (q (q (w 0xd6065865f079e 0x11c1c880130f91 0x316c05440378ec6 0xfb4679876b12fe) (w 0x1843b38d210376 0xee01d8036807b 0xc2021c27d0089 0xcea02dc1d1029e)) (q (w 0x8cc0138295030a 0x49409382f501c6 0x197c0008049008a 0xdc00780cb0c42) (w 0xc2022c03b008e 0x53c17b803185f2 0x18e0e887b91c22 0xfc29a8d9301d9)))))) (q (q (q (q (q (w 0x1c9c2768135003e 0x16c31b862f0f4a 0xbe40fd82371646 0xb9415986c503e2) (w 0x63c03182b10d0e 0x1ef4023803b008a 0x1884328802f001a 0xcc00780130196)) (q (w 0x3bc66f401f806e 0x116058803b87da 0x2d14213822f167d 0x275406884e109a6) (w 0x16e66f899907ce 0x16a034c0c5015d 0x266406380691a32 0xcc66f83b707ce))) (q (q (w 0xec3de807b03a2 0x16c0f881e480b7 0x43b183cf0ce2 0x11c022800f005e) (w 0x340098037003e 0x1842ff803c805f 0x63c70885fb03e2 0x43a987710ede)) (q (w 0x4c0658651001a 0x6017801f001e 0x18c70882b10061 0xc60e8814f0f7a) (w 0x1ec43dc80750d0d 0x1d8c06586510062 0x3c009800d0002 0x6017801f006e)))) (q (q (q (w 0x11c021803b02f5 0xdc00680cb0cbe 0xfc00c8158801b 0x7dc362863709da) (w 0x42459182f903e6 0x353434382b10566 0x13e43de87630f92 0x32c310865f0002)) (q (w 0xdc0e8800f0026 0x1212000c047001a 0x3134258400d87ee 0x4e6a085ea801f) (w 0x1dca00cc4a70f11 0xa24000401f8aba 0xc61548602805f 0x201bc23f0001))) (q (q (w 0xafc000403d8482 0x10e0cf8000807f 0x2022c1a30001 0x40c0004047864e) (w 0x18e07f800080b7 0x2034c0f30001 0xa84000406d81f6 0x1d6152800080df)) (q (w 0x203dc2a30001 0xa9c0004095859e 0x2660cc8000812f 0x204dc1a10001) (w 0xb0400040a5858a 0x2a61218000814f 0x2057c2cd0001 0xa7400040b18596))))) (q (q (q (q (w 0x31643780008173 0x2063c8cd0001 0x284c00040c99392 0x34e52f8000819b) (w 0x206ac2bb0001 0x2ce400040df954e 0x39e436800081cb 0x2074c1bf0001)) (q (w 0x2e1c00040ed94f6 0x3ce546800081df 0x207acb5d0001 0xf8400040fb879a) (w 0x3fe470800081fb 0x2080cc7b0001 0x32140004103889a 0x4366ac80008213))) (q (q (w 0x2083c1070001 0x123400041159952 0x46e65b8000822f 0x208ec4970001) (w 0x174c000411f8932 0x4ae0af80008243 0x2097cd9d0001 0x2eec000413193a6)) (q (w 0x4d626280008267 0x209bc3370001 0x31ac0004139899e 0x4fe3308000827b) (w 0x20a0c56b0001 0x2ca4000414b8822 0x5464428000829b 0x20abcab90001)))) (q (q (q (w 0x289c00041598d0a 0x57e5d5800082b7 0x20b1c9c70001 0x16ac00041679a5a) (w 0x416082800082d7 0x20b6c67d0001 0x13ec00041718ca6 0x21e043800082eb)) (q (w 0x20bcc50d0001 0xca4000417b865a 0x5ce0b980008303 0x2061c0c30001) (w 0x241c000418798ca 0x3e607c80008317 0x20c6c5330001 0x834000418f8a6e))) (q (q (w 0x64e29f80008323 0x20cbc5450001 0x219c00040b38166 0x66e2a380008333) (w 0x202bc0570001 0x12e4000419f84ca 0x3de07b80008343 0x20d1c9310001)) (q (w 0x69c00041a5848e 0xbe01780348003 0x12c201ac21100f1 0xae04685070056) (w 0x40a03cc91901f5 0x3a046c147015e 0x23c043833d1222 0x65c47540af832e))))))) (q (q (q (q (q (q (w 0x5d404481a481f7 0x205c22341038106 0x16c08184c3024a 0x584228417581f6) (w 0x11419d8179056a 0x36b42fb4161811e 0xd340a3856319ea 0x1be0a8806f007a)) (q (w 0x10e436085030f6d 0x1f242c685e309ea 0x1bc35187ad0f42 0x22407e81370292) (w 0x58403c84e70012 0x38c034806d070a 0x1e6402280830206 0x1160ba80fb032e))) (q (q (w 0x65c1b98a49071d 0x1b2a037c08f181a 0xac606806f0c8a 0xae0cb808f001e) (w 0x1e843e4844106e5 0xadc12b83b70d4e 0x2e4015806901c6 0x23c0078029081e)) (q (w 0x21c272833d032e 0x3e3d68175008a 0x8bc5e386f100f5 0x34640678195088a) (w 0x1e64044812917ee 0xae0cb82570d3e 0x15243e182130b25 0x1e241db861d0786)))) (q (q (q (w 0x23415b87bd0f42 0x11c0c780f90202 0x3c0ba80fb0056 0x26c0c2819b008a) (w 0x124c265406f82e6 0x1e843de87890e8a 0x1a9c03780e300d2 0x114007817504ae)) (q (w 0xaa433f406f8f5a 0x19c407d802b0326 0xf3c35580eb00ae 0x5d4022800f00de) (w 0xae5fb84c8801f 0x1bc00780690d46 0x3e3d6819702ea 0x1160cd81870221))) (q (q (w 0x12402380cd1ac1 0x12ac092847b0112 0x19a023c00f01f6 0x172024c0af02f2) (w 0x65c062802709ee 0x1f409380690d46 0x358403e81270092 0x1140ba804700d2)) (q (w 0x124093400f801e 0x3c3d64027811e 0x11622f83d2801f 0x1dc2006c49b0019) (w 0x5dc0f640478dd6 0x922024c7ed0ade 0x51a033c60b03ce 0xd604c818f006a))))) (q (q (q (q (w 0x49a037c175004d 0x1e6004808902f2 0x3ec041810300da 0x46c1a88d728107) (w 0x21e25581970336 0x1ec15482fd0eed 0x346426f826f045e 0x65c06586790cbe)) (q (w 0x1bc0ba800f010e 0x45c044815480f7 0x15c14140878326 0x1ec04382a90106) (w 0x745e1407b81f6 0x112c0868215180e 0x66c1a88d7300fa 0x177c3bb407d832e))) (q (q (w 0x19e42aa842103e2 0x3c03e80090196 0x18c034806f02ea 0x17ca037c07b00da) (w 0x7c402483250af6 0x51c01e87770bda 0xaa4004808902aa 0x1b403184f30506)) (q (w 0x1bc02b8d190322 0x12607d808300f6 0x2d8a037c0c30249 0xedc05a889d0c46) (w 0x30dc0e481f10daa 0x267c21080b9006a 0x1ddc3ec8da904f2 0x3c03e87891a32)))) (q (q (q (w 0x6400e808900d2 0x1a7c0048555019e 0x18c036807904ae 0x1bc02d8049004e) (w 0xb5200cc1970f32 0x3c00c80570076 0x18c036807900d2 0x37a2007c04900de)) (q (w 0x662f5847906b6 0x1e8c39d8df10b11 0x1cd43798778804f 0xd63b887670ed6) (w 0x51a01dc97f0909 0x11d2024c55b0262 0x2bfa02bc7a10d46 0xd0c00440798166))) (q (q (w 0x1b4031800f0132 0x3e007806f00f2 0x1be2cc8d870e89 0x1e645e823110fd) (w 0x1ee2fd8d8103b1 0x1f60ae81c50225 0x92430280070359 0x5c405283031422)) (q (w 0x62400b408381e6 0x5e2e285fb02de 0x5140c6825b1aa1 0x2260a785b2810f) (w 0x23627a884303b1 0x23e01f80c7060d 0xecc04cc0610119 0x7c418b890d14ea)))))) (q (q (q (q (q (w 0x11fc1c68dad0866 0x2e42fa85f10c0a 0x156c0008811030a 0x6214800f1242) (w 0x7c40c280670211 0x3b2033c1db03ba 0x53c2fd8067030a 0x2b6c00b409b814a)) (q (w 0x160419f84db115e 0x13d43608d47029e 0xd1412440178ae6 0x2be0528181017e) (w 0x1eb43d084910f91 0x25604a82288167 0x24205fc2250b2d 0x30e09281230042))) (q (q (w 0x262039c07311ed 0xaa403a8157030a 0x266061800e80eb 0x262063c185052d) (w 0x5140d640cd827e 0x3ae08e81590492 0x1dc09240ed800a 0x1d603a85a881f3)) (q (w 0x1daa07dc27d05d1 0x442009c76d0026 0x13c00740fd80d2 0x406263800e809f) (w 0x122c0a9867b0f59 0x2fdc0a6812b06ae 0x3c0838009017a 0x49401080610066)))) (q (q (q (w 0x40e02780fd0246 0x40c26d8bf707b9 0x48c067803303a2 0x2843e1804f01fa) (w 0x40e02780fd024a 0x14c025894b0ca9 0x1e72089c1590012 0x32040964117833a)) (q (w 0x45c0a7812c8263 0x45e065865f0262 0x1dda096c13f0011 0x4643e487450b12) (w 0x95c3588d190bba 0x45a08cc0cb0cf2 0x12c0238129019e 0x3c0ac8009030a))) (q (q (w 0x44c26e8947025a 0x22089c7ad0baa 0x44e08981591176 0x2fdc08bc1f50f31) (w 0xbbc08980ff0263 0x44c07f8bf70f32 0xfd40954113801e 0x1eb2095c48b14a6)) (q (w 0x17ec3b741138226 0x7742ea8aed03f6 0x184065808d0ca2 0x3c06c82ed0252) (w 0x4de0028159030a 0x2bb2098c1130262 0x1ddc04681dd03f6 0xbb409480610baa))))) (q (q (q (q (w 0x140ac818501b2 0xada0a2c0cb0ca2 0x156c04a8505151e 0x256081800f0a96) (w 0x5263cc8bf705dd 0x44c0078131028a 0x2fdc23841138f5a 0xc6018813c8263)) (q (w 0x4a40fd807f0e59 0x4b43bb803100ea 0x44c5cc8113001e 0x2dc229812880eb) (w 0x14c42540b780fe 0x34642548776827b 0x44c081800f016e 0x44e5b5811c816f))) (q (q (w 0x4720a2c00f10ca 0x36c00381518176 0x1d405b800f02a7 0xc07640b78246) (w 0x1d60078075016e 0x175400081190f59 0x2de081807500b6 0x1d402d80950f59)) (q (w 0x1a9c03480e300ae 0x16c05b879904ae 0x6e439d405780ea 0x1a8c2f5879b0f46) (w 0x4c02b8001012b 0x38c08180b70f32 0x15e03a805b00d2 0x136c5fb80d107b9)))) (q (q (q (w 0x16c2ea80b78f32 0x1bbc3b8415580ea 0x55e3b687670ed6 0x4d41178c8f04d9) (w 0x197c68c865d0552 0x1a9c0ab810b0196 0x38c02d806904ae 0x1a8c08c844882af)) (q (w 0x38c02d806902ae 0x1e6402285be8233 0x55408c82570d4e 0x38c081800f00ae) (w 0x1d2022c07500b6 0x101c3d64057818a 0xedc35880010d46 0xed41d9825706f2))) (q (q (w 0x22c2ea83310716 0x16c034806300ae 0x15e081804500ea 0x1b2c1ef82a90cb1) (w 0x3c000855b1152 0xed2000c08b0656 0x22a419983d106f2 0x19e4031800111d6)) (q (w 0x254045805b0196 0x40c3cc8013018a 0x1d402d806901c6 0x51a000c057008a) (w 0x3dc1f5851b017e 0x534021853b06d6 0x2dac05e818b0222 0x3c149812d0186)))))))) (q (q (q (q (q (q (w 0x49401080330206 0x2da009c0010246 0x4e00980010066 0xdac29d83eb1a3d) (w 0xf4a022c225029a 0x3dc0a380450412 0x61400480bd0222 0x15a40618b6b012e)) (q (w 0x3c009842902be 0x1840e880330206 0x409181250042 0x4e408384168027) (w 0x12e0258158808b 0x49400980450291 0x3f400780010066 0x28409240138002))) (q (q (w 0x4009804581fa 0x4e07f812c8003 0xda404b4057851a 0x2f405d8147029a) (w 0x15c06f8123011e 0x4c007812d0292 0x4e00988eb0002 0x15e113898b0615)) (q (w 0x1eb203ac0a501e9 0x95c358811b0706 0x403a87130002 0x52204ac0ff011f) (w 0x4c04a808f0272 0x1ac0ee4013801e 0xc07c80c2811f 0x314009c00f0026)))) (q (q (q (w 0x1e842498598812b 0x21fc03580668143 0xdec050877f0e4a 0x1b4034854b12b6) (w 0x3c06586510852 0x297400985d500b6 0x23a033c001012a 0x17343bf872510fe)) (q (w 0x19c3518b47030a 0x1ac4214806900c6 0x3c065865104ae 0x297400985d500b6) (w 0x1f40904067812a 0x1ae05780a5010e 0x1ac35185cd0891 0x95c3588a5d00ce))) (q (q (w 0x1a40718001001e 0x52404a801300b6 0x4e007801300b6 0x234328809b1b01) (w 0x61401b80830196 0x2c640cf80f302e2 0x68a01bc12900c2 0x17ec6c0406786da)) (q (w 0x1ae0778185011a 0x119429885bb0c31 0xf2c23181b303f2 0x1f2439685fb0b8a) (w 0x149c1bf806f11ca 0x1c0c12b86b10d46 0x1ac2b987ad079e 0xdc2ea842900ce))))) (q (q (q (q (w 0x35c0948b1900c2 0x4007812d0236 0x201bc0130bf2 0x2cec22a406780ea) (w 0x68c4ba84c10756 0x2409480d50296 0x3c43281450236 0x21409e406b8bf2)) (q (w 0x17e4004815913ca 0x15f46a3406f8026 0x76c2a68d810b32 0x95c35887c300f2) (w 0x136c35f80cb0ca2 0xc6448a40758d46 0xedc4728d9109d2 0x1ef426d86bf0b32))) (q (q (w 0x1e943c1801680f3 0x18403a80790f5e 0x2fb406b86a30252 0x19c0358acd00de) (w 0x3c01b87bd0baa 0x57201bc0130002 0x19e05281090a76 0x1a8c12b8b730f41)) (q (w 0xb40a1824900ce 0x297446083b306ae 0x22c2ea80d90662 0x4c000800f018a) (w 0x16c036806901c6 0x22c45a402d806e 0x18c02d802d018a 0x10a2016c013006e)))) (q (q (q (w 0xc442f28ac70a12 0xde0bd836d1216 0x19e351831304ad 0xdc3cc84f9072a) (w 0xb40bd811b0026 0x18404e406b8002 0x384307805906fa 0x104138835706c6)) (q (w 0x344230845b08e6 0x21fc3cd83fd08ea 0x197c396845f0e7a 0x32c033862b0d4e) (w 0x149c3cc839b04ae 0x3c01b806b0d46 0x4c566802d02f6 0x1e6a01bc0010236))) (q (q (w 0x95c2cc86a70946 0x1a8c1da83b706ae 0x13c4060802911f6 0x46c01b80050116) (w 0xb43cc817b0026 0x2edc00440378002 0x1eb2020c013005a 0x16627c83950992)) (q (w 0x19e3cc845f0991 0x1e943c180170f51 0xd5c02c80670342 0x4a40a68c1900c2) (w 0xbc40a2811b01aa 0x1ef426e894702f6 0x4c0168037001e 0x4c200bc0010082)))))) (q (q (w 0x5ec08d86a30056 0x401682570d3e 0xdc5db80ed002e 0x4e0168013001e) (w 0x1e8c39d845f1751 0xf3c2f586ab0f36 0x38c02d80690d46 0xb40bd87990026)) (q (w 0x15b43a240138002 0x46c5fb8dfb0f5a 0x400bc03302f6 0x12c07540018026) (w 0x255c115801a8027 0xdc8eb0286 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1835123),(6,1013430326977052786),(7,46),(8,170430141235238),(9,8633769861112631549999),(10,10335961121),(11,15033966625),(12,7018337715371194147915092969775130),(13,321263943251698059261758038498906427252783),(15,1080969474155085857),(17,1080969473484251200),(19,792357795512924290607212929056),(23,309519466605533042659110993952),(24,864774151448567840),(25,1761313),(26,623992510003987377580067520538),(28,7464753769368126177029977337618449),(29,1013430326776103066),(30,12148170866),(31,12953559221),(33,15772000427),(34,123159195418657),(35,7342811701981568587541956738416682),(36,9335137998011389788328),(39,16107700256),(40,1396242332080529430),(42,703177749821736581388625387526),(43,132504104534161),(45,1794203),(46,72543814282106352786219100),(49,1269899),(50,886432775574753179074023841839),(52,1286299),(54,1269907),(56,9335137998015282405521),(57,117658080125067),(61,91282754853966965561966606),(64,76171219024837537380819100),(68,56628070441002),(70,26391433527310),(72,7600707155339020124207),(73,1035907085978050593),(75,11946770586),(76,113260033605770),(79,16443531378),(82,16980123837),(83,12953559213),(84,12013690994),(88,12684992669),(89,12987642858157554466848),(90,35738154893360),(92,12684976283),(98,1269894),(99,8486430109447540310063),(100,1058470721700380850),(101,432),(102,1058459172465672307),(105,16174817453),(110,123155772473377),(111,129205569691802),(114,1286286),(115,14698070158),(116,93468824330354),(117,8633769861112296005679),(120,93700237531266764281077782),(122,1540250),(123,12147990675),(124,10335953031),(125,96723363809133160428855328),(127,1761427),(128,16106659872),(130,1099007516392710258),(133,16980517037),(134,12953428113),(136,123158188490785),(137,8633769863861075230767),(138,1540253),(139,8080637759273946513440),(141,1581213),(142,1053940179675463727),(143,8633769856713981050927),(149,1540351475594272855),(150,1058430584626397299),(151,1794236),(153,16980386011),(154,1053945678844493871),(155,968379483336794227),(156,1053962723153567791),(159,129202952167539),(160,1080994218401955955),(168,8633769863861679243311),(169,8634040081488857317423),(172,93468824322163),(173,16980000925),(177,14698381490),(179,15101296859),(180,4362469408),(181,8338914725095779025010),(182,106115020177522),(189,16980295873),(190,104576695600647841765367834),(193,1139543212648243414),(195,2072733),(197,14698299562),(204,1695883),(214,1053936882281431087),(232,704545),(278,11806425149670160793647),(293,747788327764030735674075988015),(294,139103322169489),(299,428),(300,76171219020333935068840108),(304,62129386946608),(308,826971452515142071626267508750),(312,170428060712982),(320,175926222905361),(323,119854485667927),(333,1139534415481421978),(335,53332488683600),(362,105563586428961),(363,14161666199),(381,1441187618913452080),(382,1441187618913452064),(383,1139543212648308851),(384,8671005666267541192911),(397,120410953375858),(399,134704470073458),(419,8670987648019868237959),(423,15235178610),(424,1135030815786868892),(466,1585320401323098144),(467,132506252402845),(476,8855301882247194730528),(480,76170591758937147069628448),(487,413),(492,116562259992721),(494,15533140358010034118678),(508,8301976199303757439023),(514,15101288605),(530,129207314800787),(532,15436898419),(556,1053936882281472047),(570,12765664863547799822362),(571,1558296054712582170),(590,1058469622188712090),(592,7084346955458032042031),(598,1139531664017473651),(613,12765628834750780792858),(614,972895731106103431),(617,3758506006),(621,420),(622,416),(632,113809789468807),(634,424),(651,1080970026058645551),(655,963883580290891823),(658,139104395993303),(660,1139540462862540915),(677,9335137998015014060238),(679,9335137998014946549874),(680,292760366608547862),(683,9298172442926432616593),(700,121510196109427),(722,563012083009585200),(734,132506252337294),(738,56628070440974),(743,16443482301),(755,292764765259038737),(757,517964540790104090),(758,35737886392352),(781,3449143),(793,3514653),(808,3547439),(814,35738154893344),(815,3547447),(822,9298086840439994327101),(825,508942495779250208),(828,3547457),(837,123709286916241),(841,3514703),(847,3514711),(849,1135030266030686301),(851,3514715),(856,3514721),(858,8855473044871289626646),(861,3383655),(883,14832836817),(905,84672194420870),(908,1080969473349263407),(963,8154433776309922652310),(971,12765845015779298992207),(1003,1058459725644046478),(1004,981870486714064929),(1006,12886179873),(1022,1204366),(1034,132506252411087),(1041,3481935),(1044,132506587996365),(1053,1135039063399211201),(1057,3481903),(1088,3416411),(1102,9298212941231439749181),(1104,1085497268004847784),(1118,1035947767102824487),(1125,131949046661206),(1141,15436791923),(1144,14362534027),(1149,114363102060679),(1161,13893189767),(1163,13892763783),(1172,1139544862318485724),(1187,3416427),(1203,113810661916807),(1211,1085497268005109960),(1214,1085491220020134100),(1227,12953551028),(1229,10335953035),(1230,1139544862318485692),(1231,15101247693),(1250,1135037413930541228),(1273,1139534415481356442),(1274,132505111371945),(1287,123158188392481),(1304,123709487816849),(1326,14429593735),(1356,139103322177681),(1364,132506252443863),(1382,13892796561),(1398,1035907082286850064),(1407,1892466),(1409,139104395993295),(1419,28724166703),(1420,13892763793),(1447,13355901074),(1451,1085481323207401670),(1457,9298194926832661831741),(1461,98416425255046),(1479,123708950847630),(1480,15101190289),(1481,131954281152569),(1482,76170628665970186084024476),(1483,9298172442926902804636),(1525,1761394),(1531,15034138713),(1539,53199082445646305766228104),(1582,5756032738067560767504),(1607,15435423783),(1647,132506252345520),(1657,132506252443793),(1676,1572921),(1682,9298239962829606625341),(1712,85771571437601),(1720,123709421125832),(1721,8855450582958313373840),(1748,85771571175457),(1751,1099002567986659442),(1752,117658080133254),(1793,138553096110173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546959 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2a6422b83dd09b5 0x48c06787990057 0xc43bb402d8002 0x232018c12d0246) (w 0x2bb413840378e32 0x251c2ea80470502 0x32c26e86790cbe 0x14c06789f31a32)) (q (w 0x4c0ac8129030a 0x3c0188009049a 0x317439740418002 0x1ddc023c5e70cba) (w 0x3c389804b9a32 0x28c439540418082 0x8c13e85e70ce6 0x402080e5074e))) (q (q (w 0x4c0944023801e 0x3c018802301b6 0x1c0a881228047 0x1e0188023001e) (w 0x8e38c81690eed 0x7c438c83f919bd 0x2b34007877702d2 0x4dc003c001000e)) (q (w 0x3e400180988063 0x9843e14041800e 0x14f4475850f0a22 0xed41db83db07f2) (w 0x259c278802911f6 0x3c0ac80410116 0xc400380050002 0x14001800f01d6)))) (q (q (q (w 0xe45c94003800e 0xa61348788800f 0x106c12b86930f42 0xedc1f4868b0076) (w 0x267c0bf805f0156 0x18456682210616 0x2f4056811b027e 0x37c07a803f028e)) (q (w 0x8409680ff0f32 0xc60008123024a 0x1f0c04681ff0e59 0x10941a88d7107b6) (w 0x25c0c280310a3e 0x3d407f80bb014a 0x184007812d0236 0x409181250042))) (q (q (w 0x3c06b80128063 0x54c0188123024a 0x494010800f0062 0x4cc01640138246) (w 0x4c00180010066 0x14ec1f4801a805b 0x122401d805f05c6 0xcc007849d080a)) (q (w 0x2dac04b804301ea 0x5405e80011336 0xc09181250042 0x23200dc02d0026) (w 0x2e5a018c7c303fa 0x337c112814701ee 0x6c3bb803107da 0x540c28043005a))))) (q (q (q (q (w 0x184019800f012e 0x84000899b16d6 0x4c0018123024a 0x3c4cd8b6b023a) (w 0x6e09181250042 0x14ec2c7402d819a 0x35c41a4835316ae 0x61401b83db102a)) (q (w 0xb40cc8b6b012e 0x1840198001001e 0xc09181250042 0x23c2016c01b0026) (w 0x48c01080910066 0xc00781250036 0x8408940038026 0xc0cc8123024a))) (q (q (w 0x314001c00f005a 0xc02d802a8027 0x49c0678a5d0f32 0xee200dc00100ee) (w 0xfb45ca402b9a4a 0x19cc015802d99e6 0x297468c801b0eee 0x16c034800f0026)) (q (w 0xbea015c0010006 0x17ac0fe8679021e 0x74400f87450196 0x34643bb87d9005a) (w 0xac01980c50036 0x1a40718001001e 0x1dda00dc00300b6 0xbfc00fc7190bda)))) (q (q (q (w 0x1a416a8001001e 0xae68c801b0006 0x346403482d5003d 0x1a416a804a803f) (w 0xc007801b0056 0x32c33c80fa8037 0x38c02d8069006a 0x1cdc24a878a8057)) (q (w 0x7443ec801908ea 0x33cc0a085288033 0x1e643d085eb0916 0x38c1268a99133e) (w 0x400d800300b6 0x35c452e80c48063 0x6401583ed06a2 0x38c01a8b170d4e))) (q (q (w 0x3c018805b00d2 0x6600d80030002 0x42c09a848b0959 0x1c7c39182a90996) (w 0x1ddc2f3865d0e52 0x346458b86a7003e 0x6c02d806d01c6 0x1a400c82d5001e)) (q (w 0x11c01a401f8006 0x16c03482d51a32 0x6c00c801f01c6 0x1cb200cc003001e) (w 0x1ef43c485ed000e 0x194458b86930e32 0x1e1e786e10196 0x29412685250a2d)))))) (q (q (q (q (q (w 0x400c800f02f6 0x7e0be87c88037 0x1d1412b87a10d4e 0x38c0098a5d0f32) (w 0xc034805b0036 0x175421483468057 0x16c28b8d730172 0x12fc21684cc8063)) (q (w 0x2aa406c85791052 0xc034805b0baa 0x115c14340358002 0x1e842f5848b09c2) (w 0xc401a80378f32 0x38c007802b0026 0x400c801b06a2 0xae001806900b6))) (q (q (w 0x16c00080e3006d 0x15439640318006 0x59412587c9092a 0xaa401f80a7028e) (w 0x18cc00585170e8a 0xd6065865104ae 0x27143c386e712ed 0x9401a80d31552)) (q (w 0x297406c85d5024e 0xd4401580c50062 0x1a4071800f0036 0xc00c800100b6) (w 0x2e3c16a80228033 0x3c58180c50116 0x64000800300d2 0x2c0c12685168037)))) (q (q (q (w 0x3c00d817b014a 0x1e82000c0190002 0x1a9c06c8799003e 0x1d140098257122e) (w 0x16c03480e30002 0x2fac000c0190006 0x17b40f9802e8007 0x660008afe8027)) (q (w 0x1cc00a8005023d 0x3c0888a0f00d2 0xc6c14d40058002 0x4ec080401b80b6) (w 0x1eda00fc7770f5a 0x1aec35883a500ca 0x122c17e86710cee 0x267449481110552))) (q (q (w 0x139c1a7809f02b6 0x1ddc000800f0a96 0x4ac1d2402397ee 0x1e643bb87ad0276) (w 0x1a7c1e786ab17ee 0x2ca012c00304ae 0x3c2015c3cf0d56 0x8c01580d10276)) (q (w 0x2fdc3cc8d190eee 0xc00c80cb0cbe 0x8e012800f003e 0x1432e82a9025d) (w 0x1ddc68c80030046 0x8bc06884d2804b 0x42c32e82a9026a 0x94015802f801e))))) (q (q (q (q (w 0x1e645fb8023000a 0x1ddc00f8d190006 0x19cc06886b4800b 0x8e07c8db0803f) (w 0x1282012c01f001d 0x42c02488a11532 0x3c2ad854f0306 0x53c5b1402b8002)) (q (w 0x197c1548271022a 0x3c06880cb0cba 0xc3cc80250056 0x143bb800115fe) (w 0x197c02840259a32 0x3c0e880d10196 0x40128aff1a32 0x540038776804b))) (q (q (w 0x9409c805b0046 0x1e0008beb001e 0xddc478804d01cd 0x27cc4be846d0622) (w 0x16c006801b093e 0x8c023400d8002 0x1c202800d17d6 0x16c09c80151a32)) (q (w 0x9400287770002 0x1e5c07a4007801e 0x36154866d113a 0x13c00dc1870fb9) (w 0xedc2d287468057 0x22740068d71021e 0xaa408a87d906a2 0x19c401981fd045a)))) (q (q (q (w 0x3c12b86a7079e 0x1ddc027802b0f86 0x34640038025000a 0xbe01787988057) (w 0x346401287770006 0x122c00640318056 0x454013804719e6 0x197433886a70552)) (q (w 0x1ddc01883cf04ae 0x3464003800f004a 0x6c006c0050056 0xcc0168da88037) (w 0x5422c80e8804f 0x1a407281150162 0xac006801b004e 0x3c0028025000e))) (q (q (w 0x1162002c7770002 0x62c0b181250386 0x7ec2a8400780b6 0x1e640688c8f0e5a) (w 0x640078beb00e2 0x3600287770002 0x34339801f1195 0x400c8d19001e)) (q (w 0x2fac017400d8eee 0x1ddc0008d19009e 0x4c3e4400d801a 0x3464000800f191e) (w 0x3600c800d0eee 0xaa408a8b911b51 0x3c3e181fd016a 0x346400680450eee))))))) (q (q (q (q (q (w 0x17140494013800a 0x337c030807f03e2 0x3c00985bd07b6 0x1400680450eee) (w 0x2a400a40058032 0x4007805b000e 0x173c0828022800f 0x59c180812f0a3e)) (q (w 0x457f800f00b6 0xf0402d8116801b 0xc0bd8bf70f5a 0x47a009c0050236) (w 0x48c09288f10042 0xa200dc001001e 0x1e840308023015a 0xedc3cc81250a3e))) (q (q (w 0x61404487b6803f 0x7c4110814702da 0x1dc093801d180e 0x408d8d73021a) (w 0xc00c800f000a 0x5b40f880c68043 0x400789970612 0x125402a4023800a)) (q (w 0x22f4576873f0f72 0xc2c13a8011029e 0xfc0a381650446 0x34c1f680230552) (w 0x1b4004800b0042 0x208c00f80e300c6 0x136c27a86310c36 0x643cc800f079e)))) (q (q (q (w 0xd4418b841b1ae2 0x267c0bd811b001a 0x1ea004c0050006 0x1841d48543030a) (w 0x380c23b400b801e 0x38c3d083b506ae 0x1ff40928127169e 0x13d444088430016)) (q (w 0x2042ab883b09ba 0x341a88d710012 0x64002817b0236 0x96418540098006) (w 0x6b40b681470446 0x3c062802101a6 0x16c1a880630032 0x408d80090036))) (q (q (w 0x2e002800302f6 0x2c006c9130189 0x6c031805b06f2 0x4c001899f0012) (w 0x2f4064816a8007 0x16c00a81230152 0xcc351805c801f 0xc7c29e8dae8023)) (q (w 0x8840a3803d02da 0x741da83d90146 0x3145a788fb00be 0x2b3416b87d700da) (w 0x440cc8b1900fe 0x5ec3d68d61021a 0xc007811b0066 0x1eb2008c001000a))))) (q (q (w 0x15c4fa83b7053e 0x408d800f0d46 0xc0198bf702f6 0x46c06e80050022) (w 0x600480050006 0x1e00080070005 0x1600180170009 0x267c0cc83790019)) (w 0x1c002800b0036 0x180330002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h60 h61 h76 h79 h80 h91 h95 h97 h111 h123 h124 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3938 u60 60) u76 76) u124 124)
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u27 := (R (R (R Z4048 u60 60) u91 91) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2546959 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1197,Z2080,(R u63 Z3266 63)⟩,⟨Z336,(R u12 Z1411 12),Z2320,Z3639⟩,⟨(R u79 Z659 79),Z1631,(R (R Z2619 u55 55) u59 59),Z3868⟩,⟨(R u82 Z1011 82),(R u34 Z1911 34),(R Z2881 u55 55),Z4108⟩⟩,⟨⟨(R u65 Z125 65),Z1225,(R u34 Z2131 34),Z3339⟩,⟨Z382,(R (R Z1495 u95 95) u125 125),Z2359,Z3724⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1765,(R (R Z2695 u114 114) u124 124),Z3907⟩,⟨Z1063,(R Z1982 u55 55),(R (R Z2933 u59 59) u61 61),(R (R Z4131 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z212 1),Z1268,(R Z2191 u59 59),Z3521⟩,⟨(R u65 Z450 65),Z1528,Z2381,Z3789⟩,⟨(R u82 Z906 82),(R u34 Z1810 34),(R (R Z2748 u119 119) u125 125),Z3956⟩,⟨(R u82 Z1103 82),Z2017,Z2997,Z4162⟩⟩,⟨⟨Z300,(R u82 Z1329 82),(R u12 Z2232 12),Z3589⟩,⟨(R u12 Z585 12),Z1551,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3826⟩,⟨(R Z966 u81 81),(R Z1874 u33 33),Z2787,Z4061⟩,⟨Z1158,Z2051,(R Z3198 u61 61),Z1158⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1210,Z2094,(R u63 Z3273 63)⟩,⟨(R u79 Z343 79),Z1447,(R (R Z2328 u111 111) u125 125),Z3670⟩,⟨Z669,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u123 Z2634 123),Z3880⟩,⟨Z1027,(R u34 Z1922 34),Z2898,(R (R Z4112 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z129 65),Z1229,(R u98 Z2148 98),Z3384⟩,⟨(R Z404 u80 80),Z1500,Z2364,Z3756⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1778,Z2706,Z3913⟩,⟨(R Z1070 u81 81),Z1988,(R u123 Z2940 123),Z4137⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1285 u81 81) u91 91),(R u123 Z2199 123),Z3538⟩,⟨Z491,Z1533,(R u63 Z2394 63),Z3800⟩,⟨Z917,(R u98 Z1827 98),Z2753,Z4019⟩,⟨(R u82 Z1114 82),Z2025,(R (R Z3012 u114 114) u124 124),(R (R Z4167 u60 60) u124 124)⟩⟩,⟨⟨Z307,(R u27 Z1349 27),Z2254,Z3595⟩,⟨Z637,(R u63 Z1562 63),Z2499,Z3831⟩,⟨(R u18 Z972 18),Z1881,Z2799,Z4068⟩,⟨(R (R Z1177 u95 95) u119 119),Z2055,Z3220,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1214,Z2103,Z3319⟩,⟨Z349,(R Z1469 u61 61),Z2332,Z3684⟩,⟨Z694,(R u98 Z1735 98),Z2647,Z3884⟩,⟨Z1039,(R u98 Z1942 98),(R (R Z2907 u119 119) u128 128),Z4118⟩⟩,⟨⟨Z186,(R u27 Z1236 27),(R u98 Z2158 98),Z3451⟩,⟨(R u1 Z421 1),Z1504,Z2369,Z3762⟩,⟨Z791,Z1790,(R (R Z2722 u55 55) u61 61),Z3943⟩,⟨Z1076,(R (R Z2008 u111 111) u119 119),Z2947,Z4153⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1302 18),(R u123 Z2212 123),Z3543⟩,⟨(R u27 (R u12 Z522 12) 27),Z1538,Z2446,Z3806⟩,⟨(R u27 Z937 27),(R u98 Z1838 98),Z2767,(R (R Z4032 u60 60) u124 124)⟩,⟨Z1129,Z2040,(R u127 (R u123 Z3055 123) 127),Z1129⟩⟩,⟨⟨(R Z322 u15 15),(R (R u27 Z1366 27) u59 59),Z2281,Z3614⟩,⟨(R u79 Z646 79),Z1606,Z2525,Z3840⟩,⟨(R u18 Z985 18),Z1894,(R Z2805 u114 114),Z4074⟩,⟨Z1182,Z2060,(R (R Z3225 u125 125) u128 128),Z1182⟩⟩⟩,⟨⟨⟨Z113,Z1218,(R Z2115 u97 97),Z3328⟩,⟨Z372,Z1478,Z2349,Z3718⟩,⟨(R Z719 u80 80),Z1746,(R (R Z2673 u50 50) u60 60),Z3900⟩,⟨Z1051,(R u98 Z1949 98),Z2912,(R (R Z4122 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z205 1),(R u27 Z1248 27),Z2172,Z3493⟩,⟨(R u65 Z443 65),Z1513,Z2375,Z3774⟩,⟨(R u12 Z795 12),(R Z1796 u97 97),Z2733,Z3950⟩,⟨(R u18 Z1088 18),Z2013,Z2971,Z4157⟩⟩,⟨⟨Z262,(R u82 Z1319 82),Z2224,Z3575⟩,⟨(R u79 Z556 79),Z1542,Z2460,Z3813⟩,⟨Z953,Z1854,(R Z2779 u50 50),Z4055⟩,⟨(R Z1153 u55 55),Z2044,Z3177,(R Z1153 u55 55)⟩⟩,⟨⟨Z332,(R u27 (R u12 Z1397 12) 27),(R Z2302 u61 61),Z3619⟩,⟨Z652,Z1623,Z2594,Z3849⟩,⟨(R u82 Z1007 82),(R Z1903 u97 97),Z2876,Z4078⟩,⟨Z1188,Z2070,(R u63 Z3235 63),Z1188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1199,Z2083,(R u63 Z3267 63)⟩,⟨(R u79 Z340 79),(R (R (R Z1443 u76 76) u91 91) u124 124),(R (R Z2323 u111 111) u125 125),Z3641⟩,⟨(R u79 Z660 79),(R (R Z1653 u80 80) u95 95),(R (R Z2620 u55 55) u59 59),Z3873⟩,⟨Z1021,(R u34 Z1916 34),(R Z2883 u55 55),Z4109⟩⟩,⟨⟨(R u65 Z126 65),Z1226,(R u34 Z2132 34),Z3341⟩,⟨(R Z400 u80 80),(R (R Z1496 u95 95) u125 125),Z2361,Z3733⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1766,(R (R Z2697 u114 114) u124 124),Z3908⟩,⟨Z1064,(R Z1983 u55 55),(R (R Z2934 u59 59) u61 61),Z4132⟩⟩,⟨⟨(R u1 Z213 1),Z1280,(R Z2193 u59 59),Z3524⟩,⟨(R u65 Z452 65),Z1529,(R u63 Z2385 63),Z3791⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),(R (R Z2750 u119 119) u125 125),Z3957⟩,⟨(R u82 Z1107 82),Z2019,Z2998,(R (R Z4163 u60 60) u124 124)⟩⟩,⟨⟨Z303,(R u82 Z1331 82),(R u12 Z2236 12),Z3591⟩,⟨Z618,Z1552,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3827⟩,⟨(R (R Z967 u81 81) u91 91),(R Z1875 u33 33),Z2788,(R (R Z4063 u60 60) u124 124)⟩,⟨Z1161,Z2052,(R Z3199 u61 61),Z1161⟩⟩⟩,⟨⟨⟨Z88,Z1211,Z2096,(R u63 Z3274 63)⟩,⟨(R u79 Z344 79),Z1452,Z2329,Z3680⟩,⟨Z671,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u123 Z2635 123),Z3881⟩,⟨Z1032,(R u98 Z1932 98),Z2901,Z4113⟩⟩,⟨⟨(R u65 Z130 65),Z1230,(R u98 Z2151 98),Z3397⟩,⟨(R Z405 u80 80),Z1501,Z2365,Z3758⟩,⟨(R u12 Z788 12),Z1779,Z2710,Z3914⟩,⟨(R Z1071 u81 81),Z1997,(R u123 Z2941 123),Z4138⟩⟩,⟨⟨(R u65 Z232 65),Z1288,Z2200,Z3539⟩,⟨Z492,Z1534,(R u63 Z2396 63),Z3801⟩,⟨(R u27 Z922 27),(R u98 Z1828 98),Z2755,Z4022⟩,⟨(R u82 Z1115 82),Z2026,(R (R Z3013 u114 114) u124 124),(R u82 Z1115 82)⟩⟩,⟨⟨Z310,(R u27 Z1355 27),(R Z2271 u76 76),Z3596⟩,⟨Z638,(R u63 (R u27 Z1566 27) 63),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3835⟩,⟨(R u18 Z974 18),Z1886,(R Z2800 u114 114),Z4069⟩,⟨(R (R Z1179 u95 95) u119 119),Z2056,Z3222,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1215,Z2109,Z3324⟩,⟨Z353,(R Z1470 u61 61),Z2333,Z3686⟩,⟨Z695,(R u98 Z1736 98),Z2653,Z3885⟩,⟨Z1043,(R u98 Z1943 98),(R (R Z2909 u119 119) u128 128),Z4119⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u27 Z1239 27),(R u98 Z2160 98),Z3456⟩,⟨(R u1 Z424 1),Z1507,Z2370,Z3763⟩,⟨Z792,Z1791,(R (R Z2724 u55 55) u61 61),Z3945⟩,⟨(R u18 Z1077 18),(R (R Z2009 u111 111) u119 119),(R u123 Z2953 123),Z4154⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1303 18),(R u123 Z2216 123),Z3559⟩,⟨(R u27 Z528 27),Z1539,Z2456,Z3808⟩,⟨(R Z940 u17 17),(R u98 Z1839 98),Z2768,Z4050⟩,⟨Z1130,Z2041,(R u127 (R u123 Z3056 123) 127),Z1130⟩⟩,⟨⟨(R u79 Z328 79),(R (R u27 Z1367 27) u59 59),(R Z2297 u61 61),Z3615⟩,⟨(R u79 Z647 79),Z1617,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3841⟩,⟨(R u82 Z997 82),Z1898,Z2859,Z4075⟩,⟨Z1184,Z2063,(R (R Z3226 u125 125) u128 128),Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1222,Z2117,Z3333⟩,⟨Z373,Z1479,Z2356,Z3719⟩,⟨(R Z720 u80 80),Z1751,Z2679,Z3902⟩,⟨Z1052,Z1958,Z2920,Z4124⟩⟩,⟨⟨(R u1 Z206 1),(R u27 Z1251 27),Z2174,Z3495⟩,⟨(R u65 Z446 65),Z1516,Z2376,Z3784⟩,⟨(R u12 Z796 12),Z1799,Z2736,Z3951⟩,⟨(R u18 Z1089 18),Z2014,Z2972,Z4158⟩⟩,⟨⟨Z277,(R u82 Z1323 82),(R u12 Z2227 12),Z3577⟩,⟨(R (R Z562 u76 76) u91 91),Z1545,Z2461,Z3816⟩,⟨Z962,Z1866,Z2781,Z4056⟩,⟨(R Z1154 u55 55),Z2045,Z3190,(R Z1154 u55 55)⟩⟩,⟨⟨Z333,(R u27 Z1399 27),Z2307,Z3620⟩,⟨(R u79 Z656 79),Z1628,Z2604,Z3854⟩,⟨(R u82 Z1008 82),Z1905,Z2877,Z4103⟩,⟨Z1190,Z2074,(R u63 Z3236 63),Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1200,(R Z2086 u33 33),(R u63 Z3268 63)⟩,⟨(R u79 Z341 79),(R (R (R Z1444 u76 76) u91 91) u124 124),(R (R Z2325 u111 111) u125 125),Z3642⟩,⟨Z663,(R (R Z1654 u95 95) u128 128),(R u123 Z2622 123),Z3874⟩,⟨Z1023,(R u34 Z1917 34),(R Z2884 u55 55),Z4110⟩⟩,⟨⟨(R u65 Z127 65),Z1227,(R u34 Z2134 34),Z3349⟩,⟨(R Z401 u80 80),(R (R Z1497 u95 95) u125 125),Z2362,Z3735⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R Z1769 u33 33),(R (R Z2699 u114 114) u124 124),Z3909⟩,⟨Z1065,(R Z1984 u55 55),(R (R Z2935 u59 59) u61 61),Z4135⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1282 u81 81) u91 91),(R Z2195 u59 59),Z3531⟩,⟨(R u12 Z460 12),Z1530,(R u63 Z2388 63),Z3792⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),(R Z2751 u125 125),(R (R Z3959 u60 60) u124 124)⟩,⟨(R u82 Z1109 82),Z2020,Z3001,Z4164⟩⟩,⟨⟨Z304,(R u82 Z1332 82),(R u12 Z2241 12),Z3593⟩,⟨Z624,(R u63 Z1557 63),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3829⟩,⟨Z970,(R Z1877 u33 33),Z2793,Z4064⟩,⟨Z1167,Z2053,(R Z3200 u61 61),Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1212,Z2097,Z3317⟩,⟨Z345,Z1455,Z2330,Z3682⟩,⟨Z675,(R u34 Z1719 34),(R u123 Z2640 123),Z3882⟩,⟨Z1037,(R u98 Z1936 98),Z2904,Z4114⟩⟩,⟨⟨Z139,Z1231,(R u98 Z2154 98),Z3399⟩,⟨Z406,Z1502,Z2367,Z3759⟩,⟨(R u12 Z789 12),Z1782,Z2719,(R (R Z3916 u60 60) u124 124)⟩,⟨(R Z1072 u81 81),(R (R Z2005 u111 111) u119 119),(R u123 Z2942 123),(R (R Z4139 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1293 18),(R u123 Z2204 123),Z3540⟩,⟨(R (R Z509 u66 66) u76 76),Z1535,(R u63 Z2399 63),Z3803⟩,⟨(R u27 Z934 27),(R u98 Z1836 98),Z2756,Z4025⟩,⟨(R u82 Z1119 82),Z2031,(R (R Z3015 u114 114) u124 124),(R u82 Z1119 82)⟩⟩,⟨⟨Z316,(R (R u27 Z1363 27) u59 59),(R (R Z2273 u76 76) u124 124),Z3602⟩,⟨(R Z640 u15 15),(R u63 Z1568 63),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3837⟩,⟨(R u18 Z981 18),Z1892,(R Z2802 u114 114),Z4070⟩,⟨(R (R Z1180 u95 95) u119 119),Z2057,Z3223,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1216,(R Z2112 u97 97),Z3325⟩,⟨Z361,(R Z1471 u61 61),Z2339,Z3688⟩,⟨Z705,(R u98 Z1739 98),Z2654,Z3886⟩,⟨(R Z1046 u17 17),(R u98 Z1944 98),(R (R Z2910 u119 119) u128 128),Z4120⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),Z1245,(R u98 Z2161 98),Z3488⟩,⟨(R u65 Z434 65),Z1510,Z2371,Z3765⟩,⟨Z793,(R Z1794 u97 97),(R (R Z2726 u55 55) u61 61),Z3946⟩,⟨(R u18 Z1081 18),(R (R Z2010 u111 111) u119 119),(R Z2963 u125 125),Z4155⟩⟩,⟨⟨Z249,(R u18 Z1306 18),(R Z2218 u111 111),Z3572⟩,⟨(R u27 Z532 27),Z1540,Z2458,Z3809⟩,⟨Z949,(R u98 Z1840 98),(R Z2776 u50 50),Z4053⟩,⟨Z1141,Z2042,(R u127 (R u123 Z3061 123) 127),Z1141⟩⟩,⟨⟨Z330,Z1394,(R Z2299 u61 61),Z3617⟩,⟨(R u79 Z648 79),Z1618,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3847⟩,⟨(R u82 Z998 82),(R Z1900 u97 97),Z2872,Z4076⟩,⟨Z1185,Z2064,(R (R Z3227 u125 125) u128 128),Z1185⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1223,(R u34 Z2125 34),Z3335⟩,⟨Z375,Z1481,Z2357,Z3721⟩,⟨(R Z721 u80 80),Z1763,Z2680,Z3903⟩,⟨Z1053,Z1971,Z2921,Z4127⟩⟩,⟨⟨(R u1 Z207 1),(R Z1260 u17 17),Z2179,Z3496⟩,⟨(R u65 Z447 65),Z1525,Z2377,Z3786⟩,⟨(R u18 Z894 18),(R u34 Z1800 34),Z2745,Z3952⟩,⟨(R u18 Z1094 18),Z2015,(R (R Z2989 u50 50) u60 60),(R (R Z4160 u60 60) u124 124)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1325 82),Z2228,Z3578⟩,⟨(R u12 Z572 12),Z1546,Z2472,Z3817⟩,⟨(R (R Z964 u81 81) u91 91),Z1867,Z2782,Z4059⟩,⟨(R Z1155 u55 55),Z2046,Z3194,(R Z1155 u55 55)⟩⟩,⟨⟨(R u79 Z334 79),(R u27 (R u12 Z1400 12) 27),Z2309,Z3632⟩,⟨(R u79 Z657 79),Z1629,(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨(R u82 Z1009 82),(R u34 Z1906 34),Z2878,Z4104⟩,⟨Z1191,Z2076,(R u63 Z3246 63),Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1202,Z2091,(R u63 Z3272 63)⟩,⟨Z342,(R (R (R Z1445 u76 76) u91 91) u124 124),(R (R Z2326 u111 111) u125 125),Z3661⟩,⟨Z664,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u123 Z2629 123),Z3875⟩,⟨Z1025,(R u34 Z1918 34),Z2897,Z4111⟩⟩,⟨⟨(R u65 Z128 65),Z1228,(R u98 Z2145 98),Z3382⟩,⟨(R Z403 u80 80),(R (R Z1499 u95 95) u125 125),Z2363,Z3739⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1777,Z2700,Z3912⟩,⟨Z1069,Z1985,(R (R Z2938 u59 59) u61 61),Z4136⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1283 u81 81) u91 91),(R Z2196 u59 59),Z3536⟩,⟨(R u12 Z471 12),Z1532,(R u63 Z2390 63),Z3799⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1826 98),(R (R Z2752 u119 119) u125 125),Z3960⟩,⟨(R u82 Z1113 82),Z2021,Z3010,(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨Z306,(R u27 Z1343 27),Z2250,Z3594⟩,⟨Z628,(R u63 (R u27 Z1560 27) 63),Z2488,Z3830⟩,⟨(R u18 Z971 18),Z1880,Z2794,Z4067⟩,⟨(R Z1176 u95 95),Z2054,(R Z3201 u61 61),(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1213,Z2102,Z3318⟩,⟨(R u79 Z346 79),Z1464,Z2331,Z3683⟩,⟨Z687,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2643 u119 119),Z3883⟩,⟨Z1038,(R u98 Z1937 98),(R (R Z2906 u119 119) u128 128),Z4115⟩⟩,⟨⟨(R u12 Z146 12),Z1235,(R u98 Z2157 98),Z3441⟩,⟨(R u1 Z420 1),Z1503,Z2368,Z3760⟩,⟨(R u12 Z790 12),Z1789,(R (R Z2721 u55 55) u61 61),Z3917⟩,⟨(R Z1074 u81 81),(R Z2006 u111 111),Z2946,Z4140⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1297 18),(R u123 Z2210 123),Z3542⟩,⟨Z512,Z1536,Z2435,Z3805⟩,⟨(R u27 Z935 27),(R u98 Z1837 98),Z2762,Z4030⟩,⟨(R u82 Z1120 82),Z2039,(R (R Z3017 u114 114) u124 124),(R u82 Z1120 82)⟩⟩,⟨⟨Z319,(R (R u27 Z1364 27) u59 59),Z2276,Z3613⟩,⟨(R u79 Z645 79),(R u63 (R u27 Z1571 27) 63),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3839⟩,⟨(R u18 Z983 18),Z1893,(R Z2804 u114 114),Z4073⟩,⟨(R (R Z1181 u95 95) u119 119),Z2059,(R (R Z3224 u125 125) u128 128),(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1217,(R Z2114 u97 97),Z3327⟩,⟨Z362,(R Z1473 u61 61),Z2345,Z3706⟩,⟨(R Z718 u80 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2671 u50 50) u60 60),Z3896⟩,⟨(R Z1048 u17 17),(R u98 Z1948 98),(R Z2911 u128 128),Z4121⟩⟩,⟨⟨Z194,(R u27 Z1247 27),Z2170,Z3491⟩,⟨(R u65 Z440 65),Z1512,Z2374,Z3773⟩,⟨(R u12 Z794 12),(R Z1795 u97 97),Z2732,Z3949⟩,⟨(R u18 Z1083 18),Z2011,Z2965,(R (R Z4156 u60 60) u124 124)⟩⟩,⟨⟨Z261,(R u82 Z1316 82),Z2223,Z3574⟩,⟨(R u79 Z551 79),Z1541,Z2459,Z3810⟩,⟨Z950,Z1852,(R Z2778 u50 50),Z4054⟩,⟨(R Z1151 u55 55),Z2043,(R (R u123 (R Z3068 u91 91) 123) u124 124),(R Z1151 u55 55)⟩⟩,⟨⟨(R u79 Z331 79),(R u27 Z1395 27),(R Z2300 u61 61),Z3618⟩,⟨Z650,Z1620,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3848⟩,⟨(R u82 Z1000 82),(R Z1901 u97 97),Z2875,(R (R Z4077 u60 60) u124 124)⟩,⟨Z1187,Z2065,(R Z3228 u125 125),Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1224,(R u34 Z2128 34),Z3337⟩,⟨Z378,(R Z1494 u95 95),Z2358,Z3722⟩,⟨(R Z723 u80 80),Z1764,Z2692,Z3906⟩,⟨Z1058,(R Z1979 u55 55),Z2922,Z4129⟩⟩,⟨⟨(R u1 Z211 1),Z1267,Z2185,Z3498⟩,⟨(R u65 Z449 65),Z1527,Z2380,Z3787⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1802 34),(R (R Z2747 u119 119) u125 125),Z3955⟩,⟨Z1100,Z2016,(R (R Z2991 u50 50) u60 60),Z4161⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1328 82),(R u12 Z2230 12),Z3579⟩,⟨(R u12 Z584 12),Z1547,(R (R Z2482 u111 111) u128 128),Z3823⟩,⟨(R (R Z965 u81 81) u91 91),Z1868,Z2783,Z4060⟩,⟨Z1156,Z2047,Z3196,Z1156⟩⟩,⟨⟨(R u79 Z335 79),(R u27 (R u12 Z1402 12) 27),Z2311,Z3635⟩,⟨(R u79 Z658 79),Z1630,(R (R Z2616 u55 55) u59 59),Z3866⟩,⟨(R u82 Z1010 82),(R u34 Z1910 34),(R Z2880 u55 55),Z4105⟩,⟨Z1192,Z2077,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z1192⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
