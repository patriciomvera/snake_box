import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2526951 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 128652524994576) (lf 90119) (lf 90119)) (lf 129205167055019) (lf 58829979607051) (lf 132507057856689)) (node (node (lf 25839664226311) (lf 933923) (lf 25839664226311) (lf 25839664226311)) (lf 106114751783057) (lf 132505178546321) (lf 8657838145)) (node (node (lf 10256777027746147745798) (lf 16912449603) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 35737953443865) (lf 51133398278171) (lf 3506491)) (node (lf 1400995) (lf 11806208975238779568176) (lf 2007269) (lf 3260777))) (node (node (node (lf 2617368583) (lf 827416) (lf 2617368583) (lf 2617368583)) (lf 11879686315) (lf 6241755211) (lf 2007157)) (node (node (lf 113811198697611) (lf 131953073193006) (lf 113811198697611) (lf 113811198697611)) (lf 63225878454323) (lf 120410819158163) (lf 3383707)) (node (node (lf 50029725442059) (lf 15704342614) (lf 50029725442059) (lf 50029725442059)) (lf 846779546229620890) (lf 1810525) (lf 3342661)) (node (lf 1368103) (lf 696393) (lf 15638012073) (lf 3457393))) (node (node (node (lf 13745036271623) (lf 119857237147676) (lf 13745036271623) (lf 13745036271623)) (lf 11142112669538808283150) (lf 1695823) (lf 16443580633)) (node (node (lf 11879456911) (lf 16912449590) (lf 11879456911) (lf 11879456911)) (lf 4094107701) (lf 16443416787) (lf 3522845)) (node (node (lf 14698373275) (lf 16107044960) (lf 14698373275) (lf 14698373275)) (lf 35738221912093) (lf 139103053766813) (lf 3359063)) (node (lf 3825541159) (lf 56630151012359) (lf 68727060930667) (lf 3187075))) (node (node (node (lf 11476787339) (lf 13825064995) (lf 11476787339) (lf 11476787339)) (lf 62126769446959) (lf 1712209) (lf 139104664395965)) (node (node (lf 12013756563) (lf 12885606464) (lf 12013756563) (lf 12013756563)) (lf 31339772796967) (lf 12617996333166656897046) (lf 3506479)) (node (node (lf 14832607389) (lf 16912449638) (lf 14832607389) (lf 14832607389)) (lf 139101174472877) (lf 12987084341976450695248) (lf 3375457)) (node (lf 32438747504683) (lf 14027399367) (lf 132507057627309) (lf 9663873040)))) (node (node (node (node (lf 9518817198302440800262) (lf 10469212184) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8633913991695816810658) (lf 120410416455883) (lf 132506990739632)) (node (node (lf 43433863536647) (lf 11677384750) (lf 43433863536647) (lf 43433863536647)) (lf 132504104607917) (lf 50033618231379) (lf 3219847)) (node (node (lf 48932092846103) (lf 13825253454) (lf 48932092846103) (lf 48932092846103)) (lf 1531963) (lf 12765570287955625000986) (lf 3277119)) (node (lf 368681) (lf 11806492703664705568816) (lf 1612345848116297766) (lf 3391851))) (node (node (node (lf 4765048839) (lf 16107044888) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 7315529805) (lf 13724904574675183108148)) (node (node (lf 13892968591) (lf 12885426230) (lf 13892968591) (lf 13892968591)) (lf 63225610002451) (lf 119860996235410) (lf 3375377)) (node (node (lf 10404224881745549475850) (lf 14630518874) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 846779546229620890) (lf 53332555816989) (lf 3424585)) (node (lf 56628540153895) (lf 1745097) (lf 58830516477995) (lf 3359091))) (node (node (node (lf 92368641532038) (lf 128653330300956) (lf 92368641532038) (lf 92368641532038)) (lf 792729753094504590) (lf 12322848423588720623686) (lf 70926889558077)) (node (node (lf 1204243) (lf 12482953274) (lf 1204243) (lf 1204243)) (lf 7852236853) (lf 14564368533) (lf 3260709)) (node (node (lf 1286173) (lf 1876070) (lf 1286173) (lf 1286173)) (lf 68723570745373) (lf 1135028616360984732) (lf 3490135)) (node (lf 7046897705) (lf 113812943986823) (lf 68727060930605) (lf 3416479))) (node (node (node (lf 13624500363) (lf 14630469667) (lf 13624500363) (lf 13624500363)) (lf 62125695672337) (lf 53331750412305) (lf 139104597278908)) (node (node (lf 15944596496403) (lf 15369502784) (lf 15944596496403) (lf 15944596496403)) (lf 11437260579666835947558) (lf 53332287348821) (lf 3359031)) (node (node (lf 1237135) (lf 16107061360) (lf 1237135) (lf 1237135)) (lf 7084401006900703232156) (lf 63229100089443) (lf 3490145)) (node (lf 58827831894059) (lf 14564335817) (lf 9298240007367613317292) (lf 95667175669776)))) (node (node (node (node (lf 1204363) (lf 442392) (lf 1204363) (lf 1204363)) (lf 1417261) (lf 120410416439435) (lf 64329148555347)) (node (node (lf 113809185431691) (lf 113261375242286) (lf 113809185431691) (lf 113809185431691)) (lf 132503030800529) (lf 63227623530515) (lf 3293443)) (node (node (lf 10330573011789929414664) (lf 131955220676686) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 11584834534455804051498) (lf 121510733439131) (lf 3473729)) (node (lf 1482915) (lf 12953559217) (lf 62129454243913) (lf 3539307))) (node (node (node (lf 13355786375) (lf 10940022812) (lf 13355786375) (lf 13355786375)) (lf 8707709976289488486540) (lf 14027432139) (lf 16443416757)) (node (node (lf 26939175854089) (lf 14630469686) (lf 26939175854089) (lf 26939175854089)) (lf 837768498751226002) (lf 7852433491) (lf 3277079)) (node (node (lf 12550643867) (lf 128657491050586) (lf 12550643867) (lf 12550643867)) (lf 35738222026797) (lf 68725987057741) (lf 3457357)) (node (lf 56628540137479) (lf 1876181) (lf 1630361895557480490) (lf 3506547))) (node (node (node (lf 1812062219) (lf 11677319203) (lf 1812062219) (lf 1812062219)) (lf 96768768655502) (lf 114912858300559) (lf 68726792364093)) (node (node (lf 5570256915) (lf 15369453626) (lf 5570256915) (lf 5570256915)) (lf 12148170901) (lf 48934106587207) (lf 3211559)) (node (node (lf 10478164980977407000588) (lf 16108003440) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 106115557187741) (lf 6376087639) (lf 3359067)) (node (lf 11342766217) (lf 5973286983) (lf 110016824881924623227781164) (lf 3539325))) (node (node (node (lf 42333143965709) (lf 1876003) (lf 42333143965709) (lf 42333143965709)) (lf 62126769446929) (lf 62128917192777) (lf 1056831)) (node (node (lf 116558702747794) (lf 12885835840) (lf 116558702747794) (lf 116558702747794)) (lf 11437260579116744491030) (lf 48934106505241) (lf 3506487)) (node (lf 1581201) (lf 4362592311) (lf 1876069) (lf 3359079)) (node (lf 90068884478223274941366282) (lf 8560262142083443769480) (lf 62129722499121) (lf 9664225296)))) (node (node (node (node (lf 1105927) (lf 13825064984) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 1053955576194228362) (lf 1666395641519816786)) (node (node (lf 13892722831) (lf 11677769774) (lf 13892722831) (lf 13892722831)) (lf 8855301943827363070096) (lf 63228026183699) (lf 3449251)) (node (node (lf 1269787) (lf 786518) (lf 1269787) (lf 1269787)) (lf 103916399648939) (lf 120960977617050) (lf 3178821)) (node (lf 1482925) (lf 614467) (lf 13282128667113555558440) (lf 3342701))) (node (node (node (lf 11208417415) (lf 105563585773596) (lf 11208417415) (lf 11208417415)) (lf 26941189316623) (lf 14832771277) (lf 2007225)) (node (node (lf 10035389090457605750792) (lf 835638) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1482805) (lf 5973385237) (lf 3522841)) (node (node (lf 12550627475) (lf 827488) (lf 12550627475) (lf 12550627475)) (lf 33539064438813) (lf 139103053766869) (lf 3457359)) (node (lf 92370185240710) (lf 56630151028807) (lf 1062978719843958954) (lf 3309941))) (node (node (node (lf 5033385995) (lf 12482723875) (lf 5033385995) (lf 5033385995)) (lf 26941189365777) (lf 936862535504150670) (lf 14020102025498287898684)) (node (node (lf 14161191059) (lf 12483182650) (lf 14161191059) (lf 14161191059)) (lf 12685058197) (lf 52232641470487) (lf 3359023)) (node (node (lf 12684861595) (lf 16913309820) (lf 12684861595) (lf 12684861595)) (lf 139100906021037) (lf 70925010280529) (lf 3490139)) (node (lf 15637815465) (lf 7047159881) (lf 139104127639757) (lf 3441023))) (node (node (node (lf 918828892453732493) (lf 15704342563) (lf 918828892453732493) (lf 918828892453732493)) (lf 132503030849709) (lf 132505178595529) (lf 8658067553)) (node (node (lf 30238247673863) (lf 1876035) (lf 30238247673863) (lf 30238247673863)) (lf 35737953558569) (lf 12691792317210304249880) (lf 3359035)) (node (lf 352291) (lf 4228309039) (lf 958565) (lf 3506535)) (node (lf 129204361732267) (lf 58829040082955) (lf 13577312604388730732592) (lf 9664462864))))) (node (node (node (node (node (lf 286727) (lf 131951059927056) (lf 286727) (lf 286727)) (lf 129204361715851) (lf 99739700883462732043010058) (lf 132507057660081)) (node (node (lf 43431850270727) (lf 1335410) (lf 43431850270727) (lf 43431850270727)) (lf 132504104607919) (lf 941365585509941392) (lf 3162371)) (node (node (lf 10134634630) (lf 13825130574) (lf 10134634630) (lf 10134634630)) (lf 11511056563710483300376) (lf 51133398212635) (lf 3522875)) (node (lf 1466531) (lf 96718788228421268288241712) (lf 57731273482279) (lf 3309929))) (node (node (node (lf 4764852231) (lf 1875992) (lf 4764852231) (lf 4764852231)) (lf 12684992683) (lf 7315497035) (lf 68727329415253)) (node (node (lf 11745222791) (lf 11677876270) (lf 11745222791) (lf 11745222791)) (lf 63225475784723) (lf 14631469267) (lf 3326217)) (node (node (lf 50031738724379) (lf 16107044950) (lf 50031738724379) (lf 50031738724379)) (lf 103366643826858) (lf 53332555817045) (lf 3162439)) (node (lf 30239724216359) (lf 827469) (lf 1080992018976014504) (lf 3482023))) (node (node (node (lf 22541666230281) (lf 10469769244) (lf 22541666230281) (lf 22541666230281)) (lf 97318524510375) (lf 44535523139655) (lf 16443580601)) (node (node (lf 14026940559) (lf 105565599039546) (lf 14026940559) (lf 14026940559)) (lf 3825639445) (lf 14295916693) (lf 3178789)) (node (node (lf 120409073868947) (lf 933984) (lf 120409073868947) (lf 120409073868947)) (lf 68723839311917) (lf 139103053717661) (lf 3408215)) (node (lf 7046766631) (lf 56630687883271) (lf 62129722712109) (lf 3219847))) (node (node (node (lf 13624270987) (lf 13825761358) (lf 13624270987) (lf 13624270987)) (lf 62125695688721) (lf 53331750412365) (lf 139104127525053)) (node (node (lf 14161240211) (lf 119859653066816) (lf 14161240211) (lf 14161240211)) (lf 34638441930791) (lf 12617996333166656798742) (lf 3522863)) (node (node (lf 8117414155484147122316) (lf 131957099724906) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139101174472861) (lf 12987084341976450662480) (lf 3408225)) (node (lf 58827026571307) (lf 14564270279) (lf 9298240007368016167116) (lf 85771570872336)))) (node (node (node (node (lf 1138823) (lf 286744) (lf 1138823) (lf 1138823)) (lf 8633859947400709554314) (lf 129206509478091) (lf 132506990543024)) (node (node (lf 9961448974183116652550) (lf 102266258800686) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 132503030833297) (lf 63227757764691) (lf 3227907)) (node (node (lf 48932092846101) (lf 15369617486) (lf 48932092846101) (lf 48932092846101)) (lf 33539064487979) (lf 12765570287955624935450) (lf 3350935)) (node (lf 434221) (lf 11806492703664571351088) (lf 1612345848116068390) (lf 3441003))) (node (node (node (lf 9597689991) (lf 933912) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 5436448781) (lf 13724936101521842143284)) (node (node (lf 7600842263877932630150) (lf 548918) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 63225878437907) (lf 14631461010) (lf 3457297)) (node (node (lf 10404368996933625331722) (lf 14630559834) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 102816283967642) (lf 68725718605853) (lf 3457353)) (node (lf 30239724199943) (lf 1876169) (lf 1630362445917470794) (lf 3391859))) (node (node (node (lf 109960827576454) (lf 131951865233436) (lf 109960827576454) (lf 109960827576454)) (lf 96768768688294) (lf 12322848423588720623630) (lf 68727329366109)) (node (node (lf 1812127763) (lf 119859250413626) (lf 1812127763) (lf 1812127763)) (lf 7852171285) (lf 16443482325) (lf 3309861)) (node (node (lf 33537051025429) (lf 15704342629) (lf 33537051025429) (lf 33537051025429)) (lf 95509714816837451367415836) (lf 6510338139) (lf 3539287)) (node (lf 7046766601) (lf 13826064583) (lf 68726792233005) (lf 3441021))) (node (node (node (lf 7453250302387237781643) (lf 14631067738) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 35737416572945) (lf 62127843434513) (lf 139104060407996)) (node (node (lf 29139004497941) (lf 12885737536) (lf 29139004497941) (lf 29139004497941)) (lf 11437260579666835947542) (lf 48934106603545) (lf 3408183)) (node (node (lf 10335993998) (lf 138554572243056) (lf 10335993998) (lf 10335993998)) (lf 9298010295745849426076) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 58827026554891) (lf 15638077641) (lf 1974385) (lf 9664118800)))) (node (node (node (node (lf 1335435) (lf 12482723864) (lf 1335435) (lf 1335435)) (lf 3288703019) (lf 129206509461643) (lf 64329148555315)) (node (node (lf 9731956871) (lf 11677646894) (lf 9731956871) (lf 9731956871)) (lf 132504104607889) (lf 63228026216531) (lf 3326211)) (node (node (lf 10330573028832560988180) (lf 13825359950) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 11584834534455804051482) (lf 121510733373595) (lf 3506497)) (node (lf 1417385) (lf 12953526449) (lf 62129454243881) (lf 3178861))) (node (node (node (lf 10134610055) (lf 95667980976156) (lf 10134610055) (lf 10134610055)) (lf 1433647) (lf 14832738507) (lf 1135041811574325428)) (node (node (lf 26939175837705) (lf 786486) (lf 26939175837705) (lf 26939175837705)) (lf 102266662445218) (lf 5704933397) (lf 3375385)) (node (node (lf 14698127515) (lf 131956025983066) (lf 14698127515) (lf 14698127515)) (lf 35738222026781) (lf 53332555702301) (lf 3359055)) (node (lf 88858040197222780681601030) (lf 125358554317000) (lf 130307900137643) (lf 3539315))) (node (node (node (lf 2885804043) (lf 11678277678) (lf 2885804043) (lf 2885804043)) (lf 96218677297294) (lf 114912858267791) (lf 14020102025498824900700)) (node (node (lf 5570453523) (lf 12483084346) (lf 5570453523) (lf 5570453523)) (lf 16443154611) (lf 48934106587159) (lf 3162411)) (node (node (lf 10478164998020038606868) (lf 933989) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 139101174472891) (lf 6376087631) (lf 3391835)) (node (lf 15637749927) (lf 7047028807) (lf 139104396091627) (lf 3359103))) (node (node (node (lf 918820095555379338) (lf 1335397) (lf 918820095555379338) (lf 918820095555379338)) (lf 91880723694654925561987088) (lf 53331750363153) (lf 778303)) (node (node (lf 1237015) (lf 138551351017536) (lf 1237015) (lf 1237015)) (lf 1515577) (lf 53332287332377) (lf 3522871)) (node (lf 12953297041) (lf 4362592303) (lf 827491) (lf 3408231)) (node (lf 90068884532266470469812234) (lf 1663051) (lf 62129454063665) (lf 113259361976336)))) (node (node (node (node (lf 1543577607) (lf 704536) (lf 1543577607) (lf 1543577607)) (lf 3288702989) (lf 1053962173263995018) (lf 1666395641519816754)) (node (node (lf 113811198713999) (lf 15369355310) (lf 113811198713999) (lf 113811198713999)) (lf 1466419) (lf 102157552558725185994768402) (lf 3482023)) (node (node (lf 32437539397651) (lf 827478) (lf 32437539397651) (lf 32437539397651)) (lf 103916399648923) (lf 120960977551514) (lf 3195205)) (node (lf 1876141) (lf 680003) (lf 13282160193960214593576) (lf 3285391))) (node (node (node (lf 13355901063) (lf 10469531676) (lf 13355901063) (lf 13355901063)) (lf 11142112670088899674150) (lf 15906513101) (lf 1908953)) (node (node (lf 10035389090457605734408) (lf 15704342582) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3825639475) (lf 7852499029) (lf 3162395)) (node (node (lf 14698111123) (lf 1876064) (lf 14698111123) (lf 14698111123)) (lf 68723570860061) (lf 121510733455517) (lf 3490127)) (node (lf 95668720124038) (lf 56630687899719) (lf 129758144315562) (lf 3342709))) (node (node (node (lf 5033517067) (lf 12483584058) (lf 5033517067) (lf 5033517067)) (lf 35737416622121) (lf 114363102478478) (lf 14020088509751603462204)) (node (node (lf 10403111059) (lf 138550948364346) (lf 10403111059) (lf 10403111059)) (lf 16443220149) (lf 47834326425623) (lf 3408175)) (node (node (lf 14832345243) (lf 15704342630) (lf 14832345243) (lf 14832345243)) (lf 139100906021021) (lf 106390194929471084095537232) (lf 3539291)) (node (lf 15637881001) (lf 5973286921) (lf 139104127639725) (lf 3473791))) (node (node (node (lf 1171471) (lf 15704809578) (lf 1171471) (lf 1171471)) (lf 106114751783081) (lf 114912858284177) (lf 8658067521)) (node (node (lf 47832447000599) (lf 15704342595) (lf 47832447000599) (lf 47832447000599)) (lf 35737953558553) (lf 14564360392) (lf 3391803)) (node (lf 417827) (lf 11732417495893935570990) (lf 1876195) (lf 3539303)) (node (lf 102815948431499) (lf 58829979639883) (lf 13577380161132188794928) (lf 9664503824))))) (node (node (node (node (node (lf 548871) (lf 9664610320) (lf 548871) (lf 548871)) (lf 129205167022219) (lf 99740291179273090748661770) (lf 132506789224625)) (node (node (lf 43433863553039) (lf 16912449571) (lf 43433863553039) (lf 43433863553039)) (lf 132503030849681) (lf 1080978823225868432) (lf 3187075)) (node (node (lf 13745439023113) (lf 119860592590926) (lf 13745439023113) (lf 13745439023113)) (lf 12953526453) (lf 50033349713947) (lf 3277117)) (node (lf 1859747) (lf 11806492703664705601592) (lf 57731273252903) (lf 3342697))) (node (node (node (lf 2617434119) (lf 835608) (lf 2617434119) (lf 2617434119)) (lf 11611234445) (lf 5167996941) (lf 68727329415221)) (node (node (lf 13892706439) (lf 138550143057966) (lf 13892706439) (lf 13892706439)) (lf 32439284424723) (lf 119860996235410) (lf 3211535)) (node (node (lf 50031738707987) (lf 933974) (lf 50031738707987) (lf 50031738707987)) (lf 103366643826842) (lf 53332555817037) (lf 3211591)) (node (lf 56628003282983) (lf 11953940565911115726914) (lf 1925227) (lf 3506545))) (node (node (node (lf 40133852274697) (lf 10469810204) (lf 40133852274697) (lf 40133852274697)) (lf 97318524510351) (lf 44535523139599) (lf 134155989614776)) (node (node (lf 14027202705) (lf 12482797626) (lf 14027202705) (lf 14027202705)) (lf 7852204085) (lf 14832836821) (lf 3195173)) (node (node (lf 120409073868939) (lf 16912449632) (lf 120409073868939) (lf 120409073868939)) (lf 68723839311901) (lf 139103053652125) (lf 3424599)) (node (lf 3825606697) (lf 98530627489893313900199942) (lf 68726792478765) (lf 3375485))) (node (node (node (lf 11476885643) (lf 704547) (lf 11476885643) (lf 11476885643)) (lf 35737416605713) (lf 53331750412361) (lf 139104597410012)) (node (node (lf 14161436819) (lf 12885688384) (lf 14161436819) (lf 14161436819)) (lf 34638307680295) (lf 12617996332616565440534) (lf 3211569)) (node (node (lf 1269911) (lf 15704408170) (lf 1269911) (lf 1269911)) (lf 139100905971869) (lf 12987084341976316444752) (lf 3440993)) (node (lf 58827831877675) (lf 15638012103) (lf 8855504637150434525356) (lf 9663963152)))) (node (node (node (node (lf 1204359) (lf 1335320) (lf 1204359) (lf 1204359)) (lf 8633913990596238000266) (lf 129207314784459) (lf 132506722107568)) (node (node (lf 9961593089371192508422) (lf 105564793733166) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 106114751733905) (lf 63228026200147) (lf 3260675)) (node (node (lf 48932092846089) (lf 13825261646) (lf 48932092846089) (lf 48932092846089)) (lf 33539064422427) (lf 12765570287405265141786) (lf 3375425)) (node (lf 10773348927599370633250) (lf 106115557171377) (lf 1612345298024710182) (lf 3457387))) (node (node (node (lf 10134560903) (lf 16912449560) (lf 10134560903) (lf 10134560903)) (lf 15906349229) (lf 7315628109) (lf 16980549845)) (node (node (lf 1187857) (lf 13825065014) (lf 1187857) (lf 1187857)) (lf 92487031319405306755432466) (lf 1744981) (lf 3490065)) (node (node (lf 10537361555) (lf 15369715802) (lf 10537361555) (lf 10537361555)) (lf 1548349) (lf 68725987057749) (lf 3162443)) (node (lf 56628540203047) (lf 1745101) (lf 1630362445917470762) (lf 3424627))) (node (node (node (lf 109962438189190) (lf 10469916700) (lf 109962438189190) (lf 109962438189190)) (lf 792729753094504590) (lf 12322848423588720590862) (lf 68727329366077)) (node (node (lf 3422740499) (lf 12483035194) (lf 3422740499) (lf 3422740499)) (lf 12416622771) (lf 14832803989) (lf 3326245)) (node (node (lf 51131384569883) (lf 15705350250) (lf 51131384569883) (lf 51131384569883)) (lf 106115557187765) (lf 6510338135) (lf 3178841)) (node (lf 11879653543) (lf 13423403142) (lf 110016382146554406048989228) (lf 3473789))) (node (node (node (lf 15944059559947) (lf 786467) (lf 15944059559947) (lf 15944059559947)) (lf 62126769446953) (lf 62128917192781) (lf 1139544861982818492)) (node (node (lf 46731190542357) (lf 128655746220096) (lf 46731190542357) (lf 46731190542357)) (lf 11437233557518980268054) (lf 53332287348809) (lf 3424567)) (node (node (lf 1286289) (lf 16912449650) (lf 1286289) (lf 1286289)) (lf 9298023808193998979228) (lf 128658163130530) (lf 3539297)) (node (lf 58827831861259) (lf 15638143177) (lf 62129722695761) (lf 102264245534736)))) (node (node (node (node (lf 1335443) (lf 12885426200) (lf 1335443) (lf 1335443)) (lf 4094009387) (lf 129207314768011) (lf 64329148424243)) (node (node (lf 113809185431687) (lf 119858445107246) (lf 113809185431687) (lf 113809185431687)) (lf 7084346957107568115856) (lf 50033618214931) (lf 3350935)) (node (node (lf 10330573028832560988168) (lf 138552290541646) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 11584834534455803985946) (lf 120410684874907) (lf 3522881)) (node (lf 1482921) (lf 106115490054320) (lf 57731273269289) (lf 3244397))) (node (node (node (lf 11208351879) (lf 10469425180) (lf 11208351879) (lf 11208351879)) (lf 26941189349415) (lf 15906480331) (lf 2007273)) (node (node (lf 10035389073414974177288) (lf 827446) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 98968060313746) (lf 6241853525) (lf 3473689)) (node (node (lf 120407060603019) (lf 14630666330) (lf 120407060603019) (lf 120407060603019)) (lf 68723839311931) (lf 68725987057693) (lf 3408207)) (node (lf 88859811084653856798556166) (lf 1630279) (lf 129758144512202) (lf 3178869))) (node (node (node (lf 5033287691) (lf 442403) (lf 5033287691) (lf 5033287691)) (lf 1450033) (lf 113813078204559) (lf 14020102025498824900668)) (node (node (lf 10134659219) (lf 128655343566906) (lf 10134659219) (lf 10134659219)) (lf 12685090997) (lf 48934106488855) (lf 3244331)) (node (node (lf 10478164998020038606860) (lf 1876082) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 103916399665309) (lf 6376054863) (lf 3440987)) (node (lf 12416589993) (lf 5973352521) (lf 132507057873101) (lf 3383707))) (node (node (node (lf 918828891648401546) (lf 835619) (lf 918828891648401546) (lf 918828891648401546)) (lf 91882494582086001678942224) (lf 62128917192721) (lf 210015311609918)) (node (node (lf 30238247673875) (lf 704579) (lf 30238247673875) (lf 30238247673875)) (lf 35737953558581) (lf 53332287234073) (lf 3211577)) (node (lf 12886179984) (lf 4228341815) (lf 860261) (lf 3424615)) (node (lf 102816082665643) (lf 50033081294923) (lf 13577380161132188991568) (lf 9664380944)))) (node (node (node (node (lf 4764803079) (lf 14630469656) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 1679437) (lf 1666395641519685682)) (node (node (lf 11745222795) (lf 11677777966) (lf 11745222795) (lf 11745222795)) (lf 32439284441139) (lf 102158438002440724053245970) (lf 3514795)) (node (node (lf 50029725442067) (lf 1876054) (lf 50029725442067) (lf 50029725442067)) (lf 103916399583387) (lf 990912328639266970) (lf 3227973)) (node (lf 1876149) (lf 811075) (lf 16175145161) (lf 3375473))) (node (node (node (lf 13356032135) (lf 113260167282716) (lf 13356032135) (lf 13356032135)) (lf 11142112670088899674126) (lf 15906611405) (lf 1908921)) (node (node (lf 9731956877) (lf 16107044918) (lf 9731956877) (lf 9731956877)) (lf 4094074931) (lf 14564368595) (lf 3244315)) (node (node (lf 12550627467) (lf 835680) (lf 12550627467) (lf 12550627467)) (lf 35738221977629) (lf 139103053766861) (lf 3162451)) (node (lf 1384489) (lf 56630687948871) (lf 129207784521898) (lf 3252619))) (node (node (node (lf 13624254603) (lf 12885426211) (lf 13624254603) (lf 13624254603)) (lf 26941189333009) (lf 114363102445710) (lf 139104664527069)) (node (node (lf 12013723795) (lf 12885450816) (lf 12013723795) (lf 12013723795)) (lf 9002857885867424759956) (lf 52232641372183) (lf 3440943)) (node (node (lf 12684861589) (lf 16107044966) (lf 12684861589) (lf 12684861589)) (lf 106115557138589) (lf 12986944728738600517712) (lf 3244381)) (node (lf 8560118009301034123400) (lf 7047028745) (lf 139104396091597) (lf 3506559))) (node (node (node (lf 25839664226315) (lf 16107044899) (lf 25839664226315) (lf 25839664226315)) (lf 97318524493969) (lf 132505178595473) (lf 8657969249)) (node (node (lf 47832446984211) (lf 16107044931) (lf 47832446984211) (lf 47832446984211)) (lf 31339772715033) (lf 1794139) (lf 3440955)) (node (lf 811043) (lf 1581121) (lf 1908965) (lf 3178857)) (node (lf 129205167038635) (lf 50033081278475) (lf 13577380161131920359472) (lf 15369109520))))) (node (node (node (node (node (lf 155659) (lf 138548129792016) (lf 155659) (lf 155659)) (lf 6862972516324592599178) (lf 99740291233316286277107722) (lf 132506990739664)) (node (node (lf 43433863536651) (lf 16912769148) (lf 43433863536651) (lf 43433863536651)) (lf 106114751766673) (lf 1728595) (lf 3195139)) (node (node (lf 48929945346057) (lf 13825212494) (lf 48929945346057) (lf 48929945346057)) (lf 12953526441) (lf 12765570287955625001034) (lf 3162431)) (node (lf 335907) (lf 11806492703664705601584) (lf 1612345848116297798) (lf 3359083))) (node (node (node (lf 4764917767) (lf 15704342552) (lf 4764917767) (lf 4764917767)) (lf 15906218155) (lf 6241787981) (lf 68727329169461)) (node (node (lf 113811198697607) (lf 12482723894) (lf 113811198697607) (lf 113811198697607)) (lf 63225878470707) (lf 14228807826) (lf 3244303)) (node (node (lf 50031738707979) (lf 16912449622) (lf 50031738707979) (lf 50031738707979)) (lf 103366643761306) (lf 68725987057755) (lf 3260743)) (node (lf 30239321546759) (lf 1679561) (lf 59930564976683) (lf 3539313))) (node (node (node (lf 9740205152083657170950) (lf 10469818396) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 96218744414351) (lf 43435743043599) (lf 2072701)) (node (node (lf 7674638247921714299016) (lf 113262180548666) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094074901) (lf 16443449557) (lf 3227941)) (node (node (lf 8043618171440365453450) (lf 835685) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 68723570810909) (lf 995415378645057692) (lf 3473751)) (node (lf 7046832169) (lf 98531217821732469624815622) (lf 68727060930637) (lf 3391869))) (node (node (node (lf 13624369291) (lf 1335382) (lf 13624369291) (lf 13624369291)) (lf 62126769446957) (lf 62128917192783) (lf 139104597409980)) (node (node (lf 7748434236364146507923) (lf 12885729344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 30239992635415) (lf 1777753) (lf 3277107)) (node (node (lf 1269903) (lf 138554169589866) (lf 1269903) (lf 1269903)) (lf 139100905906333) (lf 1859683) (lf 3473761)) (node (lf 32438747488267) (lf 13490512009) (lf 9298226494919463764140) (lf 10939924496)))) (node (node (node (node (lf 1335431) (lf 11677319192) (lf 1335431) (lf 1335431)) (lf 8633913991695749628042) (lf 129207314800843) (lf 1085497268139327664)) (node (node (lf 9731956875) (lf 11677491246) (lf 9731956875) (lf 9731956875)) (lf 132504104607913) (lf 50033483997203) (lf 3285391)) (node (node (lf 10330428896601853558792) (lf 128656685744206) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 32439015923739) (lf 121510733439179) (lf 3408193)) (node (lf 1384611) (lf 12953559225) (lf 1908841) (lf 3506539))) (node (node (node (lf 11208302727) (lf 10469269532) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 100344827939109294114947084) (lf 16980549813)) (node (node (lf 9346855575561) (lf 704566) (lf 9346855575561) (lf 9346855575561)) (lf 102816485367955) (lf 5973385299) (lf 3522833)) (node (node (lf 10537361547) (lf 14630568026) (lf 10537361547) (lf 10537361547)) (lf 35738222026805) (lf 53332555767837) (lf 3342667)) (node (lf 56628003266567) (lf 1876173) (lf 1630362445917274154) (lf 3473779))) (node (node (node (lf 1138699) (lf 138548935098396) (lf 1138699) (lf 1138699)) (lf 96768768688270) (lf 12322848423038629232654) (lf 68727329235005)) (node (node (lf 5570224147) (lf 12483076154) (lf 5570224147) (lf 5570224147)) (lf 12685058227) (lf 9003002018649834406036) (lf 3162407)) (node (node (lf 51131384569869) (lf 16107044965) (lf 51131384569869) (lf 51131384569869)) (lf 106115557187757) (lf 6510338127) (lf 3211609)) (node (lf 12416524455) (lf 1646665) (lf 110016824868412175078228012) (lf 3506557))) (node (node (node (lf 24740957921293) (lf 1335392) (lf 24740957921293) (lf 24740957921293)) (lf 62125695639569) (lf 53331750395921) (lf 1056863)) (node (node (lf 98966516703378) (lf 131954281152576) (lf 98966516703378) (lf 98966516703378)) (lf 11437260579666835849238) (lf 53332287348761) (lf 3473719)) (node (lf 1581213) (lf 4362592315) (lf 15302680738) (lf 3162467)) (node (lf 90067113590792198824411146) (lf 14564270217) (lf 62129722695729) (lf 105562780467216)))) (node (node (node (node (lf 89070240874630) (lf 548888) (lf 89070240874630) (lf 89070240874630)) (lf 7315234859) (lf 981897982156300426) (lf 63228563054643)) (node (node (lf 11745239183) (lf 11677728814) (lf 11745239183) (lf 11745239183)) (lf 8855234388183685070992) (lf 63227757748243) (lf 3416479)) (node (node (lf 10330573028832560971784) (lf 14630469718) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 11584834533905444192282) (lf 120960977617098) (lf 3547567)) (node (lf 1876137) (lf 581699) (lf 62129453998121) (lf 3309933))) (node (node (node (lf 13355835527) (lf 102265050841116) (lf 13355835527) (lf 13355835527)) (lf 26941189349391) (lf 13758980237) (lf 2007257)) (node (node (lf 10035389090457605750796) (lf 1876022) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 102266595197074) (lf 7852466261) (lf 3490073)) (node (node (lf 120409073885339) (lf 138553095848026) (lf 120409073885339) (lf 120409073885339)) (lf 33539064504349) (lf 105181121517887267174711324) (lf 3440975)) (node (lf 96218610196615) (lf 47834058006599) (lf 129758144512170) (lf 3277173))) (node (node (node (lf 2885902347) (lf 1335350) (lf 2885902347) (lf 2885902347)) (lf 35737416622125) (lf 114363102478534) (lf 14020102025498824769596)) (node (node (lf 10403094675) (lf 131953878499386) (lf 10403094675) (lf 10403094675)) (lf 16443187381) (lf 52232641470535) (lf 3309867)) (node (node (lf 10478164998020038557708) (lf 16912449637) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 139100906021045) (lf 53332555800657) (lf 3473755)) (node (lf 11879653513) (lf 7047094345) (lf 132507057873069) (lf 3408255))) (node (node (node (lf 918828892453707914) (lf 1335398) (lf 918828892453707914) (lf 918828892453707914)) (lf 106114751783085) (lf 132505178595533) (lf 8658067569)) (node (node (lf 47830433718291) (lf 786499) (lf 47830433718291) (lf 47830433718291)) (lf 31339772813337) (lf 12691760790363645214744) (lf 3277113)) (node (lf 319523) (lf 4228341807) (lf 893029) (lf 3457383)) (node (lf 96218878664843) (lf 58829174317131) (lf 13577380161132188991536) (lf 119856431841296)))) (node (node (node (node (lf 1543626759) (lf 786456) (lf 1543626759) (lf 1543626759)) (lf 7315234829) (lf 5436448843) (lf 1666395090623021106)) (node (node (lf 13892706443) (lf 128654538260526) (lf 13892706443) (lf 13892706443)) (lf 63225610018867) (lf 102158438020455122562727954) (lf 3547567)) (node (node (lf 32437539397643) (lf 835670) (lf 32437539397643) (lf 32437539397643)) (lf 102816351084699) (lf 120410617757850) (lf 3293509)) (node (lf 1026919682631073954) (lf 630857) (lf 16175145129) (lf 3408241))) (node (node (node (lf 7305658333200028598407) (lf 10469687324) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11142112670088899641358) (lf 15906480269) (lf 1777849)) (node (node (lf 9731956873) (lf 933942) (lf 9731956873) (lf 9731956873)) (lf 7852171315) (lf 14832804051) (lf 3490077)) (node (node (lf 14698111115) (lf 15704342624) (lf 14698111115) (lf 14698111115)) (lf 68723839311925) (lf 121510733389981) (lf 3342675)) (node (lf 3288670247) (lf 47834057990151) (lf 1941613) (lf 3449251))) (node (node (node (lf 10403045515) (lf 12886237248) (lf 10403045515) (lf 10403045515)) (lf 35737416622097) (lf 113813011087502) (lf 139104664527037)) (node (node (lf 14161207443) (lf 113262583201856) (lf 14161207443) (lf 14161207443)) (lf 34638441930803) (lf 12617996333166656897094) (lf 3457327)) (node (node (lf 14832345229) (lf 933990) (lf 14832345229) (lf 14832345229)) (lf 139101174472885) (lf 12987084341976450695256) (lf 3318163)) (node (lf 1400875) (lf 99135754527527676485877768) (lf 139104396091565) (lf 3539327))) (node (node (node (lf 43431850270731) (lf 16107462768) (lf 43431850270731) (lf 43431850270731)) (lf 132503030849705) (lf 132505178579089) (lf 8657969217)) (node (node (lf 47832446984199) (lf 933955) (lf 47832446984199) (lf 47832446984199)) (lf 35737953542169) (lf 51133398278219) (lf 3473723)) (node (lf 1368227) (lf 35738222010417) (lf 1941733) (lf 3211625)) (node (lf 102816082649227) (lf 58829174300683) (lf 132507057856721) (lf 9664512016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25be3fc8263112d 0x22324b8c5770b9d 0x1fba4b9c26304e2 0x25ce4b987e904c2) (w 0x25d6233854f0891 0x116a4bbc3e90765 0x1dc24bcc45f07c2 0x1efc36e497b8faa)) (q (w 0x25fe3ea870c92fb 0x1b6238ac69f0e29 0xdc444449818faa 0x1efc3b2498386e6) (w 0x1a843e98674930b 0x1d843ea87d2930f 0x262e2b189898cea 0x1d844c6c7d50df1))) (q (q (w 0x257423a87fe931f 0x264e34d87769323 0x25fc36c49958b1a 0x26662078516932f) (w 0x11744cdc43112ed 0x267e3ea879c933b 0x1ef43ca49a18fa6 0x173e1d285cf0e3a)) (q (w 0x94a356c76b0d59 0x6b411d49a38402 0x269e0ef8326934b 0x212a4d4c2610711) (w 0x19d24d5c9330a52 0xed422f49ad8fba 0x26c6199884a935f 0x9424d9c4750ac5)))) (q (q (q (w 0xdc445349b58152 0x153448b49b786de 0x154449449b98a96 0x117a4dcc9b91232) (w 0x7a411e499d933a 0xe0e19a83829377 0x16ea4dec99f0ee1 0x199a4dfc24f00c6)) (q (w 0x1c324e0c223044e 0x174c30349c3931a 0x20f42078848938b 0x174c2da49c79082) (w 0x23cc1a888da9393 0xd8c1ad88c29397 0x1f243b149cb9396 0x2a448149cd8f8e))) (q (q (w 0x27464338016939f 0x274e44480a91159 0x222442b809d002d 0x275e35087c493ab) (w 0x1da24ecc36f070d 0x277638989db8ed6 0x1cea39cc7a30e71 0x277e370873b8ed6)) (q (w 0x1d424f0c6990dd9 0x278e3b087518faa 0x1bea34ec69d0e01 0x1a743ac49e58f92) (w 0x23341ad89448d3b 0x230c34088cc93cf 0x27ae33d894493d3 0x27b6494868111c5))))) (q (q (q (q (w 0x5a435c86b002d 0x21bc00b485f90be 0x216e42d801693df 0x1b341d286950e41) (w 0x1f663ec867493e3 0x8fc4f9c69b0dbd 0x27c48347118e22 0x27c00b49f593de)) (q (w 0x27d42a688671206 0x153c2aa891893eb 0x225a4fac9f513ef 0x23824fcc9070152) (w 0x224a4fdc8e50a9a 0x27e42a689030152 0x27fe3ea86e893fb 0x280e1778a018e1a))) (q (q (w 0x28162bf85810cc9 0x1d02503c7bf0e89 0x1a7c3d34a098faa 0x215c00b4a0b8bfa) (w 0x1b7c3d187da90af 0x283611f86df8cea 0x8fc507c69f0dc5 0x281c39b4a118e96)) (q (w 0x285629e83b29427 0x138c50bca090ec1 0x286e3e487c69433 0x1b123a0c97f0e81) (w 0x1bd60c686f50f86 0x67a50ec0a902d5 0x219c449834d04f6 0x287e11488c9123a)))) (q (q (q (w 0x93a510c277033d 0x1a3c3734a238152 0x67a156c6c9055a 0xe92373c91d10ce) (w 0x16043334a258e32 0x221c0cf4a278afe 0x1a54366488792b2 0xb0c3908695831a)) (q (w 0x37c28c42c3874a 0x256613d8a208d9b 0xe1a510c3530649 0x5040b54a2993ba) (w 0x23342a688c89457 0x4f409c886a945b 0x2740b54a2f8282 0x2232519c13d1463))) (q (q (w 0x22a40548a3586f2 0xdc44e94a3791be 0x5a51bca3706e6 0x16ea51cc13d0272) (w 0x280c1c54a3b8402 0x22ca1c5c8e51166 0xe5251ec8e506e2 0x27943754a3f8506)) (q (w 0x290e17883131483 0xe1a4e6c9cd0ac9 0x15342b04a458e22 0x29263ea8732948f) (w 0x29362268a4b8ec2 0x1d0c527c7c90ea5 0x1bb2529c50914a3 0x295611f897d92fa)))))) (q (q (q (q (q (w 0x24ba52bc4110a2d 0x213a52cc95f0926 0x1f4a52dc3350666 0x1f4e33a838712fe) (w 0xccc423497f868a 0x124c4784a5d91a6 0xd144524a5f91c6 0x214c00b4a619066)) (q (w 0x218e431801690a7 0x93a531c569127d 0x299e0508a6583fe 0x18323eec76b0fb9) (w 0x1212534c3e907da 0x117422f83e90862 0x1e8634d87a094d7 0x210c4a2852b1251))) (q (q (w 0x15fc21d85e894db 0xea41d6848494df 0x29ce3ea878694e3 0xa6c15383251199) (w 0x29de12f838894eb 0x19bc12f87110711 0x38415a4a798ce6 0x1eb253dc323064e)) (q (w 0x29fe37e8a7d8f7e 0x2a0622f84310835 0x2502541c99f0f0d 0x2a162df85c10c12) (w 0x18223eac7d50f51 0x10ec2f34a878b7e 0x65c0ed860d0c12 0x147c219841883b7)))) (q (q (q (w 0x1a7c3d94a898a32 0x75414a4a8b8c36 0x22c40d6892e951b 0x2a463e486ea951f) (w 0x275c3d44a938f56 0xa9c19d861b0cae 0x2a0c2d749d78cde 0x15fc2f34a838bf6)) (q (w 0x18343048477152b 0xb3416a8324952f 0x224c14186089533 0x16fc2e081ad1246) (w 0x1f14375865905d2 0x1be437d86a10d2e 0xcec15385350626 0x5040998a2d107e))) (q (q (w 0x26e4339866f0232 0x27fc3e24a9b9232 0xcec153865905d6 0x16fc1138a7b145a) (w 0x93a54ec6730cde 0xcec44988c903ea 0x1f142fd865904c6 0x232254fc66f0f3a)) (q (w 0xbac14d82a7064a 0x170454f86a10dd2 0x2a74304892308ea 0x5bc3fa883f0a6a) (w 0x3cc0b88393071e 0x22bc3738a9b02d6 0x246443389271242 0xbcc339891f124a))))) (q (q (q (q (w 0x2a6e18383050c7a 0x6b454ec251112d 0xfcc4d74a9f8342 0x1ddc2d5858d1543) (w 0x1bbc34b869b0f12 0x2a1454f82ef0dd6 0x3ec1c98aa38ce6 0x250c483881f0ad2)) (q (w 0x251449f88b3127a 0x18f41798a9b0a9a 0x19bc1c44a9b93ee 0x8840cf4aa58ce6) (w 0x225c0a08a9904a6 0xa9c0d081ad119a 0x21bc17982eb05de 0x1632553c1d51276))) (q (q (w 0x136426e861f05ce 0x1ba43b887a9154e 0x954552870d0d42 0x1ea62a682f30ce6) (w 0xcd4553c70d0709 0x5043b888cd0d42 0x3cc26e816b0b1a 0x15a43d48a9f1546)) (q (w 0x22cc49e8943120e 0x19bc2a68945127e 0x27dc31e82f30ce6 0x1dc654d89fb1372) (w 0xa9c1c289c30625 0x4640a08a2d066a 0x26e4339866f02d6 0x2a8e06e82b48f53)))) (q (q (q (w 0x23240a08a99064a 0x2aa6433832d066a 0x94c0fa81d50dcd 0x224c0a08a9904a2) (w 0xa9c0d081ad1192 0x1a8437482eb05de 0x3cc55483850e1a 0x249449388af0f52)) (q (w 0x2a6c4fd8771123e 0x26e417986730cde 0x9044be82e88ee3 0xc940ef829b0f53) (w 0x29ee339834f14f6 0x1ea615381e90f51 0xc1c0cf8a7b145a 0x4ec53c89fb060a))) (q (q (w 0x29404c80170fea 0x240c45781ad013e 0x249448e88671242 0x26e41798673123e) (w 0x29e64fb89fd00f6 0x16323d4c6730f51 0x1eac3bb861f09ae 0x1bac37786970d36)) (q (w 0x29ee33982e909af 0xcac54dc2230415 0x29ec14d8aa9864a 0x27bc09d87a9119a) (w 0x15a40d6809f014a 0x22cc49e8943120e 0x29e42a6886f127e 0x1dc403d89fd0466))))))) (q (q (q (q (q (q (w 0x1dc617989f71372 0x241c0a0809f1551 0x2aae43785551372 0x27c0528a391551) (w 0xcac0308a9a9473 0x154c4944a9b864a 0x2a6c51c8141120e 0x1f043414a9b90de)) (q (w 0x63400486c3155b 0x2ac60f181eb155f 0x250c3d48a9b1199 0x2a6e14d823300f6) (w 0x15d40c685c30b35 0x186425981169567 0x72c2c985d10c46 0xe942798ab30312))) (q (q (w 0x7ac2d685b107f2 0x1a1c35880090202 0x1b0c38c877d0f26 0x1c9c34286890d1e) (w 0x9c1e287230e4a 0x16342ba839707a6 0x1bb43ba82ef0b12 0x1a6435987890f56)) (q (w 0x1b6c36e86a10d2e 0x15342a786730db2 0x59c19541018ad2 0x90451681df0536) (w 0x1ea4154829f0202 0x24940bd807b0ce6 0x2352080ca9b0a9a 0x153c153890f1472)))) (q (q (q (w 0x40449f887b12ca 0x2462080c29b0466 0x250c49f856914f6 0x114430641898202) (w 0x98c2c7851f1246 0x187c3fa8589090e 0x24940a080990ad2 0x1eac12a89b91206)) (q (w 0x1a6c3bb86eb0d2e 0x15342a7823f0dde 0x1bb434c86dd0312 0x1ec339810105d2) (w 0xfe62a6892083d7 0xfe40f481eb1459 0x1bb434c86dd0482 0x1ec339810105d2))) (q (q (w 0x1f243d541018312 0x7ae4fb89f88313 0x7ae0f5854f13f9 0x6b40f541018202) (w 0x2aac46641018202 0x24f20f5c29b054e 0x2a451c43f98202 0x153c43389031192)) (q (w 0x153448f44b38a9a 0x902080c10107f2 0x153445743f983d2 0x40445981010d13) (w 0x186c54982f08203 0x7ac48c468f8ce6 0x22cc4fb89fd0466 0x1dcc2c641eb9286))))) (q (q (q (q (w 0x1a3c3d584dd0d2e 0x1f243b946b18c36 0x187c2c686b38f56 0x136626c84dd0e4f) (w 0x136426bc4d705e1 0x7ac45981ad09b3 0x246449f86730ad2 0x24f44a189f713fa)) (q (w 0x2ac436d824089bb 0x1a3c3d580f90d2e 0x275c259829b0c36 0xbf40b7883f0a6a) (w 0x2744064881b05ee 0x2194052809f035a 0x249c47a890313fa 0x40403d86731236))) (q (q (w 0x153448f85690a9e 0xbec40d468f89ba 0x1a3c3d4c9fb0eef 0x1a3e26e854d0202) (w 0x183414485e70c0d 0x11d422b89230812 0x1914273856508c2 0x16342c483b50b1e)) (q (w 0x1a8434c87610eea 0x247c33786d90dba 0x15342a78903123a 0x67c2cf8a968bcf) (w 0x12cc46482cf069e 0x98c0f483951246 0x19cc11f824104aa 0x219c48e807b0ee2)))) (q (q (q (w 0x240c04c87f513fa 0x1b6626e854d0a9e 0x1e2428d83f30b55 0x179c34b85210c96) (w 0x18843b886d90db6 0x4ec04c87f5124e 0x240c04f80a513a2 0x26e426e854d0a9e)) (q (w 0x27f42b481ad0f52 0x1534490868f123e 0x249408084dd0a9e 0xe1a080c4dd0a9a) (w 0x22ba2f3c23d132e 0x40626e854d0202 0x137634286830011 0x22bc341c1ad123d))) (q (q (w 0x1a3e1f083cc8d0b 0x1b6600580110205 0x232419382210415 0x219c196833b072a) (w 0xd3c110839493af 0x29ee107820b1473 0xc9c19582cf1545 0x27943b94a9390ce)) (q (w 0x15a415385890622 0x248c304858f124a 0x1f1432c85bf0b82 0x249254dc6730cde) (w 0x2ace1788aab854e 0x1b7455ac2550475 0x1bb435086991536 0x28b40f48ab30dd2)))))) (q (q (q (q (q (w 0x247c0d68a7b1526 0x1dc4339823313ae 0x20fc49385351242 0x22bc079891902de) (w 0x219c080816b0db2 0xe40e981b893af 0x248c141860904a2 0x2a4e43385bf0b82)) (q (w 0x94412982770419 0x1a843748ab30342 0xcec54986590f8a 0x2484339866f145a) (w 0x249c0b7883f0a6a 0x1b6445780f31232 0x224c433810102d6 0x1e1c2d64ab793ae))) (q (q (w 0x24943ce85690d42 0x248c0ef84750bf6 0x9541c88283064e 0x1e1c2d74ab98cde) (w 0x147c35083f31577 0x2af632c80df0f8a 0xe40ef832d002e 0x2ae4128824f072a)) (q (w 0x247c433866f1526 0x1fd44eb8893156e 0x1dc40b586d902e2 0x5bc41f85351242) (w 0x246449381011372 0x2a6c36d8ab493af 0x1be437d86a10d2e 0x19cc0f481ad062a)))) (q (q (q (w 0x2a6e50d879e9527 0x170423a85fb0cb2 0x19bc12a82831246 0xe54111820c956b) (w 0x224c55a8ab7849e 0x247c0b887f51526 0x46443385351242 0x249c19d8141027e)) (q (w 0x28b4457816f107e 0x1dc448c89d70282 0x5aa4ebc1011372 0x2ad60328a938db2) (w 0x2af255cc6a11575 0xe40e989ef150a 0x5041a6816b033e 0x77c1118ab5041a))) (q (q (w 0x19bc128824f072a 0x24fc49d886f1372 0x94c01e81b8950b 0x11741f985af03be) (w 0x1e7c2fd846108b6 0x1f1c35086970f0e 0x25042e086590f8a 0x2a1412a827b0506)) (q (w 0x241c49f886f0cde 0x129c28c4a8593ee 0x11742048a710a92 0xabc4f7803b08be) (w 0xc9c192816b156a 0x5c414189590282 0xcb419d8395119a 0x5bc42189451276))))) (q (q (q (q (w 0xec22e4abb90de 0x129c4f78a71157b 0xc940b58519055e 0x2ad41068141069a) (w 0x188432a4ab590de 0xa6c34b82dd0f8e 0x17ec0788a430f3e 0xe442308a71119a)) (q (w 0x117407d81190282 0xe401e88b302d6 0x5bc339866f001a 0x207c4fb89071372) (w 0x24ec437895904aa 0x153414189410502 0x1b340b5479f8342 0x4fc54946cd8276))) (q (q (w 0x256413b8ab4957f 0x5c412882530506 0x27bc49d816b0072 0x2b06366886f157e) (w 0x2ad42e0879f04a5 0xa0c4ac82771282 0x27bc0b8893f1276 0x2afc54285210d9a)) (q (w 0x21bc4dc89f7120e 0x2b040a08ab70a9a 0x1dc455d8a850a42 0x241c4378abf128a) (w 0x26e44fb89d70a9a 0x2904178479f8202 0x250c4acc2a70622 0x1bfc4f9823a950b)))) (q (q (q (w 0xa9c49e8311035a 0x1534339833b03d2 0x5041c88326956b 0x153455a8942956f) (w 0x95455b88cd1166 0x26e42a6816f1086 0x24f454f8a84956b 0x3ec2a6867303d2)) (q (w 0x2a8e551816a950b 0x23340a0832b069a 0xe5419688b3150a 0x1e7c44b8a7b156a) (w 0x251449f881f157e 0x1dc44eb854d10de 0x2a723b8c9b90202 0x27bc3fc803904be))) (q (q (w 0xc9442180dd02da 0x2a941c2832d068a 0xbbc37486a10e1a 0x19cc33782fb157e) (w 0x26e40a0816b01e6 0x117c347845a8f3f 0x1e7e3cf881e8d1f 0xbbc37486a1154d)) (q (w 0xcd440f82fb01f6 0x19bc54f879f119a 0x22cc48c89fb0ce6 0x275e110820c8f3f) (w 0x1be418982a71285 0x19bc4ec870d0d42 0x2a1608c88b30ce6 0x1bec54ec7c90db5)))))))) (q (q (q (q (q (q (q (w 0xcd412a8a84953f 0x6b41298896950b 0xbec4eb838b0342 0x5ac079881f157e) (w 0x19bc1848335150a 0x21bc4fd89b90ce6 0x67a1c5c2551166 0x17041aa894104fe)) (q (w 0xfcc06285af02ea 0x24ec437845f08ba 0x1b340b08548950b 0xf344f783a70752) (w 0x7d40ef8a850076 0xa6c44b832b064a 0x1e1c17782eb035a 0x2a9438686a10dd2))) (q (q (w 0x3cc40f8abf05f6 0xe2c466814102d6 0x404339879f04aa 0x25143b889fb1372) (w 0x22cc4fb8907127e 0x2aac189438b927a 0x1e7e45786730df2 0x1a8438687770709)) (q (w 0xcd4339866f0f3e 0x275c128479f915e 0x1e7c5164a8584a6 0x153449381190282) (w 0x26e41c5877113f6 0x6844eb82528f3f 0xc244338ab3157e 0x2aae25f8548954b)))) (q (q (q (w 0x2a9455ac6831125 0x1c3435086e91566 0x19cc3378255070e 0x6841288ab4954b) (w 0x1c3435086e91566 0x19bc19a8aa5070a 0x1fd2552c2fb0ce6 0x97c55bc83f02da)) (q (w 0x1c341c28389068a 0xa6c17586e90d42 0x19cc33788931552 0xcb41c24abb90ce) (w 0x37435083250e1a 0xe417781030dd2 0x3cc339866f0342 0x170414289229583))) (q (q (w 0x14840b0865902ea 0x67a561c32d0cde 0x248c0ba827f06aa 0x16bc22e85c1018a) (w 0x146c4e883f30076 0xa6c1928ac30d9a 0x1ba43c387c705d6 0x1c3438786a10d2e)) (q (w 0x77c11082550712 0x2aec560825304a2 0x2afc17d8aa51192 0x5ac07988af1036) (w 0x219c49389030f3e 0xe2c2a68921123a 0x27dc4dc877113f6 0x40608086730cde))))) (q (q (q (q (w 0xe2e0bf818104a5 0x50428c46e9950a 0x1dc623c83b28e1f 0x1e1e33982a7062d) (w 0x1c0a3cfc1ad0481 0x16fc32c469f8d3e 0x15bc29a833b0b6a 0x19bc48e8927107e)) (q (w 0x26e408081330a9a 0x26e420789028e07 0x15342a781010e06 0x1be435087c50302) (w 0x2a162b785b48e07 0x16fc481840f123a 0x19bc29a833b0cb2 0x1ea2337c54d0a9e))) (q (q (w 0x19bc4934aa582de 0x15340808aa5107e 0x5ac07982eb1372 0xa9c0c086730e06) (w 0x1bac37c86a10f8a 0x16d2337c6fb0d2e 0x1a0c12046a1881e 0x15342a7867313fa)) (q (w 0x1bec34b86db03be 0x27ea337c66f00f6 0xcec19a883f02de 0xa9c3378311124e) (w 0x19be0ef854d0ce6 0x5842a4843d1509 0x12fc25380e5064a 0x103c0a0851f0a36)))) (q (q (q (w 0x26e448e89031192 0x1a0e2a6854f0202 0x1a0a37cc0f302d5 0x153445781810cde) (w 0x16f2337c54d124a 0x1c0e20786838ade 0x240a542c1ad0b19 0x40448e88670e06)) (q (w 0x19be337854d0a9e 0x614381c57b0add 0x2aee29a8652954b 0x2332337c66f1371) (w 0x2b0e14d82a70656 0x2b1603280670b79 0x2b1e20789f7120d 0x81c537860304a1))) (q (q (w 0x103c22f4a6f844e 0x16f453785b49593 0x117c22d803d0ade 0x4044fb8907081e) (w 0x19bc4dc893b10de 0x27bc4fb8907014a 0x19bc0a0813b027e 0xfac2414a6f9372)) (q (w 0x16f2565c6090c16 0x1a0a566c06100c6 0x404207893b10de 0x19bc4dc89f7120e) (w 0x15240b083248d07 0x16d4113843d040e 0x3942508683154a 0x27c4fa851f0a36)))))) (q (q (q (q (q (w 0x241c05480a5081e 0x19bc437810113ee 0x129a341ca6f1372 0x1a0c0b58acf81be) (w 0x29bc28f851b097e 0x19bc4dc8ac71372 0x153448141018202 0x26e4207866f920e)) (q (w 0x174c2db468393ee 0x2b1e310861a94df 0x1992399c99f0e65 0xf4128499f8c42) (w 0x19ac265854695a3 0x2b56100824e95a7 0x19a2569cad30ccd 0x199256bc621065a))) (q (q (w 0x1a244594ad98ba6 0x2b6e153861e8d13 0x16f256ec2fb103d 0x81a56fc683154a) (w 0x16d42ed8663064a 0x540728adf0e06 0x2a428f851b13ea 0x4040b3809f014a)) (q (w 0x81a381c9b90d06 0x2afc0a0801715a2 0x14e4062851b0d9a 0x174c2ec83b3090a) (w 0x16d40c0857f0bb6 0x117c22d83e10b7a 0x285629c8a1493eb 0x2a944fa4adf8a2e)))) (q (q (q (w 0x26e434181010e06 0x19be4fb866e8d07 0x19cc3cf46838d06 0x27442a689ee8e07) (w 0x2a743d5479f8076 0x18642df899e93eb 0x3be07784ce933f 0x1e32570c1430a31)) (q (w 0x2b9637f8ae38f46 0x7a43c38ae78b62 0x1992574c943119a 0x93a575c66b05b6) (w 0x93a576c2270456 0x19ac577c2230452 0x7341274af195da 0x73401c81b895e7))) (q (q (w 0x94a57ac24f04a6 0x225c57bc6e900ca 0xc4a57cc1a1035a 0x2b9418a4afb854e) (w 0x1e2257ec1e90b5e 0x2c063758aff8f92 0x1634581c5691249 0xc5c37d86970ee6)) (q (w 0x224c0d681e90ce6 0xf41538af7123e 0x4fc0a089d1145a 0xed4366851b0232) (w 0x117c49286831242 0x16b23b9c9b90cde 0x2c160f4831515ca 0x247450a8773115d))))) (q (q (q (q (w 0x116c1f089b90202 0x2c123b9c66f08be 0x2bdc49e88970ad2 0x199401e832d0b7e) (w 0x130400b8a2d0cd2 0x129c08c813f0282 0x250c28b86cd0a36 0x21bc49d893f142a)) (q (w 0x116c1f087730a9a 0x1a0c080867308be 0x22ca3b9c66f1372 0x1dcc1f9856915d2) (w 0x2bdc44b8119127a 0x5ac0a08683127e 0x1e7c01e89431372 0x104443786cd002e))) (q (q (w 0x2ba63b989b90cde 0xd4c2f2847d02e9 0x19a433289e706b2 0x50428c84a70982) (w 0x1b3449d86470612 0xc4415388b293cf 0x16bc3c6869b0dfe 0x180c127889703d2)) (q (w 0x16fc116820d0bca 0x19cc3348665065a 0x104420483f30202 0x24ec43789b90ee6) (w 0x2ba422e8683127e 0x129a582ca2d0cde 0x15a43584b078982 0x22cc49e82a715f2)))) (q (q (q (w 0x2c143108b070a32 0x11744a189e7145a 0x102408086cd15d2 0x24fc4dc866f0ee6) (w 0x225a358c6830a9a 0x135c0d081ad0dd2 0x24f44a182a70ad2 0x1a0c49f84110ce6)) (q (w 0x144c0b588b301e6 0x19bc4dc87730d62 0x117226bca2d0a9a 0x1e7c2f289e788f2) (w 0xc9419380dd044e 0x104420486830cc6 0x153449d8a150cde 0x1ac4289816b0202))) (q (q (w 0x2ba626b89b90ee6 0x117457cc47b02e9 0x24ec50a80dd0f3e 0xd4c289816b0a9a) (w 0x19bc3b9841109ae 0x26e408086b10a82 0x5d413e80c6960b 0x2aa457c845d07ce)) (q (w 0xd4c03b819f160a 0x1a0c333835906ae 0x21bc33784110812 0x153449d8a150a82) (w 0x1dcc35885130202 0xf9e57484d71372 0xc9406e82d30569 0x5ac26b83e70cc2))))))) (q (q (q (q (q (q (w 0x153443786b10a26 0xf9e3b989b90202 0x94426bc6030bc9 0x664169820b0cce) (w 0x1e7c01c845d056a 0xc9419380dd002e 0x104420486830202 0x219c0a0816b123a)) (q (w 0xf9c33789b90ee6 0x219c0a08aa28d63 0x1ac41ab89b907ce 0x9f4128479f8202) (w 0x2aa43d481751582 0xd4c37389fb0f3e 0x1ac41ac835706b6 0x4040a0816b115e))) (q (q (w 0x19bc3b984110d06 0x9f61f388671372 0x2acc0d086e91569 0x1e7e2b485b08d63) (w 0x247a3d4c91f124a 0x1e243d4486f9606 0x224a4fdc6eb0d2e 0x27ec0ef81e915ea)) (q (w 0x28b4341892107e6 0xf9c3b9886704fa 0x28b434186730d62 0x104445780f304fa) (w 0xf9c3b989b90cde 0x27ee2df866a8d63 0x11740cf84d715d5 0x2bc4127803d036e)))) (q (q (q (w 0x77c0f4889315ee 0x2a8e433891d1242 0x1bfc34d878d0f51 0x2a8c339832d062a) (w 0x1044433813b002e 0x26e4289866f0812 0x28b4358816b0232 0x1a0c1f3892104fa)) (q (w 0x1ea6080877307e6 0x1bfc34487871249 0x16fc2d7878d0d36 0x5c55187a90cd6) (w 0x5ac08c813b0a26 0x219c13e8a2d0d62 0x102420883e71242 0x26e4337877307e6))) (q (q (w 0x1e2a13ec6830202 0x18642d587ad0f7e 0xfcc24385bf07cf 0x1a6e28d85190cd6) (w 0x8fc1538a8b0dc5 0xe541938255145a 0x1a6c2a0817514f6 0x1ec34181010ce6)) (q (w 0x27dc4fe82331372 0x9f43378099013e 0x19141f781dc8d37 0xd841af86e70b42) (w 0x285433081750722 0x1c0a358c91d0a82 0x1eac0f486970db6 0x121c07286190966))))) (q (q (q (q (w 0x6ec34d86b10a32 0x249443781ad14f2 0x1ec0808689123e 0x8cc34189211232) (w 0x4ec04c89f713fa 0x27c43380a5002e 0x1a6e4dc827d0cde 0x1632358c69f0621)) (q (w 0x1b7434c87750d0a 0x1a163398263047a 0xe4c14782dd033d 0x181c30686630bbe) (w 0x114c1f286851246 0x18843fa807b076a 0x247450a80d90d36 0x5d448f89250ad2))) (q (q (w 0x264080851b0a82 0x147c07284b303d2 0x29400b89b90276 0x2464337809f10ce) (w 0x9f44fe86831242 0xa9c344445393ee 0x1b6c34b87ab0c3e 0x11e44918263047a)) (q (w 0x15a40f4845308ae 0x39450a89250966 0x19cc28f851b090e 0x27dc4fe807b0202) (w 0x4ec48e86831242 0x27c43380a5002e 0x2643fa89191372 0x114e48f827d0cde)))) (q (q (q (w 0x5d2259ca9d0f11 0x2324193835b06a6 0x27f408081df03d2 0x264341892113ee) (w 0x219c05280170276 0x26e413e866f013e 0x1a6437682e88203 0x1a0c43789208cdf)) (q (w 0x1b6c38188ae8d0b 0x1a142d887890d2e 0x247c22983f30202 0x27f4341892100f6) (w 0x5d2080c27d13ee 0x50419544538132 0x1a262df85aa8d0b 0x1cf234bc2550c19))) (q (q (w 0x1a6e38c86998f82 0x7ac4a1856909b1 0x9f44fe8673035a 0x4042a6893f0aaa) (w 0x1f0439641eb8d06 0x15340f588b284fb 0x4042a6893d0202 0x29405488528203)) (q (w 0x1366207851e83d7 0x1a0e19581811551 0x19a2376c3530cd1 0x97c40147038c5a) (w 0x1674306472d9142 0x8cc130872c8e7b 0x1cb64b9872c8ee7 0x19623c3c1a105dd)))))) (q (q (q (q (q (w 0xa9c47847898b82 0x29401c816a8f53 0x1eb628a816a8f57 0x1dd2433c5c10bf5) (w 0xcec41c47758f7e 0x26e626283b290df 0x14624fbc0a908b5 0x25f411d49fd8866)) (q (w 0x29e61f183b2945b 0xcaa3a9ca910ea5 0x15a44764a8b8536 0x1f2439a4a9191d6) (w 0x267c2d54a9d8df6 0x2a8e1018252933f 0x117a554cae30b5d 0x282c3714ab38152))) (q (q (w 0x203640680168dc7 0xe940048aad0e31 0x3a402280410e33 0x282e089811501da) (w 0xa7614e82a5155d 0xc9a0c7c18f002d 0x27c40c64aad869e 0x2ad6263866493e3)) (q (w 0x2b0648b8123107d 0x15b2516ca2d05e1 0x37c081456d8af6 0x19e434088f295d3) (w 0x2c0e514855e95f3 0x146a3d2c76b0f49 0x115a582c53d081a 0xab40c64b09881e)))) (q (q (q (w 0x87e10f89f0855b 0x157a4fec9fd0a3d 0x293c3eb4b0b9312 0x2c3e33a8507161b) (w 0x2c462a586790a4e 0x2c4e1fa83fd0e31 0x146428b80670831 0x19ec1a28384962b)) (q (w 0x2c660a08324962f 0x187a58dc377114e 0x1822187c5b1061e 0x292c2ad4b1d851e) (w 0x16aa58fc4670896 0x285c2b14b218b82 0x122438c4b2389c6 0x1e8c3ab4489892a))) (q (q (w 0xfec2d885070f1a 0xecc21d85b8892b 0xc8a2dcc3e91336 0x142a3c6c2d305b6) (w 0x2bcc1294b258a4e 0x19c02f845a95e7 0x14244f1855e964f 0x2cae2ec85b49653)) (q (w 0x1e943b44b2d8816 0x164423885f48f4b 0x158c5258448965f 0x2cce07d880e9663) (w 0x1d163a289850abd 0x1d224c2c4670be9 0x19d23eec6750fba 0x14d45854b358fae))))) (q (q (q (q (w 0x22941ad8832966f 0x2c2a59cc5270a52 0x1f243eb4b3b8a4e 0x1f5e32986750f8e) (w 0x157a390c7210749 0x1f1e3e387c90ec6 0x203a59ec09f02d5 0x1dac3a44b3f89de)) (q (w 0xc5c34f87de8e93 0x1c5c3794b418cea 0x19d417587df0de7 0x116c01b84569687) (w 0x2d1e59f8892968b 0x117a5a4c33b0625 0x19d25a5c16b0076 0x1f3c32c47db8fb6))) (q (q (w 0x138a3b4c7690ed6 0xe525a6c0fb0e8a 0x2d141e64b4f851e 0x278c2b04b5188ae) (w 0x2d560a0888a96a7 0x13824d0c9a10ce9 0x16f25abc765140e 0x1c741d24b5987e6)) (q (w 0x2d6e54d86528e3b 0x1bee37d87c91669 0xdd45aa47c9862a 0x2d762058b5096ab) (w 0x2d7e2718a170ab5 0x166a38fc71f0749 0x2d862c3858d0386 0x2d8e2258a4b0ac1)))) (q (q (q (w 0x158a34dc69b0749 0xe1c4464a4d949a 0x1d663b5875896cb 0x105a5b3c1450a3d) (w 0x2da62db85b500d2 0x158237dc6fb0625 0xcb41ca49899312 0x19d4586850896d7)) (q (w 0x2db61a88324961b 0x163c3044b6f8262 0x2cce599888896e3 0x25d25b9c3bd0891) (w 0x88c1034975877a 0x2ac0b54b758632 0x2de617d838896ef 0x6ea2b6c1850ad9))) (q (q (w 0x160431941bb82fe 0xad60c182b48c67 0x822103c181040d 0x60410642098302) (w 0x82e0c0820a841b 0xada0dcc17f0371 0x60c15942b78306 0xac60c182b08567)) (q (w 0x1792107c181041d 0x15f42d145e58afe 0x17a62bf85e88b47 0x1cb22f1c57f0bc5) (w 0x27c0f5472d86fa 0x15be0c2856e83d7 0x2d524ebc18113ad 0x60c5ba4b5586f2))))))))) (q (q (q (q (q (q (q (q (w 0x7c60bc81f096eb 0x101a1e3c397078d 0xe6420244078732 0x100e1cc8402880b) (w 0x16620f9c17903e5 0x15d42cd45998aea 0x18ae2bc862a8b37 0x6ca314c5790c51)) (q (w 0x15dc2e841b382ee 0x17362bb85cc8ba3 0x126a24fc39b093d 0xe6c24e449b8736) (w 0x7be0bc81ee893b 0xf120dac1770369 0x5f42b543c5872e 0x135e2bf84d68ad7))) (q (q (w 0x2c92551c09d1545 0x19f44d94b258a96 0xe0e1b783829367 0x2bd253dc18114f5) (w 0x27c55f438b8716 0x2bd633e8b1e957f 0x2ac2521c3751485 0x15345914ab182f2)) (q (w 0x2c4e1cc8b12963f 0x2cc2581c6811605 0x152c59d4b238a9e 0x12261cd84889663) (w 0x2ca259dc54d16bd 0x19ec4bf4b298a96 0x1a46348800892ff 0x22349c6930011)))) (q (q (q (w 0x1a2c00446878d0e 0x2634680088d17 0x632346c6c30319 0x1b1c0c646c38d8a) (w 0x1b1e364818c8d8b 0xdea0c6c6cb0319 0x1c1c1bd46c98e12 0xe9638d83a486f7)) (q (w 0xf7a365c72b07bd 0x1cc421743df8e52 0x19d63ef8674885f 0x1aaa1efc7bf07bd) (w 0x1e8c36546ab8f46 0x10be3d1842e8d97 0x1afa35bc76b0d6d 0x1c5c35746bf8ed6))) (q (q (w 0x1ae638b86b88d5f 0x1dba360c7170d81 0x1f0439147078f82 0x1aee3e086ba8e13) (w 0x1b4a367c7c10d9d 0x1f041bd46d38f82 0x1a1e3e1868686f7 0xe92361c7c30d85)) (q (w 0x1ef434543a58f86 0x1b163de86c48d17 0x1e0238bc7bd0e39 0x1e6c004471b8f36) (w 0x1b1e3cd86c68013 0x1c7a348c75f0d21 0x1c2c351471d8ebe 0x1a4e38586928d47))))) (q (q (q (q (w 0x5a0bfc17f002d 0x61400b41918322 0x6060c08016830b 0x5a0c1c183002d) (w 0x21dc00b470b90e6 0x1c8e44180168e3f 0x5a394c87f002d 0x21ec00b472b9062)) (q (w 0x5e3f380168e63 0x67a007c00f033d 0x540cf40138026 0x15cc1ce856a802b) (w 0x135e21d84d6833f 0x2bd21c1c67b0705 0xde458d456b8a9e 0x1dae33c8b308ebf))) (q (q (w 0x5fa3b7c3b508ad 0xfec5b94781807a 0x1e8e52787348f37 0x2d223dec3751111) (w 0x3c0c147bf8246 0xccc1c247c18026 0x1f7e5278b348f87 0x182a3f3c3fb161d)) (q (w 0x1941054831887a 0x44071868290e7 0x21ee4c3870c90ef 0x2d4243fc9a10bf5) (w 0x284c22748838812 0x2c3e528850c95eb 0x117422b80630835 0x18341158a949637)))) (q (q (q (w 0x8b42f24b318c0e 0x4c41924b498cd2 0xd0e1a1869496bf 0xe224d0c9a10be9) (w 0x1841054b7390f6 0x54007885296f7 0x340a34b7d8026 0x2e063ef850a96ff)) (q (w 0x2daa5c1c3530cd5 0x170443f4b8585e6 0x2e1e02d840290ff 0x18645c4ca7d0e6d) (w 0x20c1e0844c9717 0x1e8e3d185068783 0x2e3619181390569 0x1d643bc4b8f864e))) (q (q (w 0xfec1de85870a0e 0xc141838b7c9723 0x21ec1c24b939136 0x2e5e2df860a972b) (w 0x25fc50d82550cb2 0x222a4bfca61166a 0xf3422e47bd8f7a 0x106c530c0630016)) (q (w 0x14225cdcb511733 0x2e7632b87bf0c2a 0x2e7e2fa87330891 0x19a25d0c5bf0b69) (w 0xd6c3344ba38982 0x2e9e11385e8974b 0xe525d4c5b50b7a 0x3ec2704bab85e6)))))) (q (q (q (q (q (w 0x2ebe01a817e975b 0x1e125d8c71d0f05 0x174c5b44bb38d26 0x173438e8796976b) (w 0x2ede57187468f2f 0xef42b484df0b56 0x146a5dcc49307f6 0x2d144294bbb8282)) (q (w 0x27c25dec515164e 0x17d25dfc5c90b8e 0x3ec2724bc18b82 0x2f0e3ec880f140e) (w 0x18b45a4cb490cc9 0x2f1e3168664978b 0x18225d4c40f1751 0xcd43e94bc98bae))) (q (q (w 0x14ac0918b9c9797 0x2f3616d866a973b 0x16d25e7c58f0c0d 0x226c5be4bd18866) (w 0x12725e9c22916fb 0x2ce4335449d8d36 0x8c1e3469b8a42 0x150c2a283b2878f)) (q (w 0x151634a87988a87 0x143255ac4c51569 0x1e542e6430f861e 0xf941f086068b9b) (w 0x182c1f586089673 0x112c1e3844897ab 0x2f5e149860c878f 0x2f662e985dd1629)))) (q (q (q (w 0x2f6e21384210891 0x1a4a0d9c1b30b19 0x11342248055003e 0x33c24f873f17bb) (w 0x106224fc4df09c6 0x4cc28c473f886a 0x2f86233898a97bf 0x14de38b875d0a6d)) (q (w 0x186c30c80d30935 0x175420685b481a7 0x112402a84068937 0x10842d54407889a) (w 0x1a543c2475d885a 0xcac1ac820a97c7 0x2f9e1a9832697cb 0x161a5abcb570abd))) (q (q (w 0x11843034bcf979e 0x2fae16782b497d3 0x2fbe1958bed864e 0x2fc61f483ed1389) (w 0x2fce28d80e3094d 0x21da5fac3bd09bd 0x2fde253887781ca 0x2fe6192822110e5)) (q (w 0x2fee1a781fd064d 0x146a5fec4870c39 0x440718bff8832 0x2f7a600cb15094e) (w 0x137c4198bdf890e 0x1f645858a070a6a 0x13bc44e8c03877a 0x301644b88a5101e))))) (q (q (q (q (w 0x2c2a603c2f30709 0x14ec1d94c09967e 0x14846044c0b8a7e 0x16f421e8ba6981b) (w 0x30346024ba78b6a 0x1b540f84c05912e 0x301444941f18d8a 0x2c7412a8b648dab)) (q (w 0xecc5be859d17aa 0x18bc196840d0446 0x19ac2da85b70c5a 0x2d9644d85d315b2) (w 0x3016203827d1449 0x25d427683bd0842 0x158c44984b508ce 0x2d9445084670ac2))) (q (q (w 0x19d439c89db0e2a 0x227455287db135a 0x169444a888f1132 0x22842ce89c496cb) (w 0x276c2b0846108ce 0x2d942908a15135a 0x225444b889b0daa 0x2d9632585aa8dab)) (q (w 0x1a6428d80d307e6 0x20cc5128c030266 0x226429a852d0aae 0x29f42b48895111e) (w 0x119459a8aff0fb2 0x25fc45240d388c6 0x5c444645579066 0x34c2abc16d0aae)))) (q (q (q (w 0x229423084690fd2 0xfcc5b2861881a7 0x4cc28c851b090e 0x228234cc5351066) (w 0x1a642b0846701a6 0x26b453e8aff13b6 0x22742b487d9166a 0x34e452889f112a)) (q (w 0x14d419d87690ac1 0x14d40b6883292ff 0x22942ab84690fd2 0x1fa423388a108c2) (w 0x34c451455788d2 0x1992069c6d5112e 0xfcc4cf4b658bba 0x267e28c851b090e))) (q (q (w 0x186a601c2a71111 0x222c601831315ae 0x2bfc4cf81190282 0x1f6459a8a7d13ca) (w 0x227c451889d0ad2 0x34e36a80d3112a 0x26b44ed85570ac1 0xbcc1c445578a42)) (q (w 0x223432e82550c8a 0x16745eb86070c1a 0x11a427388a10fd2 0x1584585846108ce) (w 0x1c544d689db0a42 0x34c2ab8a150cea 0x34e44a88971136 0xeca2abc5d50b69))))))) (q (q (q (q (q (q (w 0x10e44bb46d58b3a 0x2fcc28b4977898a 0x300e19a838497e7 0x2caa606c33513b1) (w 0xd5c3344b2b881a 0x1b4c0f74c0f8c5e 0x29f430c4c118d1a 0xb6c3194c138fb2)) (q (w 0x305e1b3866a982b 0x18bc5be4c198bb6 0x22241de8bc29837 0x228c0698493113a) (w 0x2f0e55285b481a7 0x1a4a069c0d31125 0x222c18781ed0932 0x1494291869b0e42))) (q (q (w 0x16c4428888f1132 0x2c0a187c5ab0b7e 0x30644194b03866a 0x142a60cc5210a52) (w 0x2fd260ec55f13c6 0x1f763ee8bf58926 0x145a60fc22d0cd1 0x1e3a610c43d086a)) (q (w 0xeb427d4c2393b6 0xeca613c3a7184b 0x119c5e04c298872 0x30ae21886069783) (w 0xe52616c5df0ccd 0x5bc4194c2f869e 0x1dbe1f9876e9863 0x141a5cec33b1739)))) (q (q (q (w 0x28243a884df0ede 0x2e9c1d68bf28edf 0xf8c5a84c339752 0x12f44cc4c3588ae) (w 0x30e62048bf2986f 0x81a61dc40b0765 0x1b0c3724c3d844e 0x9f4202427584ea)) (q (w 0xafc3154c3f944a 0xeca15fc6190c3e 0x176c3334c418c5a 0x2eb62778bac9887) (w 0xeca622c07b135d 0xeb461c4bc5978a 0x28545e383b29873 0x311e23a8560978f))) (q (q (w 0x224a619c40f1865 0x1e942fd4c099812 0x312e605851a9893 0x3136312829f0c35) (w 0x116a604cc09112d 0xfcc5e14c4f80c2 0x30de2628c3698a3 0x2ef22abc40b0aad)) (q (w 0x266428d8bbd81c6 0x7ac4d74c53881e 0x146c24380e309be 0x2df24d7c40f1332) (w 0x151a62ac36106be 0x9b434a4c578752 0x124c3b74c5984ce 0x124c62885068edf))))) (q (q (q (q (w 0x31543344c518ea2 0x1c743dc862898b7 0x26e621989b898bb 0x194c16484b718b9) (w 0x10d43034c5f8cb2 0x1dc623b877098c3 0xecc23c859d1661 0x2d761d38b5c98c7)) (q (w 0x174c5f88ab50765 0xac616782b098cb 0x1d82630cc611661 0x1ee2633c55f18a2) (w 0x1e942b14c698e3a 0x163c5984c6b8bea 0x116c1da84090b0e 0x28244d74b3188ba))) (q (q (w 0x118444b85630ec2 0x2244604852118a6 0x128428c49af81a6 0x31b60f685b098a7) (w 0x2cd457f81890d31 0x146c207889f0ad2 0x148429a88330266 0x225c6048527112a)) (q (w 0x228c44e80d31122 0x104c1034699914a 0x306434d85b50b6e 0x1d243d8469b8ba6) (w 0x31be04c845c9833 0x11843f48c71876a 0x1d242b189b309be 0x22844c389ad0ec2)))) (q (q (q (w 0x34c4488aa50d36 0x124c44b8c090d32 0x1a6e44a88a31126 0x1a4a639c0410221) (w 0x334390830f0802 0x137c30f80270776 0x1d6457f818909c2 0x15a44d68b350e92)) (q (w 0x226434d889f113a 0x149434c8851111e 0x124c44b8c090a46 0x2cfc44a88a31126) (w 0x7aa187c8971126 0x181c45041eb8276 0xed42c3858f0bda 0x16ac230845d0b7e))) (q (q (w 0x2bfc3ba856303d6 0x261c59a87d90ec2 0x26641f9889f0ad2 0x148444b85170a32) (w 0xc3c06988911812 0x2ef20f5c8a3113a 0x6242b1899f08c2 0x261c59a876115fe)) (q (w 0x224a2f6c89f0ad2 0x7ac2f6830f135e 0x1a646048521112e 0x22740698891061e) (w 0x10ec1d940d39146 0xc3e5a3889683d7 0x1e942fe40d381a6 0x1a6624984e08bdb)))))) (q (q (q (q (q (w 0x139234dc49309bd 0xc524d7c50714a2 0xe9c5a84b3f8d3a 0x3ec1774bbd8866) (w 0x31d61f18b1a9813 0xe9c1f18bf11635 0xe9c6328c7497e3 0x190462a866698eb)) (q (w 0x31de4e285d30b3e 0x316e2cf864118b5 0x315463cc62f0cd1 0x18342ef828f16fa) (w 0x199a62dcc5b0c0e 0x19041d98c55087a 0x131444d83ed0b3e 0x224c5dc889c98f7))) (q (q (w 0x316c63d86070b7e 0x22342738c77113e 0x229433e88a10d02 0x17746204c7d8cf2) (w 0x167c62a866b0cd2 0x1912620c89b0b3a 0xa3c5c98b7d0c5e 0x31fe303860d0bbe)) (q (w 0x182c33382891835 0x2e4c1ca4c1b98aa 0x315460d85df0c02 0x228a60dcc7f0b3e) (w 0x1a044468c1b18fa 0x19e4452867d1142 0x19ac58e8c5498fb 0x22745dc88a298ff)))) (q (q (q (w 0x16fc2e9889f1126 0x139c4bb8c4118fe 0x2284340888d1136 0x31f433c88a50cfa) (w 0x199c26583b29903 0x167c6208c550872 0x310644d83eb0bfe 0x31545be862f0ccd)) (q (w 0x320e3048b1d0512 0x2e4c322865f0729 0x310464186030bbe 0x22344488c7d1902) (w 0x229433e88a10d02 0x31f644a88970cf2 0x1e6a640c6370cc9 0x19123d1c3fb0f46))) (q (q (w 0x1992642c65d1726 0x1cec3c74c878bfe 0x31f663e80d29913 0x322e1d9843d0c0d) (w 0x131444d8c7518f6 0x2294340888d18b6 0x31d633e88a10cf2 0x1d842498a091759)) (q (w 0x14a42ae88a31112 0x18b433483631066 0x25dc1d98893101e 0x31d4230847708f2) (w 0x223444a889b09ce 0x228433c88a50d02 0xc1c62a4c758cfa 0x315662086690c8a))))) (q (q (q (q (w 0x320c32285df1725 0x11e41d9862d1882 0x229463a8c1b08ee 0x19f433c888d1142) (w 0x31f4069889b0d02 0x31f6320866498eb 0x225a646c5dd0c0e 0x3ec50c4c7598ea)) (q (w 0x2274444855d077a 0x139c5eb87e908d2 0x203c4498681111a 0x148463d867d1142) (w 0x2284340888d18b6 0x286633c88a50cfa 0x323e1d984bd1629 0x310464185dd0ba6))) (q (q (w 0x229450c83e912ee 0x19f433c888d1142 0x31d4069889b0d02 0x3942534a199122) (w 0x286650c88969923 0x31a2649c679112d 0x1574245862b08de 0x29f44ed84e10c36)) (q (w 0x16ac3c5878f140e 0x222c2b480fb054e 0x228c44e88890572 0x144c1058b7d064e) (w 0x198c3f4806307e6 0x224c115828f0b7e 0x2f5c22e8457101e 0xf3c1f18a690c0e)))) (q (q (q (w 0x227c2908a1518f6 0x22344508c7718b6 0x226444d86810cfa 0x225c45284e7111e) (w 0x286463a80d31926 0x16ac572831298b7 0x228c4448569054e 0xfcc08c889d1116)) (q (w 0x145c28c832d06a6 0x227c26384bd0cd2 0x2f1c63283b30b7e 0x223445088a508ee) (w 0x225c340867d0cf2 0x226c62d83e912ee 0x286650c8c7501a6 0x22344508c1b1149))) (q (q (w 0x2b96340867d0cf2 0x306e50c80d3112e 0x316e0698c931149 0x31fc2ee85d31801) (w 0x31a66208c550c5a 0x31a464185df1909 0x19f444688a11882 0x286406988970d02)) (q (w 0x306e63a8c5b1836 0x3152620c6910f71 0x11e450a83b30c5a 0x223445088a508ee) (w 0x1a0433e867915ca 0x286460d88971136 0x199a069c0d318ea 0x9541ca488d8456)))))))) (q (q (q (q (q (q (q (w 0x1b2c05882729433 0x1b0c1dc86e5089a 0x22643118625177e 0x17f410e8851111e) (w 0x34c33887a10bea 0x14d43b4855e8163 0x30bc1a68b7c84e7 0x139c5fa88928d97)) (q (w 0x122c60246e59146 0x1b9444983bd09be 0x223c44c889d0b22 0x22942e085c709ce) (w 0x2924372c4671146 0x17ec2fe87611412 0x139c2b187670f42 0x119c1ca82550ce2))) (q (q (w 0x1da644888a101a6 0x8ac572cc511129 0x5c414b88931866 0x306e4518395154a) (w 0x1c8444e85930d29 0xd24311846d08e2 0x196432985fb068e 0x306c44f85c10bee)) (q (w 0x1d9c3b187a11436 0x20cc29a855f0ec2 0x2144447889902de 0x139c45288a10ce2) (w 0x228c069839504aa 0x224c6198ae49837 0x20cc29a8aa515cb 0x16fc2e0889f02de)))) (q (q (q (w 0x1d843b387a10bf6 0xa343f484751366 0x228433888a31836 0xe5412a84e7114a) (w 0x31244d94c1b81a6 0x306c3b44c4988ea 0x1b2c3de4769912e 0xd343de46cb81a6)) (q (w 0x306c5e986ca9837 0x1b9405846cb81a6 0x286c32b8659113a 0x1d8c29a8a491412) (w 0x158c41987610ece 0xcb41be867102de 0x1b2c0de88a301a6 0x228445284e708ce))) (q (q (w 0x227c2b78ae48163 0x286c32c85bf0b82 0x14d42af87610ec6 0x19c444d816f1066) (w 0xcb445288a101a6 0x139c05888911146 0x2c631f88970ed2 0x2efa03ac43700e9)) (q (w 0x16442c98bad0916 0x228c44e8893068e 0x191444486210cae 0x2824428888f1132) (w 0x203c3b18a1b0ec2 0x163c624816f1066 0x5c43f484750bfa 0x19c42af87670f42))))) (q (q (q (q (w 0x2284069839504aa 0x2c645288970162 0x22446338c331129 0x224c2da83f312ea) (w 0x226c2b788a3113a 0x157c3b08a491142 0x14222b7c0d30ce2 0x15bc44f463f8246)) (q (w 0xcb432c85bf0b82 0x157c3b18a1b0162 0x225c45080d30ce2 0x13bc44940b1914a) (w 0x225c5a380b08adf 0x1b2e29a8c308163 0x2c644b88a50162 0x227c5fd81fd1719))) (q (q (w 0x2e4c3de838f0b82 0x185417646e5860a 0x3ec59d8bad0b0a 0x17d4451889d1126) (w 0x203c17986e50ca6 0x1d84504876d0de6 0x1d8c50d87670f42 0x5c43f484750ac2)) (q (w 0x15bc06986711112 0x225c05888a1101e 0x229444b86cb114a 0xe406f817e8163) (w 0x1a3436981f285db 0x23041ad88348adf 0x2c0a365c5270a52 0x12e416146e58a4e)))) (q (q (q (w 0x54c0e2821b0856 0x4b442b421b82aa 0x10ae100832a8587 0x12e641a81331161) (w 0x12e23b4c33b0cb1 0xb0a25cc5350a4e 0x814195412f825e 0x14a40b688348587)) (q (w 0x13bc45748518fd6 0x1a3244cc811111f 0xe12572c25704b6 0x632581c32f05fe) (w 0x147a5a3c25704b6 0x26dc2438b8d8282 0x2f4e504898709be 0xcaa60dca2b136d))) (q (q (w 0x3a618c327059e 0xc9c1958aef059e 0x30ce1278253039a 0x215a628c4d70cd5) (w 0x315645b80150026 0x92a62dc4690fd5 0x14a45944c678506 0x31560078c5498d3)) (q (w 0x93a63ac5631165 0x8041934c77850a 0x2bcc0dc825298f7 0x320e167866898ff) (w 0x294e34d849314a5 0x145a642c03d04a5 0x942649c51b01c6 0x12f428c4c95850a)))))) (q (q (q (q (q (w 0x2a422e4c97898a 0x1ec1f9844e9933 0x138c0798c1b17a6 0x2f4e52484e7077a) (w 0xf8c64dc03b0799 0x22b451b8c991836 0x157a64ec98306fa 0x121c28c8c9f8a42)) (q (w 0x139c5e984df0ec2 0x2f4e1de89b70282 0x32863f584691165 0x5ac03d8097089a) (w 0x325c56785189947 0x1d8464f81411946 0x2f4c3a38a090e72 0x19cc33884e71166))) (q (q (w 0x2b3e1de89b71306 0x306c4ce83e91935 0x2b3c4568a37193a 0x50464b837d116e) (w 0x2b3e45788b9136e 0x27dc4ce83e90799 0x16c41f983fb115a 0x15a4270874715c6)) (q (w 0x22dc45f88b90926 0x22c44c1867309ce 0x22ec07988af159e 0x1b2c24a88ac97a7) (w 0x22cc24985691566 0x22bc45f88b9079a 0x2f4c1d6841b0752 0xcac0ef82011176)))) (q (q (q (w 0x3400880dd064a 0x22c44c189b70ce6 0x2a0464c4495959e 0x2fd45db85b08d97) (w 0x139c45f88b90ad2 0x22ec36588ad07f6 0x30cc540c1df0402 0x1254081800b0076)) (q (w 0x260c4db8673116e 0x12564578acf1162 0xe401d8a8104a5 0x125409e80db10ae) (w 0x22c44c189b70ce6 0x12560b48acf115e 0x2a062af89e30a0d 0x2fd25dbc6691181))) (q (q (w 0x22e457ac3bd15ea 0x19cc273807b117e 0x22c445683fb115e 0x2fd25e9c8bb159e) (w 0x22fc587c493161e 0x2f4c0b581191172 0x19cc27388ad07f6 0x12544578acf1162)) (q (w 0x14ac5db4bd39176 0x22fc52986370a42 0xed401e8253063a 0x4e4365883510ae) (w 0x5ac08c813d0262 0x19cc2738bd30152 0x2b3c4588983136e 0x1212529c495115e))))) (q (q (q (q (w 0xfa421880c50c06 0x2a9464c845f0b6e 0x4f409c8857007a 0x2a40b58ad504a6) (w 0x2d645874bb78402 0x30cc08c88b9154a 0x2c3e10088b70146 0x2f4e09e813910ad)) (q (w 0x22e45528b5915e9 0x10d420b4af589ce 0x2bd25acc5bd0b6e 0x2c3c5e9816b00f6) (w 0x19cc2738bb7115a 0x12544578acf1162 0x26dc4c18a530402 0xa145344495917e))) (q (q (w 0x2b3e45b8c5494a7 0x116c22e843314f1 0x2bd601d810294f3 0x2b3a587c1d30371) (w 0xc8a5dbc34f069a 0x182a60dc32701c2 0x25c62d4c338452 0x2c2a62ac88913a6)) (q (w 0x6841294c5b8cf2 0x2f3e4c98bce993b 0xbba64fca150a31 0x27343c44ca39602) (w 0x1acc30c49cd88ea 0x329e16982b4994b 0x8f2654c5bf0bf5 0x1b8c11f4cab941e)))) (q (q (q (w 0x32b659089448dc7 0xdb2657c4310905 0x280c1c4436d859e 0x32ce06e81829963) (w 0x147c28d84bf1851 0x32d614181749853 0x8321f0c3e11851 0x1ba463f81b90326)) (q (w 0x32e610a8aae996f 0x94a65dc1ff17dd 0x31fa65ec18102fe 0xbec6584cbf80d2) (w 0x33060f4893e9963 0x22ca661c33313b1 0x11f43fc4cc595ba 0x331e130825f1282))) (q (q (w 0xad2660ccc11199 0x3326193832b069a 0x16d254fca9f0621 0x16ba61ec5bd187a) (w 0x29541784ccb8966 0x117c1f0845a94ab 0x333620785bc87c3 0x333e0d781a5155d)) (q (w 0x159643387a50ac9 0x19a4333843d0a8d 0x334e153861c99a3 0x8ec17881df1515) (w 0x1b4e369868c9517 0x187266ac4390909 0x283c11d4cd78312 0x336e15382e899b3))))))) (q (q (q (q (q (w 0x8ea5bcc26116f1 0x15cc5574997932e 0x198460a4cdd873a 0x338611685e899bf) (w 0x25a254fca9f0481 0x129c28f4ce388ea 0x4ec06f816a99cb 0x4cc2a0851a99cf)) (q (w 0x2f965f2832499d3 0x2d9c25384bf0a35 0x33ae25f84a696cf 0x279a676c1ad1279) (w 0x2e8c64f49e78792 0xf325d1c3a90a72 0x15a42d64cef88f2 0x15a44984cf183d2))) (q (q (w 0xf961f283cc99e7 0x2aba67ac3e30799 0x54a557c06d00de 0x186a67bc11d01d2) (w 0x16743034cf98ad2 0x16dc21a85bc99f7 0x33fe1de844c99fb 0x9021e5c3cb007d)) (q (w 0x28d445446df8dbe 0x119c63549839306 0x6b45064a358cfa 0x31ae3b588e2941b) (w 0x210a676cced1165 0x14d42af4d01868a 0x34162eb85b69a07 0x26122fac6770be9)))) (q (q (q (w 0x50419349858cfa 0x16dc67083269a0f 0x1ac433a4ce199fa 0x142a684c3350d63) (w 0x19cc338852916a6 0x7bc34886d696a7 0x201414088f083df 0x4c00787228daf)) (q (w 0x9dc0074d0b92aa 0x9dc3e04d0d84f6 0x3c42d4d0f84f6 0x216a688c8d10026) (w 0x22c2689c85706ea 0x92a68ac8cb06ea 0x4c007818102fe 0x92c02f8bae9a2f))) (q (q (w 0x124c5944baf849e 0x344600a8d109a33 0x1484295866b1181 0x347609e83269a37) (w 0x345a68fcc1b175d 0x347c1934d17802a 0x12a2690c1f51a3f 0x144628884a9897e)) (q (w 0xfec43387330895 0x5442f473388d6 0x7d40ff800f1a47 0x4c6914d2591d2) (w 0x1cca691c8e9001e 0x217a399c6730ce2 0x10ec54a4d278146 0x2d4a54ac6090c1a))))) (q (q (q (q (w 0x642694c3fb08d2 0x349a695c09d0146 0x28c0c04d27813a 0x9e4125825103ee) (w 0x4e409e885e83ef 0x34be072851e9a5b 0x19c423483fb16c5 0xef44704b638ce6)) (q (w 0xb541914d3191d6 0x7540e7824a9a67 0x1c74137818c9a6b 0x34e61ac8b8e9a6f) (w 0x2d8a60fcc1f0cc9 0x176c2db4b638a52 0x2bbc1934d3b83f2 0xb346994aef83ea))) (q (q (w 0x11a423a89109a67 0x149c294884e9a7b 0x4f409c89ee9a7f 0x98c6244d41919a) (w 0x31a26a1c6730ce2 0x11a45264c698ce2 0x22a2526c6730ce2 0x26de4db88c306ea)) (q (w 0x1fac19d84b91399 0x22ec46088b3106a 0x12e63388375117a 0x35164668529106d) (w 0x112a6a3c5291069 0x174c3044d499492 0x28c0e781b89a97 0x282a6a6c24f0496)))) (q (q (q (w 0xfec2244d4f81f2 0x354e1fd844a9aa3 0x2752611cc230b61 0x8cc0518d2706e2) (w 0x2b3c1bc8b9293ab 0xc92693c307060a 0x32cc0b54d55856a 0x2dde6598b769aaf)) (q (w 0x22c26aaca991aa9 0x22ca6acc89506f2 0x24da6adc89706f2 0x34fe69f88410a6a) (w 0x22fa6aec2b50655 0x22826afc8a306f2 0x224a6b0c8bd06f2 0x35526b1c8af06f2))) (q (q (w 0x1a626b2c32501ba 0x228c27787458e8a 0x359e3398671101e 0x35626b2c1651ac9) (w 0x356c6b180fb1ace 0x18326b4c379101e 0x345bb84510c7a 0x5ac19280611aaa)) (q (w 0x35a40a08d070a3e 0x35940b883930162 0x1d845048bad090e 0x358c27786710abe) (w 0xde440789831ab6 0xd698ce6 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(58,914325292021031050),(88,9298239983174732726318),(105,95663820357678),(119,604181238061297200779339464850),(128,95),(151,86322065752118),(191,91819019944070),(192,94018043199622),(193,98416089710726),(194,124804368777350),(196,3416435),(198,14905419600110310195234),(199,92918531571846),(200,99515601338502),(207,194620672491619),(217,7261830577983853547571568783458310),(218,10847144907794660253702),(220,11275657350),(221,11678310534),(237,76171219020309195453202601),(245,1067478470241165512),(247,1338782648789837784812605715595270),(248,2150183021712667094620374800023562),(249,10994736881380184383498),(251,1085463729074913426),(259,837765199746654346),(260,1053944579064430763),(261,1053937981860438154),(262,1053944578930204810),(263,1053944579064422538),(269,25942769225122153660684405521167855167062856146970),(271,18112759891526742782501742838389424141),(313,316950432973853928303956033565),(314,2271877479334687806636249575604240),(318,3187019),(334,16616688732438838669006218255830958086),(342,2312442300355490579888528234397714),(344,103916332540050),(345,12483723443),(346,12081062034),(347,12483715218),(351,112443752373284640605765714),(353,1058448728715903115),(374,116009685147786),(391,11677671470),(417,1012672734756945604285477224482),(438,9298023808193931870364),(445,14351855154360691900462),(449,11806479192865622130736),(453,96218677174414),(466,14499591248083033849922),(480,100949106390483070995275783),(482,12027664488512367419398),(483,6775131975356348764950071230414920),(485,62267059155462897364172935),(495,127243279833567804797796360),(496,8412701699742960402574),(498,15637995654),(499,35063092006408789468790858),(508,91277847263391892178780174),(513,12175256455500821782538),(514,12175328513094859710474),(515,6775141880085588885621298107613254),(533,1058448728716075162),(535,128452353245149422426865676),(553,113812339654799),(580,2028466291749516060052333485178886),(586,119301374206006),(589,1085496717980950733),(590,2312442308819152052944432278290450),(591,31243321877580584061201579937868077580969868541986),(596,121510666330258),(601,2973999),(604,5111761502066994459110575989841979),(619,1067481768574460076),(620,1058466323049865370),(622,14351864145614343323654),(648,121510196109458),(667,2515266406971510306941989988876316),(673,1139536064882999453),(674,13466573562360965169186),(683,1085496717980852429),(690,2596457948433337603578768271212592),(693,34155733486843123370377230),(694,1917155),(695,2150183023526277184971203076702218),(716,1621353597059530792),(717,1621357445551554600),(721,131957033337000),(732,71032804635589902595661994),(742,14610325769466728251436),(743,2515288693821595292415957181939756),(744,13429788193594314162220),(753,1135039063399416012),(754,1080994218401956012),(755,316932297389292595607324934158),(756,1135039063399170220),(758,13023977838920633810992),(762,13577366650333306880080),(788,1675403390463148084),(789,1675407238955171892),(793,138554908508340),(799,104575551798932480008347677),(823,15532437764030356406310),(826,237503102304318),(833,8633918497494601515146),(834,120409074057386),(835,14499438098204019736582),(836,1630433364417462346),(837,14647012050793696149510),(838,14315123789751604543522),(839,113813010628742),(840,14942159955973048975366),(841,15089733908562725388294),(842,15089887040847405711394),(843,132506722107441),(844,103367400751576146292432918),(845,103367400751576146292432966),(846,2842939),(847,3547451),(848,1062978719844098255),(849,3350793),(853,3481873),(854,3514641),(855,3547409),(856,38689094494810157191938090),(857,3039591),(859,3514649),(860,3547417),(861,3186971),(863,3514653),(864,3547421),(865,14499591230488700059682),(866,14647165183078376472610),(867,14794739135668052885538),(868,14757683523982302036014),(869,70730204160225930346872970),(870,120960977100942),(871,3186983),(873,11031603344631304355874),(874,1085495618603483340),(875,797233348962942992),(876,1237131),(879,38689094494803009225408526),(881,2596428235151315378489095767769102),(882,2535541389237194631484443082580016),(883,98967590600790),(884,8633913992245169733770),(886,1139544860908855483),(889,3547447),(890,11548112178695171801122),(892,10335928343),(893,38689094494810157191938074),(897,139102986608828),(899,3187043),(900,3187015),(901,80273610948709),(903,120960977617083),(904,11843088944889862602766),(906,3547457),(907,14647165200672710262850),(908,2028448957264014187361744988487686),(909,3285353),(910,14942313105852063088706),(911,80273610948710),(912,15052993570294320398402),(913,80273610948722),(915,34760417784597621097512998),(916,1080944184179867760),(917,702641815480746012),(918,1080959577744744497),(920,1053922586415644778),(921,2535581007247460636867287574519822),(924,3481935),(925,3514703),(926,132505111437488),(927,1067481768373346442),(928,2810177),(930,2596433184796368979650289248952342),(932,3514711),(936,3383643),(937,2842935),(940,3514715),(942,1630361895557636173),(943,986391684433043503),(948,114852675792881974466011165),(949,563003285842886718),(951,8377150211930636942867534420050007),(952,1085492868750647503),(953,1080943079768596527),(954,3449191),(955,47283362537527),(960,109412615340170),(963,11437733460926311882774),(964,114852675792884724251983932),(966,134702725243050),(971,2271899778577775247328590166507564),(973,826976288808761382545797021775),(975,13355960682153647882282),(976,3481969),(977,2170472871651972895427733620392015),(978,3023201),(980,864726316787097651),(981,113810661916807),(982,986404330495197326),(990,102266258841646),(991,94905288935628472513347613),(992,8412526043962317013138),(993,96718788228421268221132829),(995,14056995498251604688984),(996,38689094494810157191872538),(1001,4722789856972907184176),(1002,3383667),(1003,38690238436163497690366014),(1004,230906032537662),(1005,233105055793214),(1006,2596433186609757704566984049025086),(1007,190773858123838),(1011,316944992291134308760995618878),(1030,80273610948632),(1048,1085489020191482032),(1064,436900297252978704),(1065,783706608773414958),(1067,80273610948662),(1069,837749804301860922),(1071,864771402066083904),(1073,927821796849270862),(1075,111225898334040836727767088),(1077,981864992377716826),(1079,7084252354570109820987),(1081,1053937981860438171),(1083,1053958323832209555),(1085,176480206962750),(1087,316950433158366405036788400176),(1089,986402681496641736),(1091,1135006073687965820),(1094,1139544858761240749),(1095,53332287078425),(1100,6510288950),(1196,284744949599716521441556217878),(1207,783705507583754289),(1208,13429788191944845393964),(1209,864786795631353905),(1210,100949475365906288218857546),(1211,125359158403281),(1212,113813011112078),(1213,3383655),(1214,2548015),(1215,316950432973853928303419154461),(1216,3383599),(1217,12886327359),(1218,13577312604388730871887),(1219,227057741840446),(1220,4722803383716721328190),(1221,4722803383716452892734),(1222,3383611),(1223,2892091),(1224,1080943082252017745),(1225,3481959),(1226,1914086473058533414),(1227,11843088944889862635558),(1228,1058466873409683663),(1229,1026940026280878283),(1230,8412692695292820635790),(1231,7505387898412236316570225952514146),(1232,38689795678274732618809406),(1233,1058448728514674830),(1234,91277699689437103546294314),(1235,103366643630123),(1236,96718788444595699803684911),(1237,8855419025868775497821),(1238,235304079048766),(1239,232760536037201907819716591638),(1240,8855139778499468304443),(1241,12987016787982040104977),(1242,113811266068646),(1243,12886425663),(1244,1026942225639629000),(1245,91277847263391892245962766),(1246,3023207),(1247,8707921645472109117579),(1248,139104596893867),(1249,2629947),(1250,1139543212648366288),(1251,7490080713748104462364),(1252,1139543212648317130),(1253,851266649557827642),(1254,2596457948433337603578768271048721),(1255,96216864702542),(1256,80273610948694),(1257,78620316319790),(1258,864787345521631295),(1259,1053944579265749130),(1260,11806492703664571375664),(1261,3514721),(1262,2892097),(1263,2744623),(1264,3449143),(1265,2892123),(1266,3416379),(1267,1085481323139809415),(1268,105565599572026),(1269,138547122929729),(1270,119859653386330),(1271,80273610948704),(1272,2028448957264014187371642338213922),(1273,3481903),(1274,3039535),(1275,114363102478511),(1276,78621524475950),(1277,139102986403949),(1278,120410617782426),(1279,3383607),(1280,2629943),(1281,11843088949288445984790),(1282,16980418780),(1283,3449175),(1284,3383639),(1285,3122240455364105195389349438561857214248787978),(1286,316943783365179566349508534286),(1287,3547439),(1288,12654745684133082873870),(1289,2810191),(1290,1139536064883155144),(1291,2892119),(1292,106115490054193),(1293,3416445),(1294,113811198787734),(1295,7121294490094010843182),(1296,1139516821147631770),(1297,113811266068650),(1298,14315123807345938333762),(1299,16980418748),(1300,13023977812529536008240),(1301,120409073827982),(1302,153521189446297461233054695446),(1303,102814740168794),(1304,96217603424395),(1305,102816082477195),(1306,34156139369260889318031439),(1307,105562713473087),(1308,869297544769151147),(1309,1062978718233223343),(1310,12885688383),(1311,1085473625686343855),(1312,2580791),(1313,18136064257745605194104854),(1314,316932297389292595607324901390),(1315,12987084341976316436560),(1316,3383631),(1317,2892111),(1318,29319698108434588064948238),(1319,3416411),(1320,2842967),(1321,1085486820698218641),(1322,153521189446297461232786128910),(1323,990912328639307915),(1324,119853613244499),(1325,1134992872366907451),(1326,837755299443515453),(1327,981890277722185792),(1328,936862535571275915),(1329,1053905541636317280),(1330,842269899086741643),(1331,932347939015483531),(1332,132505715417264),(1333,8855414550312466382990),(1334,1135026963334561885),(1335,1139543212648317098),(1336,131955691233424),(1337,3383659),(1338,6936669389285767962675),(1339,96718788228421268019732497),(1340,68916926156312123912347790),(1341,8633945522390900760714),(1342,3449203),(1343,3039547),(1344,316941969976585272188461531210),(1345,316946806196440112715184603178),(1346,13208332681418425950255),(1347,132506721845357),(1348,8634062630277010899082),(1349,51513710587401913503921931202173648918),(1350,7084382987553988771984),(1351,119852807610407),(1352,1053947873639292992),(1353,10335928459),(1354,9298244509318241452204),(1355,76171219020335036056862892),(1356,102816753819802),(1357,3121521),(1358,2744635),(1359,153522700935622380045549748238),(1360,113808983547975),(1361,129204361674891),(1362,227),(1363,15200693613227263098936),(1364,1914089222441615402),(1365,1135028616293875868),(1366,869297544030929050),(1367,16616688715103144019930474951534026758),(1368,2170465435547780508135207559380998),(1369,113813011087535),(1370,139104060383445),(1371,5771591696),(1372,1860046026913169450),(1373,114852675792886373586575389),(1374,936862532081139847),(1375,14698537099),(1376,981870486445580315),(1377,6272586602632224104499),(1378,129207784136843),(1379,1666466560019808306),(1380,1058466322848465038),(1381,8892393606303452627088),(1382,129207784038539),(1383,98967590600758),(1384,896313094615187591),(1385,9335115470669551730844),(1386,1058448728581857422),(1387,139102985822269),(1388,1139544862318485724),(1389,13651108582383788974135),(1390,52780920676407),(1391,9335079442422691348680),(1392,990912328639144083),(1393,3481963),(1394,117269494144196338226946082),(1395,1418692713071067178),(1396,14161207430),(1397,139104060407989),(1398,130303873360014),(1399,842269349196808334),(1400,1139531663749259406),(1401,96218677321870),(1402,13355901074),(1403,8633913992245169840270),(1404,138551351058529),(1405,94904919870141509616984090),(1406,267427389981714209783853473818),(1407,3416427),(1408,2974007),(1409,96718788228421268221108249),(1410,1139539913039519898),(1411,16443400338),(1412,1058466322915647686),(1413,4722803383716721393726),(1414,38689094629935189986885658),(1415,15637733510),(1416,4612122917624525439038),(1417,2028466290842674116885172300431366),(1418,8634067138824709456076),(1419,11806479192865823457309),(1420,120409141239986),(1421,8634058125577939419334),(1422,1085497268139204777),(1423,38689205292383034577305622),(1424,13356005721448725102666),(1425,38689205292379186219532358),(1426,12765709902292852490266),(1427,114363102093451),(1428,38689205310399632647012378),(1429,1139539913509396685),(1430,1139539913509298381),(1431,111225898279994892151955529),(1432,59488064575352934710003715779228131426),(1433,95663350464535),(1434,228707009282110),(1435,38690238350587407786033181),(1436,132506990485703),(1437,316941969902780279295553617942),(1438,113809789468811),(1439,12802319643320634392602),(1440,38689094494809606832078874),(1441,38689094494807957900247062),(1442,114363102478471),(1443,122105197422654854925770786),(1444,9335151511563212128460),(1445,932356183876026503),(1446,2596388618048186536256527420284953),(1447,1085473625686343849),(1448,114363102478536),(1449,29319808793404828972982298),(1450,986383986308145207),(1451,316941969976585270539126980630),(1452,8670987648019868237962),(1453,13614273655877214765148),(1454,129206576603341),(1455,103366643826845),(1456,891425031278863905493223014470),(1457,264948488215860274008162443278),(1458,1139544862318362829),(1459,8080583734224185606283),(1460,8707921672962785788108),(1461,106115221553213),(1462,869297544366366874),(1463,106115422896285),(1464,132506990280809),(1465,4722789856972907151408),(1466,851278747542053002),(1467,62266284428242797739458694),(1468,792320314938127972791719682073),(1469,1053937981860438159),(1470,810743601982406702),(1471,8043618171440365387911),(1472,38689094629935189450014746),(1473,1139540462862344379),(1474,106114683740217),(1475,12175256455500821782571),(1476,3039567),(1477,1508769654561849426),(1478,120410617757883),(1479,103366643843242),(1480,17780534069267299817583672046115242063),(1481,869296444586426414),(1482,4722789856972907184184),(1483,132505111232621),(1484,70730204164734479723225288),(1485,8634058125577939419336),(1486,517286693199637728055689100903967705489437),(1487,2596428236361126785952045410631750),(1488,129207784521837),(1489,9335079442422892560538),(1490,1139544860908806301),(1491,9298240006267967611082),(1492,76171182131347190535807180),(1493,106115489988665),(1494,103366736668787293322403865),(1495,792729753094414482),(1496,13318999627365622546498),(1497,13318846477486608433158),(1498,76473450479738995181469900),(1499,869298644482064438),(1500,2332744531810993868252225357930575),(1501,120960977551547),(1502,121509995208909),(1503,20771479616325677961960456857401491490),(1504,911162559152462534475478999119),(1505,15839617226),(1506,76473413581748347780825288),(1507,9335115476168116633800),(1508,1085496718383251629),(1509,38690238337060664240463920),(1510,1139545411738632373),(1511,128457260727661745998151750),(1512,1062978719844114637),(1513,102814740168758),(1514,132506990485680),(1515,1085495067505336465),(1516,76473450488742895968469198),(1517,12322848430735546228806),(1518,67963555842068352477073370509482319890),(1519,120960977182803),(1520,38689795628729638756933694),(1521,13318999609771288756258),(1522,76473192009122789901680778),(1523,1139516821147566234),(1524,132506990739537),(1525,12685041810),(1526,842271548018737298),(1527,102815746965650),(1528,76473450403172853042766025),(1529,120960977633482),(1530,846785747288966696202599587919),(1531,1053958875198742702),(1532,70729097265498520244568235),(1533,1058452027854921882),(1534,1666447868389384242),(1535,70730278001249820706291850),(1536,8634067138824843673804),(1537,96718788498638895332155448),(1538,3724368744495445259213762556098501381221564482),(1539,11806749443478283337788),(1540,93694961032856553415557145),(1541,1026942225773822109),(1542,11806492736650255753264),(1543,139102986395829),(1544,2028384577127457100133599765872650),(1545,38689906390261073732845630),(1546,138554908508349),(1547,1139540462862180509),(1548,3039575),(1549,103366643761299),(1550,316941969976585272188461465626),(1551,139104597278893),(1552,130306826453197),(1553,1589829498911146026),(1554,14564303048),(1555,1777869),(1556,8412701700842472407194),(1557,1085497268139303115),(1558,1139544862318100653),(1559,869297544769175725),(1560,102816485294234),(1561,1085497266528559277),(1562,119310971953354),(1563,1058466323519676623),(1564,120960977592525),(1565,8670996651920655474888),(1566,8670987639222433071242),(1567,2150183031385254387290908018622474),(1568,13761568335255637671942),(1569,1139544861915447469),(1570,113813010046991),(1571,106390195001530327535157265),(1572,316946806196395084416431816721),(1573,8412701696994047139994),(1574,13651153627726985224245),(1575,936862535503929483),(1576,76473192157758620974850220),(1577,990912328840200339),(1578,644068078464188462),(1579,995415378108162204),(1580,123616834470152191827386402),(1581,4612122919274464084030),(1582,289712427268365160154757873716),(1583,517250467903342506548398626695164291776578),(1584,9298244509318241714379),(1585,76171219020332837369405644),(1586,9335137998015148269772),(1587,1085473624813813926),(1588,29319808829438024038457370),(1589,65893541281724880130670654),(1590,13355924648406880313355),(1591,114363102445713),(1592,114363102011463),(1593,84628054112583101765001223),(1594,12987084340326780502070),(1595,1085463728873414798),(1596,139102986404021),(1597,1058449279075868826),(1598,1139540463734980825),(1599,96218677100678),(1600,139104060408025),(1601,1139544860908757171),(1602,896312544523829383),(1603,9335151512112900833489),(1604,2974031),(1605,72846340947973834312122568),(1606,9335137989768072790221),(1607,579424855274829802577182949576),(1608,14228807859),(1609,120960977551507),(1610,1085463728604979342),(1611,120411087610010),(1612,114363102445743),(1613,13423403159),(1614,96218677100583),(1615,9335079442422691332250),(1616,79170273665078),(1617,13392615451480048320534),(1618,1616856045618741330),(1619,16443138194),(1620,13577871061738244931632),(1621,15975159617400802197518),(1622,109417084343102678267330634),(1623,941365585442832528),(1624,316932297389270077608583962646),(1625,98416425255046),(1626,1085464828720677008),(1627,8633913992243559088262),(1628,16616688737389691836617105506075492358),(1629,842269347921674379),(1630,788210208669253766),(1631,914326941154238598),(1632,1053944573828915243),(1633,11806492703664504176669),(1634,6442983481),(1635,7711671320714378879023),(1636,869297543829471378),(1637,1364650067902414890),(1638,1058470171944542378),(1639,17115838850114959986196219847254360074),(1640,9335151499467107565724),(1641,13651113095329265180727),(1642,1080985420631179408),(1643,1878064824006098994),(1644,15975159617400802197542),(1645,93695994050526330485137446),(1646,245127845437653925773738852358),(1647,134705007198397),(1648,76171182131347188388020378),(1649,1080926589241925649),(1650,986404880183935122),(1651,120410684416142),(1652,139102919409821),(1653,14832787602),(1654,6442836007),(1655,1085482423054557318),(1656,109412029912708484048576559),(1657,8634058074443668545626),(1658,14564253830),(1659,85837127803408787347546131),(1660,13651113095330943262770),(1661,132506990543049),(1662,129207784546474),(1663,100949106390486919353589774),(1664,702630267789516861),(1665,106390195055573523063570461),(1666,1085496717980573866),(1667,120409141239978),(1668,316950432457200961457880449066),(1669,810742502202163314),(1670,8412584591307564245127),(1671,68915892971992665942253714),(1672,8412553066109837049914),(1673,837749804301860927),(1674,119859250413631),(1675,8412526042313250930856),(1676,316947410253454002462005059610),(1677,8707709930654252056605),(1678,103366643761291),(1679,846779546095444138),(1680,846779546095444141),(1681,864790096045736000),(1682,58035339234529919429312576),(1683,869296444586426431),(1684,264948488215860274008162517009),(1685,99517547561103),(1686,864793943195304000),(1687,986399381082292371),(1688,105558418448448),(1689,102816753819818),(1690,101716571013289),(1691,153824246902122092289668271055942927532049),(1692,1139513522142945450),(1693,1139539913509036205),(1694,1080977166776803345),(1695,1135026963334570077),(1696,85221144526906),(1697,34156139337730742043402257),(1698,837755298839748666),(1699,702614874425614390),(1700,15237433987234829778958),(1701,1139543212648366256),(1702,101716638163114),(1703,25577393810342749760629556947743772732714110763015),(1704,100949253964441708053258310),(1705,100949253964441708053258254),(1706,846779546699251858),(1707,806229005225246854),(1708,119858445107263),(1709,11677728831),(1710,842272097774551186),(1711,11677876287),(1712,131953073193023),(1713,11677646911),(1714,103366643884183),(1715,430832453517048775384014110742),(1716,623978606213269091282491793463)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526951,get4 s2526951 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526951 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82c6b5c6391381 0x1840068b77081e 0x147c0b583251aaa 0x359c6ac81411a0e) (w 0x121c07d8d6502e2 0x157c3b08a09175a 0x356c6b184ef0ce2 0x19cc1bc880f1306)) (q (w 0x3945834d679ad2 0x146433483251ad3 0x14d46ac88a50282 0x20cc6b385210a52) (w 0x260c6ad816f06f2 0x14646b486689acf 0x356446081410ebe 0x222429085290a6a))) (q (q (w 0x35b62b488b89ad3 0x103c1f988bb0b62 0x3945bb88bf0a3e 0x29cc0b88d55001a) (w 0x20d46b4855f0ec2 0x2044277867102de 0x19cc4c18d5b1ace 0xc9c03081df064a)) (q (w 0x35966b2816b1ac6 0x15a445d8bfb1a4d 0x22fc249861f1172 0x35a42af87610faa) (w 0x13bc338816f106a 0x260c6ad8d671022 0x358c192829b0ce6 0x2d5a6b2cd651ab2)))) (q (q (q (w 0x1faa6b3c6730ce2 0x12226b4c7e906f2 0x1792244c3fd07ea 0xabc1904d6f887a) (w 0x35ce0e782509ae3 0x2d6e433862116b5 0x2b3a6bac20116b1 0x16f26bbcd2306e2)) (q (w 0x11ac5414d798402 0x2c7a541c67107f6 0xdc43f74d7b81f6 0xdc445f4d7d8fd6) (w 0x34fc5364d7f91e2 0x199c6b7866894db 0x360657f8b209adf 0x360e019803904a1))) (q (q (w 0x150c21c8a150a8d 0xeb42414d858996 0x36260ea86089b0f 0x15826c5c3bd16c1) (w 0x1841064d8d88ce 0x64c69a8d8f84a2 0xe526c8c1d5039e 0x740234d9386a6)) (q (w 0x2e42b1844d07b6 0x2f3456c401d88d2 0x361433543db8ba6 0xd5c3334bcd8cce) (w 0x29f430f4d858c5e 0x365e23089889b2b 0x199a6ccc3071b25 0xfec2854d9b8ba6))))) (q (q (q (q (w 0x367e24083b29b3b 0x161a6d0c1370a31 0x17044d04ca5994a 0x40437249a18cee) (w 0x368e0f485ac8dcb 0x116a6d2c9df047d 0x27ac4724da7881e 0xbec5b949eb95f2)) (q (w 0x26543ed4af98d02 0x124c4d749958ad2 0xddc0918b8096e7 0x204444788b29703) (w 0x187a6d5c3751b53 0x5fa359c5870d66 0x259a6d6c13b027e 0x13bc4814daf87f6))) (q (q (w 0x13bc4134db19032 0x13bc4a14db3927e 0xd841ca4db59056 0x1841254db784ee) (w 0x26fe10189be9b73 0x187a6dccdb904a1 0x306624986991832 0x36ee0ec81d304a1)) (q (w 0x36f61d3841b12f1 0x4044138db31699 0xd7c6284b4d927e 0x2bc4106800f049e) (w 0x2a52628c6e9036e 0x26e422b4dbf8b3e 0x161411f4dc192ee 0x17f41bc8b4d12b6)))) (q (q (q (w 0x227c45d847504c6 0x1e840b880a91002 0x157c3b68767141e 0x24fc08089630cfa) (w 0xa9c52a458580f6 0x23540d6837901f6 0x2f9c4ad88bb12ca 0xa24141820b113e)) (q (w 0x15242c2860d04aa 0x139c413852102de 0x267403d841107da 0xe9c58d8513098a) (w 0x25344bb84571b82 0x269c46a45859242 0x1cb41b98c0d047a 0x1ec0548099113e))) (q (q (w 0x5842a0896718c6 0x1db438a8a0f08a6 0x161447686810abe 0x24fc08084e70a42) (w 0x2c6c28984c5133a 0x25dc22b8dc1074e 0x2745324453929a 0x269e1de8b1e8b0b)) (q (w 0x29560bf813902d5 0x295652a813d02d5 0xc9419381ff1965 0x22bc1b888e094cb) (w 0x148428c8a6c969b 0x27ee4fd85fa9b83 0x370e45e84671159 0x106a6e2c05d00ed)))))) (q (q (q (q (q (w 0x135a6e3c6d9184e 0x132c66f44d78456 0x38e071851099bf 0x125203ac05d00e9) (w 0xf40dc449586e2 0x303633d8c0c8a23 0x1f02433c67710cd 0x11e467d47c1802a)) (q (w 0x1e2633b87889b93 0x260a34cc5510d31 0x154c3cd49d593aa 0x2fd62a98bf48f37) (w 0x2c25f8c3e917e1 0xdbc58140b18202 0x28d62a78a349607 0x363266ec17d19b9))) (q (q (w 0x1a041c24d8d8cfa 0x12761cd849c9b97 0x2f0262ec57918b9 0xe6461f4bc18cfa) (w 0x1f762a987dc987f 0x7ba53cc4c514f1 0xdc45bc41ef82f2 0x2e8e1d88ba296f3)) (q (w 0x220a6dfc1931b7d 0x15dc5df4883874e 0x312633e8c48977f 0x179a4d7c551135d) (w 0xdbc5e545e786e6 0x32c61b88cb09797 0x333a1b7c36f1a11 0x19f44e64ccf82ee)))) (q (q (q (w 0x159633b8564939b 0x2e4257cc37115f1 0x153c00e4b918aaa 0x2cbe33e8b2e803b) (w 0x1a6a5d6c54d1759 0x153c6c6469b8aa2 0x29e64bb8a788a9f 0x2de265dc0111975)) (q (w 0x154c3f34b798cfe 0x25fe33c897e8fcf 0x1b2a3d1c5550f45 0x19ec5e54d098152) (w 0xdbe33d836e9797 0x2ee25b9c55116e5 0x15443b74bb98aaa 0x363619987d28edf))) (q (q (w 0x106a6e6c2270bc9 0x34426e7c0670a26 0x19c463a4d1191a2 0x31d61ba8dab0ce6) (w 0x124c6344dd18ec2 0x20c1df844c9ba7 0x124c45f43bf8ce6 0x375e03d86f89bab)) (q (w 0x37663388a4d163e 0x22e26edc5210a31 0x37666ec8ddd877a 0x36ac3398ddd09bd) (w 0x377e1ba8dd11412 0x16d413785d31179 0x2304552868d0176 0x25fc1638339020a))))) (q (q (q (q (w 0x108c212815502a2 0x22d42d2840717b6 0x22cc0b887eb1022 0x1b04357816f106a) (w 0xc244db8c750eda 0x1cbc22483f309fa 0x21546e88a4917ba 0x41633983751156)) (q (w 0x45c0e081c90b15 0x1bc05783370d1a 0x14bc076815102a6 0x41445d83f7144a) (w 0x2c7c224807f09ba 0x46445c83bd149a 0x22ac6d586730ce2 0x20444bd88b510aa))) (q (q (w 0x1ae40b788351166 0xefc63a876d0d82 0x29244db81710fd6 0x37641ba83091ba2) (w 0x5c43f588b31b56 0x1be1848375136e 0x377c0378497117d 0x1224285406f86ea)) (q (w 0x22c429481231652 0x36ac339867100de 0x22cc3a888b510aa 0x1fac1df816f106a) (w 0xdd418489b702e2 0x22fa037cdd11492 0xedc6e88a090d36 0x2be1ba8dab00de)))) (q (q (q (w 0x22e42ca85690365 0x1b44057849f080e 0x3dc5ee86870e5e 0x293458f83df00fe) (w 0xe7c1d08045076e 0x19cc33883bf00de 0x215445583771b56 0x37444bd8a091492)) (q (w 0x22cc0b887eb1022 0x26dc63a876506ea 0x1161ba88af0612 0x36ac33881231a31) (w 0x2be2b4858880df 0xf82082c00b16fd 0x36b465b8151881e 0x103c3cf88ba8367))) (q (q (w 0x6cc01e8ab307e6 0x22bc0378d15157e 0x22dc128824f03be 0x20d44598dd114e6) (w 0xc244e989b702de 0xddc4448045115a 0x6ce1ba88b9117e 0x1eac25c851318a1)) (q (w 0x6e42db8ab308ba 0x22dc6d582430a22 0x9ec4e9816f02e2 0xa0c45e85fb0b7e) (w 0x22b455f867104aa 0x31d43b387a1008a 0xdd44db83771112 0x1a8437442c78612))))))) (q (q (q (q (q (q (w 0x1bc68a8abf058e 0x22f42fd88af0b7e 0x2a940d982550506 0x5bc41a88b30ce2) (w 0x26dc63a87670f42 0x114456830913a6 0xdd445f83771112 0xf42078ab280df)) (q (w 0xb1a0d9cd13041a 0x2bc40d9824f154a 0x14d44608abf1112 0x14a468a86cd115a) (w 0x26dc459816f106a 0xdd41bb804513a6 0x6ce184806f0a42 0xa0c1c889fb1179))) (q (q (w 0x23040d9825104aa 0x274c03785210a6a 0x20d43b387a1008a 0x19c40b78c751166) (w 0xc241bb8889136e 0x11d4459404586ea 0xa0c3f588bd00df 0xb1e12881b38502)) (q (w 0x26da1cfc1710fd5 0xc241bb8889058e 0x3282163c04506ea 0xdd418489b702e2) (w 0xf458743a1808a 0x5c403787ea876f 0xedc4db860d117a 0x22b4022846108ba)))) (q (q (q (w 0xb1c18483750742 0x222418489b70366 0x1be022837506ee 0x1140378c551165) (w 0x9ca022c37506ee 0x201a037c6730ce2 0x20f20d9c91508d2 0x832139c7e308d2)) (q (w 0x16cc03482c7844e 0xdd605489f7049e 0xb1e1258db9058d 0x2aca1bbc3bd0b15) (w 0x18221d0c9f719de 0x25821dfc57d0afe 0xf321efc915077a 0x101e68483f79b7a))) (q (q (w 0x2eba212c0690d1d 0x19c44d3448980ca 0x55a25cc467093f 0x2ea059c1170166) (w 0x1a41034595955e 0x2e2350c5b70b6a 0xe3433346d18106 0x1cbe5f18598871b)) (q (w 0x30723b2c0a513cd 0x11ac483497b8a52 0x29c55e497f8ff2 0x12142078978934f) (w 0x16dc67e85e893a7 0x2dfe00a8cbc93f7 0x9dc13d8d0d0026 0x2c209868e983b))))) (q (q (q (q (w 0x31563d08ca898a3 0x246263ac41107c1 0x32864a189290d32 0x16c2654c3fb0a19) (w 0x19c44bd4cef87f6 0x80468f497b8ce6 0x1de21f80769a27 0x345a21fc09b018d)) (q (w 0xc9268ac34f069a 0x21cc19240db81b6 0x34662ef866a90e7 0x6126d5c4930c31) (w 0x15ec0078013002a 0x374613b8c2e9b5b 0x30426ecc4c10c65 0x1b1c3824ddf842a))) (q (q (w 0x37862c786448e0b 0x2b460538ad108bd 0x378e183827b0729 0x34be0a18d2f0649) (w 0x54c07480eb155d 0x1b40aa415382aa 0x36ec322406d80b2 0x19cc3388c4682ab)) (q (w 0x1e2454d88668ce7 0x311e62c87209537 0x16da24cc49909b9 0x2e426f2c9fb0456) (w 0xfcc28f4b918926 0x37a62438dda9bcf 0xc926f5c2a705d5 0x544064ded86ae)))) (q (q (q (w 0x208c00788230026 0x4c00787309bdf 0x306a6f8c94d002a 0x3c0c04df383ea) (w 0x3c4314df5802a 0x37de48580150026 0x182430685dd0905 0x24340d688ac9bf3)) (q (w 0x1ef63de80d29bf7 0x368a5c8c5691721 0x6b42b4823b0966 0x2b3c685871f03d2) (w 0x4c0078d111be2 0xadc078875f05ba 0x7a466589ba856f 0x16ac259823e9997))) (q (q (w 0x234c2b48dfd835a 0x1ec66588d9114e 0x147c0b5845307e6 0xb7406c80d51512) (w 0x36609d80110ebe 0x234c2b483791bf9 0x332a3afc8d9114e 0xfcc3af8ccb808a)) (q (w 0x5ac28f845300f6 0x36406e80e516ee 0x3400880150276 0x36626287bd056e) (w 0x82c008806919c9 0x151c06c8d070282 0x13141d983e30202 0x1804322866902de)))))) (q (q (q (q (q (w 0x15fc2df85d30bba 0x9545a78a3f0cce 0x3661ca82890526 0xade30d89f50475) (w 0x1c7c1538569035a 0x216c0f48045159e 0x6045378df10646 0x4c0078b7d1a16)) (q (w 0x18bc6d687c1002a 0x28fc06c86210b02 0xe541448255169e 0xbc426d861e81b3) (w 0x278453e84538b1a 0xc4437f86fd1326 0x319c5be81e9035a 0x1c7c5378df10ad2))) (q (q (w 0x36b4196817f0302 0xd8468882a7008a 0x19123afc35f06a6 0x16041d8857d09f6) (w 0xd7c00789f58756 0x4a5a7c0d906c2 0x1b9c685875f13ea 0x3641b0835f159e)) (q (w 0x27d400a4b4f969e 0x3641af8361169e 0x6ec0548cb693eb 0x352c6fc804b03ba) (w 0x29a40b88011001a 0xd4c304865f0c8a 0x27d414780d90b3e 0x5ac57a845e8097)))) (q (q (q (w 0x2d3e0c78147014a 0x2d3c005809f0d1d 0x11446e3816a969f 0x2d3e5a7841b00ce) (w 0x290a57ec04515f9 0x209c15381ad01f6 0x25944ad89211176 0x2ec42cd4cb795fa)) (q (w 0x162429983bb19cb 0x281c3ba815309c6 0x16ac3c8878b0d82 0x204c2b481ad01f6) (w 0x233446987ed1192 0x233c4628837114e 0x32dc46a88d910b2 0x4645d780190f7a))) (q (q (w 0x14641f9820d031e 0x12f45a7851714ae 0x191427384fb095a 0x18242df865f0cc6) (w 0x17ac306847708f2 0xd8c1b08353065a 0x4040258d4b037a 0x27d414780d90b3e)) (q (w 0x19145348df88097 0x13ee2b4892e82a7 0x295e48383fb1251 0x2d3e0228379114d) (w 0x12c0a9865f1639 0x27d42cf828f01b2 0x6b4651404b82e2 0x2e4c6938d111b46))))) (q (q (q (q (w 0x3ec63385690646 0x5fc38f81810ebe 0x2b3c6f78d0b0dce 0x1f0400a800f1be2) (w 0x16fc2e985df0026 0xc1c18282f30afe 0xe3430440d98096 0x12c31e863901b2)) (q (w 0x368c58082e88097 0xa9c1bc8569035a 0x54e1a9832281b3 0x166c21184b11761) (w 0x187c30d83d3038e 0x8ec2c4858d0b62 0x27cc2b481e901b2 0x6243778ae31326))) (q (q (w 0x6b415382e90dd6 0xd4c333438d86f2 0x6840ef824a8ebf 0x1a6450b855c93eb) (w 0x22ea580c0fb09de 0x21aa5c9c8a703d2 0x21ae39589ef0a52 0x4c00a800f13dd)) (q (w 0x319e0228cda9763 0x2c01a820d049d 0x22ec6a988ac9947 0x336e0098016996f) (w 0x1cda5d8c93b1761 0x3c38f4d1193c2 0x25264a48013002a 0x6b411d897d18cd)))) (q (q (q (w 0x233449f893d03d2 0x25f65a789431166 0x112a685c0151a15 0x19d24efc23d13be) (w 0x19dc3ed4cd999b2 0x19e44594d27808a 0x8ec0298cb89aa7 0x11437d4cb9847e)) (q (w 0x36b60ef823a8df7 0xbc26e3c261070d 0x18bc4f54def854a 0x334e2498cd29be3) (w 0x245c41f85410cd1 0x25cc4774df9924e 0x6b44ad47738ee6 0x25ce11f89bb1176))) (q (q (w 0x21fa63bc09718ed 0x142a6fec67708d6 0x6dc1284b3f967e 0x3806296871c9bff) (w 0x347a1a1c33f0685 0x14c0f94e03845a 0x14c4296872083e7 0x8ec0f9823e9c0b)) (q (w 0x38062988e0083e7 0x25c2012c0250369 0x17f42fb846d042e 0x85e2438618836b) (w 0x16b22e7c42d0b9d 0x149c2b0497195c6 0x38262078c929c0f 0xd443c48535107d)))))))) (q (q (q (q (q (q (q (w 0x2c9c4e84e0b865a 0x383e05386e89c1b 0x116a708c40f1689 0x38560488e138822) (w 0x349a2e6c6c50b99 0x2a1a362c5c112e2 0x11844fb4a878b1e 0xf46844d2787e6)) (q (w 0x385e1298c7f0016 0x3866079811902d5 0x1c3470dc101130d 0x11470fc3851c3b) (w 0x38863bb83350cf6 0x388e46488af11c2 0x169e32c85a70a15 0x381e33b84751c0d))) (q (q (w 0x246423a85351311 0x20fa712c6770202 0x1147128e2782de 0xa0c49182810fea) (w 0x182a714c8c91c46 0x248c481837586ea 0x2624712846108d2 0x1fd441f86790a6a)) (q (w 0x5c40b781011232 0x388c71488c9008a 0xb3c1668a3e9c47 0x365e6cb860c9c53) (w 0x2852623c46d188d 0xd45874e2b97aa 0x38be294863e9c5b 0x1a32718c4b10c55)))) (q (q (q (w 0x18845fe46cf8d9e 0x11470d4bfd8a32 0xbec1c2870d1c67 0x22bc46480451036) (w 0x40433a4e3591c2 0x38e634089189c6f 0xe2271ac8e11c6a 0x38f612a8e3b9c3a)) (q (w 0xbec71c8e3f808a 0x1642254e419036 0x77c4818b4108d2 0x944125807b0152) (w 0x319c34681a109ba 0x1cec07a80f904d6 0x26b45a18af90de6 0x40448c87f50cea))) (q (q (w 0x219448d88f502da 0x249415382fb008a 0x22bc40d8e411c87 0x38d419783311c72) (w 0x2bea720c8c911c2 0x38741c04afb808a 0x206c02288af05f6 0x2324720883f0666)) (q (w 0x2b0270ec8e104aa 0x2bec2b48119133e 0x29cc4c6891f124a 0x1b9c1ed89210faa) (w 0x19fc491827904fe 0x249c70e883f0666 0xbec1c0870d1c46 0xccc40d8045115e))))) (q (q (q (q (w 0x9544648e41107e 0x27d418847d591c2 0x263449282a718ce 0xbec1c2870d13fe) (w 0xccc45780451036 0x23844648e41107e 0x2ff433447d58faa 0x1f6408c8ac114fa)) (q (w 0x23824c6c0450df6 0x1f563ea89f59c72 0x249237dc2a70df5 0x15843b6869f15f6) (w 0x285408089191582 0x24743058bd508c2 0x25c12749ff8a42 0x9c418887f503be))) (q (q (w 0xa9c33a87d30d3e 0x2e52560c045124a 0x390a5cac2fb008a 0x4045ca832f0662) (w 0x206c17d8e3f1036 0x2e5647088af1192 0xb1c6518b0f1b2d 0x248c4ff85d30bbe)) (q (w 0x249c45780451582 0xccc3ea85211c46 0x24640808e1d1192 0x38e45ca883f11c2) (w 0xce434647d591c2 0x25e466a845a93ff 0x1b9c1af8c789583 0x2622587c27b04ee)))) (q (q (q (w 0x14a44c44b9588ea 0x6c41784bfd808a 0x46c34980f9123e 0x24941538afb023e) (w 0x13d427985330e42 0x262c4c489e513c2 0x246c47a8b350fb2 0x1fd423a804510ca)) (q (w 0xd8c41f81711036 0x12c491867d065a 0xcdc69b80ba98f3 0x13d42798533029e) (w 0x26244c681070d56 0x23d45a187db1316 0x19f402288651236 0x12c4918475107e))) (q (q (w 0x206c1088925054e 0xbcc18287f50dce 0xe540b88de302de 0x22bc080891918f2) (w 0x388c49387d5161e 0x168432240bb9192 0x5c45ca87f4829f 0x11408089190cfa)) (q (w 0x2ec290804b1246 0x232471189270faa 0x1aae1308bca8177 0x30f409f8acd07c1) (w 0xf4c2cd47d5881e 0x23224c6c5890b1a 0x238449388af1c42 0x29a421e83b2959b)))))) (q (q (q (q (q (w 0x149c32b4b0f8c16 0xc440f08796972b 0x13d4279846f0cb2 0x2c2c4c487c513ca) (w 0x16944c38b351c4a 0x404022891b11ea 0x31e648c85350cf2 0x1ac602281e90d61)) (q (w 0x1fd441f8c791035 0x1ac4490817102de 0xa9c08089190cf2 0xcec7134c79924a) (w 0x224c45788c918f2 0x2b3656689270176 0x187a63cc62d0ee1 0x67c66ac61b1c62))) (q (q (w 0x1a3434a87070f76 0x12dc25d8b28833f 0x1874310862b1bf2 0xc3400f8691019e) (w 0x8ec11f87bb03ce 0xbe41bf818d0d2a 0x24941538c6705e2 0x19d40c48a0f0de6)) (q (w 0x246c47a81ad166a 0x404323804510ca 0xcc419689190d02 0x38d448f8333065e) (w 0x224c45788c911c2 0x1fd2383cacd0176 0x1ec70c4b2982e2 0x8fc1318b289a6f)))) (q (q (q (w 0xa9c57d82f11a6e 0x279450786f3124a 0x1140d68b350cea 0x12c491867d115e) (w 0x37e650a86689b2f 0x4044648d97123d 0x1c1c56680bb1126 0x78411d4d979232)) (q (w 0x3866022821903c3 0x283c5a08d370481 0xf1269bc0450cea 0x119c23887930e12) (w 0x19f42c585fd036a 0x1bdc07a8302836b 0x6d42c986c71972 0xb040d6823f003e))) (q (q (w 0xbcc69b81e91432 0x1e7470c8c6705e2 0x261c50786f30eea 0x248c33e86750fb2) (w 0x6b449282a70096 0x114432891b11ea 0x2ec44988af1192 0x24640808acd0c8e)) (q (w 0x365c196870706fa 0x174c305401f923e 0x6d62628b0e8177 0xf164708777115d) (w 0x1b9a33ac2850c15 0x1d3c27b46f78b3e 0x8ac2dd44f7874a 0x178436a47078442))))) (q (q (q (q (w 0x367a2f0c60b0c1a 0x17862f086d588fe 0x199a384c1e90621 0x187a16bc2d705aa) (w 0x15142e8474f8ad2 0x261e21185d08a8b 0x3352381c5430e05 0x18bc6b74a198f76)) (q (w 0x2cd457f85b0959b 0x1e144c64b0f8ad2 0x2fc45cc4d378d2a 0x31ae63588f29b2f) (w 0x30fa6cfc1f51529 0x29c1284e1980b2 0x38865b889409c3b 0x68411c825101a5))) (q (q (w 0x36fa11cc25500f6 0x9ac1c44e238402 0x1c141a5426b85f2 0x1c161a2883c8697) (w 0x94a712c3bd1509 0x119c4014e31814e 0x250269ecd3d0fe6 0x13bc40a4e358cee)) (q (w 0x1fac17d87e09c73 0x167c148860c9c7f 0xbec416429188fa 0x390e0fe8d049c83) (w 0x37d2722c2610fa5 0x30ec2da4df58026 0x200c2e988009877 0x6b41de89949c8f)))) (q (q (q (w 0x21ce43983229c93 0x3462685c9551a15 0x16cc39f4d1986b2 0x2143f7473f80d2) (w 0xdcc42f4e4b91be 0x1e944c2485390a6 0x17b42a74e4d8a9e 0x149c3fb4e4f88ce)) (q (w 0xd144b54e51900e 0x27744d44e539096 0x369467f49dd8a9e 0x177463e4da5835a) (w 0x39565ea8cae98fb 0x2624527841f0a15 0x394a72bc525166a 0x336a729c3851352))) (q (q (w 0x1f0266dc00f002a 0x107c70c4e5985a6 0x101602c84049cb7 0x24fa722c67f1c89) (w 0x1a1c3524e5d94ae 0x1a2c35e81288d4b 0xdda35ec0d10253 0x124c5884377835a)) (q (w 0x243c2e089109cbf 0x29161b98a449cc3 0x1ca2731c5410cd5 0x3996009800f002a) (w 0x399e15384930c3d 0x27c26c6c6811b19 0x39a643e894f11fa 0x39ae304822d1529))))))) (q (q (q (q (q (q (w 0x1c9a736c1270d21 0x39b2393c3bd0ad2 0x176461d4e6d824a 0x1bd41814c3b8766) (w 0x1bd6243851c8607 0xc5a737c48b0e31 0x29fe338861f14fe 0x37d2738c5291071)) (q (w 0x39d60ec8e738442 0x258a73bc1ad015d 0x35ba73cc9670096 0x25aa73dc19906be) (w 0x258a73ec67d0cf2 0xa5a73fc8d703d2 0x2a7a740c1950332 0x2143fa4a9f83d2))) (q (q (w 0x3a163e287889d07 0x2572732c9511cc9 0x37d40a94e87877a 0x1ff63fe8cda9d13) (w 0x336e41e85351229 0x3a2e4b585351095 0x3a3641684ef124d 0x1962747c4ef1049)) (q (w 0x1a82748c9151cc2 0x2e8c6484e938ba6 0x4dc2a08da1064a 0x244c23488049d2b) (w 0x236c0f489669d2f 0x1d842348d489d33 0x22364468d6e9a93 0x232a621c3611885)))) (q (q (q (w 0x8ac14b4d459a8a 0x3a7623a88669d37 0x16f274fc569133d 0x2aac28f4ea18302) (w 0x2e9c5f94aab8a36 0x9ca5d3c3ad081a 0x248a0d9c1b30a6a 0x212a139c82909de)) (q (w 0x34f2751c7e308ea 0x2482752c46108ba 0x13bc4644ea79b66 0x13bc41f48c99026) (w 0x340554ea99012 0x373e2198dce9d57 0x1dca03bc22f00ed 0x114189422f8466))) (q (q (w 0xc5602283148627 0xc4218bc045062d 0x1143644311808a 0xdee022837a8d93) (w 0x26ea3b9c0450f7d 0x155467f47bf808a 0x33fe2a98d509377 0x36a6a8c54b1c5d)) (q (w 0x19fc4d440db81ba 0x2aee33c8aba9353 0x29da703c54b1c0d 0xdc41354a7786e6) (w 0x1b9602286e484d7 0x3042397c5750e5d 0x5e46ef4c1182f2 0x1e5e2bb87969bbf))))) (q (q (q (q (w 0x173259fc045167d 0x15dc2e745cd8aee 0x28361bc8a0c8b9f 0x2d022a2c5770a89) (w 0x1144b94b41808a 0x15362a68b0092e7 0x178214ec17b0539 0x1a044ee45e18336)) (q (w 0x1f2602287c893bb 0x39222a5c54b0e89 0xd6c74a45558aaa 0x2c060228b9c8e8b) (w 0x37aa598cda71661 0xdcc4d44b9d808a 0x2e5633c8b949353 0x1c222a9c5531b39))) (q (q (w 0x19f47274709808a 0x15462a88c189b3b 0x6d243fc67710fd 0xa2c2f041b5877e) (w 0x27761b989dc8bc3 0x36922aac3790aa9 0x126c5d34c1986f2 0x3696234844a974f)) (q (w 0x55a6f5c4691375 0xea46c34e2f81d6 0x12fc1d68bfe9b0f 0x23d25ffca89094e) (w 0x39261cb88ff0d36 0x393e3fb85290fc5 0x3a2274ac2271be9 0x8841054e898f82)))) (q (q (q (w 0x3abe2e0893e9d5b 0x2db2758c58f0c1d 0x15a42a84b6d826e 0x3ace2dd89648aa3) (w 0x3ad61a7834d1a15 0x138c34c83bd125d 0x11ae23589ba9d6f 0x3ae64238123125d)) (q (w 0x2df275dc16f06d5 0x2df63de834d069e 0x250275ec16f1095 0x26f42c64ebf92de) (w 0x16e02d8c10937b 0x1d7425d862513e1 0x27c619d87690caa 0x116a760c4751ca1))) (q (q (w 0x283c3df4ec3848a 0xcb40ef83109d8b 0x363e6c7824a9d8f 0x14a42a789e30aa5) (w 0x7d46fa4ec98246 0x149c3e38b949d97 0x4d609a8c4a8f8f 0x34925cac5290a95)) (q (w 0x5d2625c32b1bda 0x4c43954d25812e 0x265c1c3472b8272 0x4f409c8728932f) (w 0x121c2908b569d9b 0x153a5abc51f0a36 0x39c44714ecf8a52 0x3b462a085189ce3)))))) (q (q (q (q (q (w 0x23b44718ca911bd 0x3b4e1968c069953 0x21ee1b9887b14ed 0x3b560bd817d0c3d) (w 0x1d3a627c069189d 0x34940b5474f8926 0x29bc1118e929a4b 0x3b660b081749daf)) (q (w 0x2f9274fce9f11d9 0x198c7154edb8306 0x320e1698c829c57 0x28c65188a1d0831) (w 0x3a7e4758e9f11e1 0x115a76ecd3111bd 0x263c18a4edf8ee2 0x19c02f868e931f))) (q (q (w 0x230c67888f080bf 0xda2770c8ed11d6 0x15a46774ee385aa 0x238c47688df1dcb) (w 0x125c7374ee791e2 0x385623e8e149cdf 0x3ba62078c291611 0x270e66189c30629)) (q (w 0x330e2078aa51879 0x2d9a775c0a91979 0xc520a2c011028a 0x4ec6294b6783d2) (w 0x3bb6100829498a7 0x3bbe2be857f0c0d 0x1c464d482610e21 0x1912778c4110289)))) (q (q (q (w 0x46a745a38b46 0x353e005841a8003 0x106c22a8b271525 0x75c0244ef39636) (w 0x2872024c60d07e2 0x3ac0894ef581ba 0x7641108eec9def 0x3bb630585b70c0e)) (q (w 0x144277cceef18c5 0x3bee374820d0326 0x5aa77ec1ff18fd 0xb1c3054eff814a) (w 0x300e0228c02858f 0x1f7a5e5c1011795 0x3c062a987df8202 0x404091833b167d))) (q (q (w 0x2146a485609e07 0x1b7a6a4c10108d2 0x20c236fc101035a 0x10e621987070872) (w 0x2502418c1011311 0x119c49949899d5e 0x174c5ea4eaf920a 0x315e1d38c569e0b)) (q (w 0x3c1e33e868111dd 0x23ba585c1011615 0x1c1448a49b19362 0x371e1b98dc68e0b) (w 0x398448886770ca5 0x1ffc0d687ea9e13 0x14404186bc9e17 0x1d4422585070aa6))))) (q (q (q (q (w 0x11a42b087611492 0x37fa35ec10107f6 0x19e448a4dff84fe 0x119c4b14f0d920e) (w 0x404227844d07f6 0x3c464c489449e1f 0x602789c9db0a9d 0xcb468f4f1583fe)) (q (w 0x28ea78bc38504aa 0x20b221ec43d0866 0x9546d64a3b96f2 0x25740d688bc9b5b) (w 0x39f471a89449e33 0x39f62c78e4c9c6b 0xe223ecc1010fb1 0x386c3b04f179e2e))) (q (q (w 0x2c360808b0c9e37 0x137a78ec59f0c0d 0x4042b144df8202 0x157e080855e8ac7) (w 0x142a4d9c1011365 0x404284450b8202 0x141e08085068a13 0x15722b0c1010ac1)) (q (w 0x4042ad455d8202 0x138e08084e28ab7 0x1382272c10109c9 0x40428644e18202) (w 0x112e080844a8a1b 0x1122226c1010899 0x40422744498202 0x2d0e0808b42889f)))) (q (q (q (w 0x2cd25cfc101173d 0x4044d64b358202 0x1f6e08087da935b 0x2f721e3c101078d) (w 0x4045a04bdd8202 0x2c060808b009683 0x2f6a1e0c1010781 0x4046024bdb8202)) (q (w 0x34e08080d2980b 0x262a624c1011891 0x4041b7498b8202 0x2e060808b8086df) (w 0x268231fc1010c7d 0x4044ca49a18202 0x304e0808c12932b 0x32da57cc10115f1))) (q (q (w 0x4044ef4cb78202 0x1f5e08087d693bf 0x2cfa3dec1010f79 0x4046fe4b3f8202) (w 0x1b1608086c49bfb 0x1ac22d3c1010b4d 0x40443f46b18202 0x1aae08086aa90ff)) (q (w 0x2ff23e9c1010fa5 0x4045874bfd8202 0x316e0808c5a961f 0x283266cc10119b1) (w 0x40460c4a0d8202 0x8e608082389833 0x1f2272bc1011cad 0x4046c647c98202))))))))) (q (q (q (q (q (q (q (q (w 0x39160808e449b1b 0x3ada37dc1010df5 0x4046d24eb78202 0x340e0808d029b4b) (w 0x2cda5bec10116f9 0x40443d4b378202 0x32a60808ca890f7 0x2f823e3c1010f8d)) (q (w 0x4045ab4be18202 0x4060808a8096af 0x19e44b4804b12d9 0x3c7e4a18a818cfa) (w 0x23c4790c6811285 0x181a78fcf1f1e47 0x1d242714f258c76 0x3c0e2958f029e4f))) (q (q (w 0x3ec0d68a1109c5 0x48c59f4a118ce2 0x3cae1de84e49e53 0xae01b802b07e1) (w 0xde423833b11a5 0x3cb612780350371 0x28461de80851421 0xc5434ec69d0c7d)) (q (w 0xc1c1828d169e5f 0x92c716824e9e63 0xefc74a86089c5b 0x2e3a799c63d171e) (w 0x3cd66c98353060a 0x3cd41828a271d95 0x3b2e6c983531b32 0x158279ac1f50461)))) (q (q (q (w 0x13d43904a299452 0x24422e44f389e6 0x158421685fa8123 0x10b623687610f3a) (w 0x11b623185250ac1 0x30ca292c4750171 0x292c2b04c338bbe 0x1cbe0e4872e9e6f)) (q (w 0xb0a79cc4571225 0x286c59a42c3827a 0x122600884889e77 0x391279ec20115e5) (w 0xfbc0264e4586e6 0xfbe12a87d2809b 0x371a79fc1e91681 0x2be44154f41868a))) (q (q (w 0xfa41f18b089e87 0x278e4f1850a9e8b 0x5b441c852911c9 0x3d2671c88e49e8f) (w 0xc9c57f81df1dcd 0x1e6c1ad81310e6a 0x14a423488f31072 0x11446188e50a4e)) (q (w 0x3b9e27e85a50882 0x3b9e7738f470fdd 0x1d545038f4909bd 0xef41fd8ee70a0e) (w 0x3d1e71c8dd29dcf 0x13827a4c0fb1151 0x37c5444f4b9412 0x124c7734f4d8286))))) (q (q (q (q (w 0x3b9c6ba88ec9e9f 0x11446184fd0926 0x80463f4ee791be 0x230c4758ee7080e) (w 0x3d464718983008a 0x195c23d8a1511e5 0x16c41da86111932 0x28245398a1b09c6)) (q (w 0x157c6b387610ec6 0x23c4472817509de 0x148440a867111d2 0x23b47a6832d02c2) (w 0xc941f981df0402 0x3cc570851f0656 0x37c06e81390022 0x3d4e02288c31306))) (q (q (w 0x34478856d1ea1 0x260c09c842b0022 0x23922b6c0451186 0x3d4c2b64f518a4e) (w 0x23aa2b6c0dd02d2 0x238c47888ed1e9e 0x217c01d8d0911be 0x3d4e36c89830ada)) (q (w 0x143c60589e71511 0xd5419282d102c6 0x230c474800f0532 0x272a168c075008a) (w 0x23bc1928c490b82 0xb440ca827f056a 0x27545778d8304aa 0x59465d885f11da)))) (q (q (q (w 0x1fbc4c180451186 0x129a168c8e502ea 0x32645448419075a 0x2d5c6c182d1018a) (w 0x3cc33888e509de 0x32ec42f88150076 0x11446181651ea6 0x10aa168c56d1306)) (q (w 0x5941688c7b17d6 0x15b402288c31306 0x1d0c527850685a3 0x340c50b84e28adb) (w 0x16b24e5c67109de 0x1704605c46b1912 0x348c1aa8d249ea7 0x23cc7a988ef1b7e))) (q (q (w 0x25c3f78a3700f6 0x5ac4c188f10ad2 0x230c47682d10282 0x10d43044f53808a) (w 0x38ac2cf8bbb1802 0x187c172858c9eab 0x1cd439b81890eea 0x312c7aa88ef08d6)) (q (w 0x128447885691ea6 0x9144768a89090e 0xc9421581df03ea 0x22a403d88e90656) (w 0x1fbc50e809d13aa 0x34c44758983012e 0x230c0a0816b146e 0xdb2172c2d1008a)))))) (q (q (q (q (q (w 0x16dc0b0822d0cc6 0x2b84544820118f6 0x275417280e5154a 0x260c50e816b013a) (w 0x114461814105a2 0x15845258da485cb 0x2756338836d88d2 0x2fd2172c2e511c5)) (q (w 0x2a8a509c9bb1426 0x3b9c00588ed14aa 0x230c4758aa51e9e 0x110417282d1008a) (w 0x4c47a3883894ab 0xb9402288c30232 0x2747734aa391ca 0xb944758aa514aa))) (q (q (w 0xb445518a1d11be 0x3382168c8f11306 0x2382172c5b70bae 0x124c58642d185a2) (w 0x120423f8bc694ab 0x312e249850c9547 0x129a6d2c27f01a5 0x10cc20b4ee799ce)) (q (w 0xbc28883f0882f 0x3c5bf43f18372 0x17403b4b7f8026 0x10fa063c45b018e) (w 0x1a045d84f47850a 0x3d4e1148f4f9a46 0x3c1c4a0867f11c9 0x23c41c688a89e0f)))) (q (q (q (w 0x239c46e88eb11da 0x3d563408cc691bb 0x24fc4a1838d1165 0x3d5e49c88f7127a) (w 0x23767ab868111b9 0x30cc14a4f5781a6 0x65c0cd8f4e9eb3 0xd647a74f5b833a)) (q (w 0x3d764f58d850cce 0x82a7afc0a918fd 0x884627841b1d86 0x75416b8df49d87) (w 0x180c3b8862d0c8a 0x3b0a7b0c2210c0a 0x3c1c7ad8f61177a 0x18d45b24bbd93d6))) (q (q (w 0x3c1c2ee860716cb 0x3d827b1c9eb1d86 0x3c1c7b2c9eb1eb6 0x3cba7b1cbbd1ec6) (w 0x210c24983330246 0x1572797c6811286 0x18fc3a887611c72 0x239441c88f10926)) (q (w 0x177c7ae89e91e5e 0x27ac31681df0326 0x2842124f678a42 0x3da6104820d0016) (w 0x18247b5c59f1eb9 0x2dec00584249edb 0x91c4da44258416 0x299c20d8ad10d1e))))) (q (q (q (q (w 0x150c7b38f69084a 0x27d423b847908c2 0x3d8c1df877113da 0x23aa4dacf0713d6) (w 0x19b27b3c93d0d02 0xe827b7c5df0446 0x299c20d8ad195a2 0x26d47b78f69084a)) (q (w 0x11dc1df87710c5a 0x26d67b189eb1e0e 0x17742ce841b16a1 0x3c1c305860d189e) (w 0x26d64f58f63136a 0x20527b1c2fb1051 0x1d545038f6f975a 0x23c41f984930a0e))) (q (q (w 0x239455288a90b6a 0x27ac2e98ad90a42 0x1dc45ae83b29ee3 0x238c7b8862d16bb) (w 0x174c6e488e911c2 0x37245ae4f7193d6 0x3bb47b28f6c96bb 0x16d41f98f2913d2)) (q (w 0xcb442189ed154a 0x2b6433385210a86 0x37240ef8b5d0c5a 0x3c1c2e98f710d02) (w 0x3bba4dac9b513d6 0x3c1c4da83bf1eca 0xb5c7a98bcc936b 0x135c302864503aa)))) (q (q (q (w 0x1a044764eed93d6 0x48c53f4f53927e 0x3cbc4548839054e 0x15a471680d303d2) (w 0x27b43388f1f0926 0x150c2908f531ece 0x27d43328f5b13d6 0x18b47b689e90c12)) (q (w 0x18b477689b513d6 0x11e44f584770766 0x14a42a64a7f9eb6 0x239441c88a9102a) (w 0x6b407d8a029e5f 0x331c459881f0702 0x27a41ad8f2f0d02 0x3d3c69a80d311ba))) (q (q (w 0x191478f82f305aa 0xcb453f85df0bfe 0x11842f589b50ce2 0x3d9c31689ed13ea) (w 0x3d6c23c84770766 0x34cc5c74a0393d6 0xbcc46e89e914ff 0x19142ff8bcc9a67)) (q (w 0x3cb6796824a9a6b 0x19c46998d4d01a5 0x280c69a8f658bd6 0xecc31689b51dda) (w 0x27ac7ad847908ee 0x280c5528a6e9407 0x1832501c9b513d6 0x2e6a776c59f03aa))))))) (q (q (q (q (q (q (w 0x182c30685dd0b3a 0xb547a74b9b8176 0x199a7b6c9eb1866 0x190e5cd86010c86) (w 0x2c6c28880a904a5 0x181c2ef85dd052a 0x26d47b68643138a 0x280c77689eb1736)) (q (w 0x3b842b48f208c87 0x3d4c0f48f670b5a 0x1a044544f2193d2 0x8ec0d68f719166) (w 0x7a47908791141e 0x3d4c7b3827f01a6 0x197c5c789e91e9e 0x174c30086450c5e))) (q (q (w 0x95433885bf0bbe 0x30cc7a74f7393d6 0x3dd64f5866b15d6 0x2984537841b0866) (w 0x181c5a88aa50b3e 0x2e6c3218f731b92 0x190e4da89eb1406 0x3c1a4dacaa50b6d)) (q (w 0xfcc62546438c86 0x3dce06e8bea9407 0x19c44f48d911ead 0x14540774d9185e6) (w 0x12845f540ef8286 0x9440778c9f0d06 0x1d147788bbb08a2 0xb547a781cf1b22)))) (q (q (q (w 0x17ac2ff86030c8a 0xea45e38c1f0cd2 0x18b456c8f5b075a 0x3be4f586431e0e) (w 0x17fe2cf8eed0c89 0x17fc7a7836502e9 0x18b43348c1f01de 0x3b9a077c9eb1e0e)) (q (w 0x129c006804908aa 0xecc2ce87710a32 0x3bc7ad8bf30812 0x279a778cf070c86) (w 0x63c7a7402b8056 0x3bc409d802b0322 0xecc6e4859d0bbe 0x2fcc3b884090822))) (q (q (w 0x190c7838f5b01de 0x28403540ef93d6 0x1ae2088b27189e 0x17fc30689f70529) (w 0x16746e485df0cba 0x190c0778a1508f2 0x2c9e7838f5b13d6 0x144c22a8a990dd1)) (q (w 0xa54024806b164e 0x17fc3228f4f07e2 0x174c306802b00f2 0x11e42ce85df0cba) (w 0x285429e85411b92 0x190c7838f5b01de 0x332c6d2402b93d6 0xd941ad89e91e9e))))) (q (q (q (q (w 0x12612a89eb0ce2 0x150402486370cd1 0xfcc03d85bf14d2 0xfa41f686070bbe) (w 0x3d4c0ba8f0713d6 0xeac1d4899d1612 0x12601583e907c6 0x2fc2035ceed1ed9)) (q (w 0xf8c7838edf0092 0xac4f583a90756 0x2a40c782948093 0x11743068c53014a) (w 0x2ad42ef8a150822 0x102402483b313d6 0x34a03cc02b1eb6 0x27a47b48afd175e))) (q (q (w 0xfcc3388c530e1e 0x180c2078f530232 0x2ad42ef85bf00f2 0x12f464f8669065a) (w 0xecc26389eb142a 0xac02484091eb6 0x34a03cc02b0c76 0x83457e80ef84a6)) (q (w 0x3d4c338870f13d2 0x1e422a8cf5007a 0x177c64f832d0232 0x2ad425e86690b7e) (w 0x3d6c50a83b3098e 0xfcc4f580490056 0x3c1c20784110812 0x324c25e84a680f3)))) (q (q (q (w 0x1240158a1515be 0x1e67ad807913d6 0x22ca1f6c04916a1 0x9c620445585f6) (w 0x494093817b004f 0x1a6434d8e49057e 0x281c53e83150e12 0x7a43c8878b0d3e)) (q (w 0x27ac32389e91e42 0x3c8c2b489f50926 0xe02321cf671ea6 0x3ec17d84e10e82) (w 0x1a047aa88b3103e 0x19c4321835b1e5e 0x118401584e713d6 0x27b44fa8f230926))) (q (q (w 0x34a1c0c32d00f2 0x16fc301838115a2 0x25dc3388669156a 0x131c256847718ca) (w 0xac7ad83ed0ee2 0x19b21c0cf0713d6 0x181c320859f1eb2 0x27ac23b85dd1736)) (q (w 0x19921f6c0790056 0x106c53089eb0c06 0xfb41d984c700f2 0xe0402488e91372) (w 0x16fc32144c78056 0x4c2cf84c70c12 0xcb41ad836506ce 0x238c27389eb02c6)))))) (q (q (q (q (q (w 0x106c005805f00ba 0xecc26484ad00f2 0x23a44dc823307da 0x5d401583810092) (w 0x3c1a009c5a51e0e 0xac4f5840b18ca 0x323420d405d8702 0x26e403c89eb14c2)) (q (w 0x174024802b0702 0x32fa1f6cf0711d2 0x11dc228841b0016 0xe0403c8f0707da) (w 0x174476801301a6 0x9a009c67111d2 0x1a6434d82bf01ee 0x9e2498a0714fa))) (q (q (w 0x1e2c2d585bf1569 0x13c7918569004e 0x11dc256841b103e 0x139c4f586471336) (w 0x27b44fa8f0707e6 0x21b447b8f6700f2 0x17449f802b0702 0x4e00986811eb6)) (q (w 0x4c5308c250835 0x1240158f5b00ba 0x34a009c38100f2 0x1dc1f98afd1e8e) (w 0x9e2df8e150a2e 0xbc04d82850499 0x2bf401380d3009a 0x9e2df85190232)))) (q (q (q (w 0x137c1da80991339 0xae2738487097a 0x281c01580271b2d 0x3da41f985ab0f16) (w 0x281433889f5186a 0x303c4f485dd0b7e 0x3c8c2b48365065a 0x19a47b385d31ea6)) (q (w 0x3dd42ef8f4f1be2 0x4c783829113d6 0x31c018845c804f 0x29842508191012a) (w 0xecc5a88b9b099e 0x9c322859d0c02 0x19a4035836505b2 0x177c2ee8f4f1be2))) (q (q (w 0x4c78382911eea 0x3c1a013c9eb140a 0x34ca015c01308fa 0xa1432280d3084a) (w 0x18344e286630cba 0x14e42ce8dc90bc2 0x4c4f58671142a 0x3c1c2f58f5b0056)) (q (w 0x2ef46998644805f 0x17ac2e986630c02 0x37c4338828501a6 0xbc5cd828b1e9e) (w 0x4c14889eb0056 0x81c53740319e0e 0x29842198aa50836 0xc46e48d8516a2))))) (q (q (q (q (w 0x2e6c14582851e9e 0xac01389eb005e 0xbe0098f070522 0x6446658d7113d1) (w 0x144c03d809516f6 0x3b7c4ce809107e6 0xecc7a983e317e2 0x16fc2ee85d30cc6)) (q (w 0x3d3c12a8f5b13d6 0x34c14884c50bc2 0x9c01781b5050a 0x19c478380130056) (w 0xac783802f1e4a 0x33d46a78c348027 0x1a0448340279636 0x1d1a015c01311be))) (q (q (w 0x2ee45fa85bf179e 0xf9a017c569077a 0x29f428082bf0976 0x239a018c5ab0f16) (w 0x27d2024c9390d02 0xac78384e7005e 0x323a017c9ed1e46 0x2eca026ca15191a)) (q (w 0x840bb839b092e 0x8ec26f8b61010e 0x283c50387750f7e 0x7a479087910f16) (w 0x12478385eb0ce2 0x3d4c79185690612 0x1760158f67077a 0x3c1c035ca5302e9)))) (q (q (q (w 0xe9c0098c010a82 0x17406989eb0752 0x139c1e7825513ea 0x29a467d85bf0ce2) (w 0x27ac7a9802f009a 0x3d9c7ad8f070026 0xbc31d89c4805f 0x3d72017cf0713d6)) (q (w 0x174c4e28f1d0c82 0x3daa02ecf0713d6 0x1de78386070c82 0x139c4f68bb91e45) (w 0x1b0a03cc9f50056 0x5dc0e1877f03c6 0x161c2c68b610b5a 0x28aa048c99315c6))) (q (q (w 0x138c0798d0716f6 0x19c406980910e8e 0x17ac27382b900d6 0x27d41de80491e0e) (w 0x27ac3a283cf0056 0x1ae7a98f230ad2 0x24610580690289 0x1ac7a78b8f04fe)) (q (w 0x16fc0098c010cc6 0x27ac78385dd0bbe 0x1974600406b8752 0x1340358a68812b) (w 0x3d4c03b85bf00f2 0x3d9c01789e900ba 0x3d6c783801313d6 0x6b415382b6805f)))))))) (q (q (q (q (q (q (q (w 0x1a043fc404d8ce2 0xac00980851c96 0x25dc3018c8080bb 0xbc78389eb1eb6) (w 0x3c8c50989ec80d7 0x3c1c4f58aa31ece 0x1de230802b1eb6 0x31947a980791ecd)) (q (w 0x1dc2df89eb08fe 0x3c1c2738f5b13ea 0x12f46328b15005e 0x4c4f586d508fe) (w 0x3d6c01789771e0e 0x2eec5b389e880ef 0x15a430c87b30d3e 0x121c08c832d0c42))) (q (q (w 0x30a45e686651ea6 0x32bc7ad849b0a2e 0x4c79184830876 0x16c203cc9eb1e0e) (w 0xfec0f4844b1912 0x27a476b8f530ad2 0x8cc0158f0713d6 0x151414f8f70818f)) (q (w 0x16ac30d817903c6 0x1cd457f81890b62 0x3d4c2b483fb0896 0x188432081bd1a96) (w 0xd5c1ac86651e9e 0x1e44f6866b018e 0x10ec7918f67154a 0x1ac03b8483083a)))) (q (q (q (w 0x17ac00989eb0c8e 0x25dc230802b1e0e 0x1ae01783e91eb6 0x139c2df8bb91ecd) (w 0x27b47a989f50056 0x25dc23f8c65162a 0x1b5425e8f230026 0x27ac7ad8f07005e)) (q (w 0x3d6c01786d5156a 0x17403bcf0713d6 0x2bac7a7406b80d6 0x3c1c4f5827904fe) (w 0x1e463e860880f3 0x34c03b84830876 0xbc4bb83e900d6 0x27ac3388f071eb6))) (q (q (w 0x3d2440a402f8026 0x1de15382f080d7 0x124c3cd85691715 0x3c8c24989f4818f) (w 0x8a42f08e5481ef 0x19ac31683691866 0x4c4f5866515d6 0x1464387813317b2)) (q (w 0x6d64f580130a2e 0x1912103c05d1831 0xbc4f58df105ae 0x27d41038f66849b) (w 0x19c413f820781a6 0x132142c2551e0e 0x3d4c0f48f670ad2 0x13633880d31e46))))) (q (q (q (q (w 0xa2e30d8b890895 0x29bc2dd856707e6 0x199c02e8621009a 0x9e4114822101a6) (w 0x95415382851e9e 0x2f547b884610902 0x3c8c33889e919f6 0x6d450a859d049a)) (q (w 0x3dc4f589ed1eb6 0x2a22148cf07090e 0xd64683806903fa 0x357215bc1410a3e) (w 0xa1216bc01100d2 0x271478284610902 0x3d3c7b882d71512 0xa440a0851f056e))) (q (q (w 0x28542ce8013049a 0x3dc4f68f5b036a 0xa464f58f07090e 0x34cc0b5838b01a5) (w 0x144c20c806900c6 0x27ac29e80130ce2 0x180c1f882528703 0x3d3c7b280d31a56)) (q (w 0x27a46c8820d11ba 0x147c09d8141027e 0x197432282f30702 0xa442ef85d30cc6) (w 0x27b40da8a150b3a 0x19c424380f71eb6 0x3c1c2f5802f13d6 0xfc469586e881ef)))) (q (q (q (w 0x364406986031e9e 0x8343228d331eca 0x19c42ef86630cba 0x27ac017859d0bd6) (w 0x199c310804c8523 0xa147a7822904f2 0x3dc4230848104aa 0xa441268cfb17aa)) (q (w 0x3d6c0da8a150b3a 0x4fc09d89eb1e0e 0x2f0a148c14113d2 0x3c1c28f82910ba6) (w 0x159c145429193d6 0x29bc31082a700ba 0x88433389e901a6 0x3d3c11482b704f2))) (q (q (w 0x11842408f71050a 0x174c4e28f05049a 0x167479180130ce2 0x3c1c7ad81b5142a) (w 0xa1614883f313d6 0x120412a805d13bd 0x7a467d8bd508c2 0x6d450a867113d2)) (q (w 0xfcc4f58f5b1e0e 0xa2e1428f530522 0xade0da851305ad 0x34c13c827f16fd) (w 0x93415b828b17aa 0x3d6c50a859d0ce2 0x14f4142841900c6 0x4c4f58f07036a)))))) (q (q (q (q (q (w 0xe0432240638522 0xa1403186630cba 0x6d450a859d0522 0x3c1c2f5802f13d6) (w 0xea425340639eb6 0x174c2ee84190022 0x36420dac01313d6 0x191416a8f4f05ae)) (q (w 0x6d41d9862d1746 0x17ac00985150832 0x174c2ee85df1eb6 0x19120dac9eb005e) (w 0x18b45dd86691dc6 0x3d6c01783b3142a 0x34a142c9eb19d2 0x34bc1068d331a4a))) (q (q (w 0x38c331801101be 0x19c43228c01094e 0xbc2e985eb0026 0x177414283a919d2) (w 0xea404a89eb0bbe 0x177c00981b5050a 0xbe4f585d30bba 0x27a41de82a70d65)) (q (w 0x303c2b48f7113ea 0x28547a78f671e46 0xbc2c7859d0b3e 0x3c1c2ef85d31ea6) (w 0x18c4f58f5b01ee 0x2f1c50a8b64805f 0x2564f58f5b0b3a 0x19ac071c2290c11)))) (q (q (q (w 0xa164f5853d036b 0x1320dac1b513d5 0x3dc412a82790e0e 0x38c333862117aa) (w 0xa145e381b50a1e 0x38e4f489eb1eb6 0x95413f8bc30099 0xda43338bd50c42)) (q (w 0x3d6c50a850f0a82 0x38c7a78f7113d2 0x34a026c9eb049a 0x1b5403c844b00ba) (w 0x1ce4303860908c2 0x187467487af07e6 0x19ac310862d06d2 0x3dc4153804d0cca))) (q (q (w 0x3d6c33889e901c6 0xbc04a8f23049a 0x27ac78380f700c6 0x95403c8206809b) (w 0x181c30484610daa 0x18b47ad8f070ce2 0x2547b889eb0cca 0xcaa02ec02f1e0e)) (q (w 0x3b9c5fb80e5048a 0x182455285b5094e 0x50402e850f0a72 0x18c0178095009a) (w 0x2d82017cf0713d6 0xef43cd871b07aa 0xc44fa87b71772 0x1cec3ac850d0a0e))))) (q (q (q (q (w 0x16ac3c5878f0eea 0x3c1c2f586470ad2 0x27ac79183fb0092 0x10cc78e8f748063) (w 0x27ac2da8bb50862 0x3ac465240138026 0x18847a783bd0452 0x19ac3328aeb13ea)) (q (w 0x3d4c2b480f713d6 0x3c8c7b38aa50026 0x31a024cf07005e 0x13633289f50c42) (w 0x27b44f5804908c2 0x2a940098f531ece 0x126783802f1e46 0x3d9c4f6804d13d5))) (q (q (w 0x3c8c55280131ea6 0x167c5f48f07005e 0x22ca024cf070092 0x163430f855905ce) (w 0x264c5038a7d0d36 0x1d541de87a3135e 0x148428389f50eae 0x3d4c1fd85690092)) (q (w 0x3d9c4f680f70026 0x3c1c0178f23154a 0x174c0188f528027 0x27b47b380130b7e) (w 0x3dc78389eb005e 0xbe02884dc8027 0x822018cd731a2d 0x177c60b40498122)))) (q (q (q (w 0x1766438644809b 0x3262009c0130055 0x2834453402b876a 0x1422031c97311a6) (w 0x41450e40798926 0x91422e83e50076 0x29bc6fa8d851dae 0x10cc2a18c330836)) (q (w 0x2d44332866714c2 0x16742cf86350c02 0x2465cd8aa51dde 0x197c60d89f300c5) (w 0xa54322818f0fb6 0x29404c80d3151a 0x1ec51b80a9013e 0x116a04ac2550026))) (q (q (w 0x31e76180951de6 0x31a071c49309c9 0x181c2ee8b9b0bbe 0x216a048c091138a) (w 0x1c8c38f873119e2 0x1b3432e85fe818f 0x265207bceef002a 0x1c7c3988857035a)) (q (w 0x18b42ff41b58e46 0x3bbc4f3800f0766 0x214c0da80d2840f 0x104407b8207197a) (w 0x4c22e845b076a 0x283207bc5d31106 0x217c42b801704be 0x18320dac0130e3e))))))) (q (q (q (q (w 0x6d400a859f012a 0x29404c80d3084a 0x1ec51b80a9013e 0x174c0488eef01ee) (w 0xecc50a8c5281ef 0x38ec71c8b0a840f 0x25463f87bd12fa 0x26dc00f820d0a42)) (q (w 0xbcc16a8a990cd2 0x1674306864504aa 0x4c0c8813b040e 0x174c04888831dde) (w 0x384a04ac0f70c5e 0x1eb42674191813e 0x37e422e82d90076 0x2d1405283b3142a))) (q (q (w 0x3dc31780950eca 0x2440c888831dde 0x3de6e48bc6812b 0x220c07b85df0129) (w 0x2332048ceef0122 0x1c4c4ed85611c66 0x118441840958e1a 0x23343e1884281ef)) (q (w 0x1dc20c8c01311ca 0x2392104c4790e06 0x4c4188e1b154e 0xa164188cc6849b) (w 0x3da41c38e2d01a6 0x2563028461012a 0x28a2145c58118f1 0x35dc290832d04aa)))) (q (q (w 0x281449d8a27077e 0x6740cb819b11d2 0x362432242918026 0x35dc41842958b3e) (w 0x20c215bc0131762 0xb5e4db84610026 0x48c0ef83f3167d 0x2544948a6f0b6a)) (q (w 0x239442188cd142a 0x19144db8aa505ae 0xadc16a836506ae 0x118414884790026) (w 0x198c3308295065a 0x12b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3122240455364105195389350213347628507411390471),(4,14794586003383372562438),(7,1026919682631073927),(9,1572993),(10,1026919682631073939),(11,657604719695413264),(14,3925385817382702776461946627167766142982955022),(15,1523798),(18,10847144907794660253719),(19,8634058130525808877772),(21,114363102257223),(23,117570471080877648846643206),(24,68915597824085837187743886),(27,837755300987322429),(34,516155),(36,1053962721006289067),(37,16980517057),(38,1139543211641249949),(45,247610677356250354299502420008),(46,76473561187221736533926072),(47,113809856487558),(49,91282533294870901417173006),(53,105558955261975),(54,85837127731351193309552651),(55,37782916796574629567627293),(58,111611974123661),(59,93695994050526330417889302),(60,12765664863547799822362),(72,76473450394160705918468174),(74,42041723974647231603223714549032386652),(87,13208386729564038815782),(88,1135039060446134318),(89,386607293668238145668766643469147292467217),(93,1139543212648169648),(99,896339317465909171674531332143),(105,11677450286),(108,284758853980834193189330411567),(109,103366643605651),(113,12618090910408099020822),(119,765703205648056366),(123,941322697374924862),(128,38689205310399632647012426),(130,981886983818403975),(148,163425615864559321056148537350),(151,86322065752118),(154,8412701696994047139979),(162,120410080764043),(167,1098997069824589993),(168,8670996655768945770638),(169,1139516821147631786),(170,9002983986656588406926),(191,91819019944070),(192,94018043199622),(193,98416089710726),(194,124804368777350),(196,3416435),(198,14905419600110310195234),(199,92918531571846),(200,96721149956649937485152312),(207,503638508409663170661393010583121042931746),(217,76169927396920719559073873),(218,58033826439365945211609102),(220,11275657350),(221,11678310534),(237,76171219020309195453202601),(240,91276187042908412123127846),(245,1067478470241165512),(247,163425616307353245215308726278),(248,2150183021712667094620374800023562),(249,6126025544605040431963892701560870),(251,1085463729074913426),(259,9335079442422288679059),(260,76473450448204451202695325),(261,1053937981860438154),(262,1053944578930204810),(263,1053944579064422538),(267,1666447868389384290),(269,25942769225122153660684405521167855167062856146970),(271,18112759891526742782501742838389424141),(279,1080969473349263407),(284,34088149114895),(294,7083964099454812258360),(309,11806492703664235683857),(313,131948912320601),(314,2271877479334687806636249575604240),(318,3187019),(322,4239536153028484054940188382994479),(325,1139545412074086607),(328,1139543212245385296),(330,1099010816069009577),(334,2028404386284037923462673126735878),(342,2312442300355490579888528234397714),(344,103916332540050),(345,12483723443),(346,12081062034),(351,112443752373284640605765714),(353,129205167079563),(355,72846414644858892733243558),(360,12885426239),(370,76170997623352613229904026),(374,116009685147786),(385,247607352773352924822072737816),(391,11677671470),(392,1414163272303001642),(393,1414163272303001626),(394,1414163272302936090),(395,1414162721943142426),(417,123617277192009961460531234),(421,2515266397298923014271456770277404),(438,38689205310393034637189134),(439,562985691509047338),(442,8892267506062434107567),(443,108202698242195238399959087),(445,1751935443647512622),(449,11806479192865622130736),(454,19109924334234076596652248870003597359),(463,12952453136),(464,1085481323207188614),(466,14499591248083033849922),(475,15637995687),(479,16175112368),(480,12322888955985366491143),(482,12885606457),(483,827042477460455760500823244872),(485,62267059155462897364172935),(493,1139543212648267957),(495,1135020364117237831),(496,8412701699742960402574),(498,15637995654),(503,797207507151339580),(507,70730204160226477888061574),(508,91277847263391892178780174),(513,12175256455500821782538),(514,12175328513094859710491),(515,70730204160213283748528262),(523,995415378242396298),(530,1053956123936522411),(533,1058448728716075162),(534,15200693639617891115056),(535,128452353245149422426865676),(540,1085496717645291693),(542,1058467422225785007),(543,62871780364736984255660168),(548,1504246261309063238),(549,1504246261309063182),(550,1504246261309030414),(551,1504245711217672206),(553,503677392283632035385616142014243649503270),(554,52780920676377),(565,100949475365900790123339790),(566,12987084341976249262157),(580,96768768565387),(586,14563156031),(588,963152110539021030930667094022),(589,1085496717980950733),(590,282280555275775397087943393298),(591,255044967790932805512935759894),(596,121510666330258),(601,2973999),(604,279805582297415733729370300438),(619,130307833077937),(620,1058466323049865370),(622,14351864145614343323654),(623,1540279456911474758),(624,1540279456911474710),(625,1540279456911376406),(626,1540278906820018198),(633,123314123386405014953541657),(635,247614909629780805311978291224),(637,981847947866824794),(643,1558296054712647754),(644,1558296054712647706),(645,1558296054712582170),(646,1558295504352788506),(648,13356040359),(658,82211125134830995513655304),(667,2515266406971510306941989988876316),(673,1139536064882999453),(674,307042983687456028022492430370),(677,316947410253454002462005059606),(678,284755528881373902947058376729),(679,1585329197751697487),(680,284758551601751309691830812694),(681,12765628834750780792858),(682,316947410622438421332469669935),(683,1085496717980852429),(685,12987084341976316444752),(686,1585320401323098192),(687,1585337444088905816),(688,1585337444088905808),(689,1585337444088873040),(690,309519165923789313520106602544),(693,34155733486843123370377230),(694,1544785255830536266),(695,2150183023526277184971203076702218),(706,102816149790859),(714,24846642980786600741089406530492738447876611440646),(716,1621353597059530792),(717,1621357445551554600),(721,9003092090641509187752),(723,63145347830456800377835441619514777626),(732,71032804635589902595661994),(742,277331515939561726010775109666),(743,307042076882487431396084695084),(744,13429788193594314162220),(752,132505379643537),(753,1135039063399416012),(754,1080994218401956012),(755,38688024574640084908064782),(756,1135039063399170220),(758,13023977838920633810992),(762,13577366650333306880080),(788,1675403390463148084),(789,1675407238955171892),(793,138554908508340),(799,12765561280206010277917),(823,15532437764030356406310),(825,12987016787981905682449),(826,1085497266528444561),(833,8633918497494601515146),(834,120409074057386),(835,14499438098204019736582),(836,1630433364417462346),(837,14647012050793696149510),(838,14315123789751604543522),(839,113813010628742),(840,14942159955973048975366),(841,15089733908562725388294),(842,15089887040847405711394),(843,132506722107441),(844,12618090910408166268950),(845,12618090910408166268998),(846,11621863147636018077725),(847,3547451),(848,8707921672960638042284),(849,3350793),(850,9998432544218889142278),(853,563012080190840879),(854,3514641),(855,3547409),(856,4722848401019082522671),(859,3514649),(860,3547417),(861,3186971),(862,174242352255585656570465707583884746784785),(863,3514653),(864,3547421),(865,14499591230488700059682),(866,4612194984015730008106),(867,14794739135668052885538),(868,1801475039548588078),(869,70730204160225930346872970),(870,120960977100942),(871,10884029392041627942946),(872,82209907568657337390530567),(873,11031603344631304355874),(874,1085492868750647441),(875,797233348962942992),(876,1237131),(879,38689426536200734379425806),(881,2596428235151315378489095767769102),(882,37782510941183410327478320),(883,98967590600790),(884,8633913992245169733770),(886,1139544860908855483),(889,3547447),(890,990912328102002771),(891,1085495615381930070),(892,10335928343),(893,4722884429816101527578),(898,9298086840439994327101),(900,11585037196439035723823),(901,80273610948709),(903,120960977617083),(904,34154552760096822804135950),(906,3547457),(907,14647165200672710262850),(908,2028448957264014187361744988487686),(910,14942313105852063088706),(912,15052993570294320398402),(915,284758551601733291994249576486),(916,1080944184179867760),(917,842258351731556380),(918,1080959577744744497),(919,31738066224965565326655522),(921,2535581007247460636867287574519822),(924,3481935),(925,3514703),(926,132505111437488),(927,130305953980587),(930,139102919286941),(932,3514711),(935,111829881547431942942285874),(936,3383643),(937,2842935),(940,3514715),(942,1630361895557636173),(943,1139544861982597307),(946,132505044328583),(948,114852675792881974466011165),(949,563003285842886718),(951,1022601344229814078840305811543),(952,1085492868750647503),(953,11585118278274758623261),(954,3449191),(955,47283362537527),(960,109412615340170),(963,11437733460926311882774),(964,14020088508102268911676),(966,134702725243050),(971,277331515939597768003812868140),(973,100949254004974105169363023),(975,13355960682153647882282),(976,3481969),(978,3023201),(980,864726316787097651),(981,113810661916807),(982,986404330495197326),(990,12483674158),(992,1026919683100868776),(993,96718788228421268221132829),(995,38690238436157450175053884),(996,576493741612023834),(1001,576496490592567344),(1002,71032804635591001771557038),(1003,4722929496601989447742),(1004,28186771518),(1005,28455206974),(1006,316947410474810426097557692478),(1007,23287824446),(1011,38689574245281106435366974),(1022,810742502202146832),(1030,80273610948632),(1048,576514084792041534),(1064,436900297252978704),(1067,80273610948662),(1069,837749804301860922),(1071,864771402066083904),(1073,927821796849270862),(1075,13577366650333239574576),(1077,8043483057952845250653),(1079,7084252354570109820987),(1081,8633923006042299809964),(1083,1053958323832209555),(1085,576496490189807633),(1087,4612194984014522073136),(1089,120410483581133),(1091,1135006073687965820),(1094,9335151511563211866289),(1095,53332287078425),(1100,6510288950),(1124,102261091672122),(1188,98967590600806),(1196,284744949599716521441556217878),(1207,783705507583754289),(1208,1914089222441812010),(1210,100949475365906288218857546),(1211,125359158403281),(1212,113813011112078),(1213,29319808829433625991946266),(1215,927820695659610193),(1216,3383599),(1217,12886327359),(1218,13577312604388730871887),(1219,13429788193594314154028),(1220,1080992561818869856),(1221,576514084523606078),(1222,108816532138533191453835302),(1223,1589803657770385434),(1224,1080943082252017745),(1225,3481959),(1226,38689869460746876463071270),(1227,316932297389292595607324934182),(1228,1058466873409683663),(1231,7505387898412236316570225952514146),(1232,4612194984016132833342),(1233,1058448728514674830),(1234,91277699689437103546294314),(1235,936862533691826311),(1236,1441214007528063023),(1237,8855419025868775497821),(1238,28723642430),(1240,8855301932278463569979),(1241,1585329197751664657),(1242,15839617194),(1243,12886425663),(1245,12322888959833724805134),(1246,1661884893925785638),(1247,1062978716488294539),(1248,139104596893867),(1249,316932297315501115712523706394),(1250,1139543212648366288),(1251,7490080713748104462364),(1252,1139543212648317130),(1253,309514329482519478918208233494),(1254,309519165923789313520106438673),(1255,96216864702542),(1256,80273610948694),(1257,594282251329500161835642519694),(1258,29319845682389376764616718),(1259,1053944579265749130),(1260,11806492703664571375664),(1261,3514721),(1262,34155733486838174628380719),(1264,3449143),(1265,1589821252104175642),(1266,3416379),(1271,80273610948704),(1272,19084608424911073897227272737965378333444705984738815713230877),(1273,3481903),(1275,114363102478511),(1276,78621524475950),(1277,9298240006267967209642),(1278,120410617782426),(1279,960671695881713977011655163933),(1280,2629943),(1281,12766061192959392145434),(1282,16980418780),(1283,3449175),(1284,3383639),(1285,3122240455364105195389349438561857214248787978),(1286,4722830383871055749134),(1287,3547439),(1288,21435890738124688538264389997746659345),(1290,1139536064883155144),(1291,2892119),(1292,123324084749816303177859122),(1293,3416445),(1294,113811198787734),(1295,7121294490094010843182),(1296,1139516821147631770),(1297,113811266068650),(1298,14315123807345938333762),(1299,16980418748),(1301,120409073827982),(1302,153521189446297461233054695446),(1303,102814740168794),(1304,8633995072432229269654),(1305,102816082477195),(1306,4169450606599229603919),(1308,869297544769151147),(1309,96723363286691964153946159),(1310,12885688383),(1311,1085473625686343855),(1312,2580791),(1313,18136064257745605194104854),(1314,38688024574640084908032014),(1315,12987084341976316436560),(1316,3383631),(1317,2892111),(1318,29319698108434588064948238),(1319,3416411),(1320,2842967),(1322,38689869393186286123597850),(1323,981897975645864011),(1324,119853613244499),(1325,1134992872366907451),(1326,837755299443515453),(1327,981890277722185792),(1329,1053905541636317280),(1330,6936818041062713122950),(1331,932347939015483531),(1332,132505715417264),(1333,8855414550312466382990),(1334,138553096110173),(1335,1139543212648317098),(1336,131955691233424),(1337,3383659),(1338,6936669389285767962675),(1339,11806492703664302841873),(1340,1026942225639661710),(1341,8633945522390900760714),(1342,3449203),(1343,103366643884202),(1344,106111530057825),(1345,2292179712603247737977171568050193),(1346,13208332681418425950255),(1347,132502963200105),(1348,8634062630277010899082),(1349,51513710587401913503921931202173648918),(1351,119852807610407),(1352,1053947873639292992),(1353,10335928459),(1354,9298244509318241452204),(1355,76171219020335036056862892),(1357,37783101309053563100954672),(1358,2744635),(1359,264937908971150434294726705166),(1360,113808983547975),(1361,76473450484243694387601553),(1362,227),(1364,1914089222441615402),(1365,9298145413631751454874),(1366,869297544030929050),(1367,16616688715103144019930474951534026758),(1368,2170465435547780508135207559380998),(1369,113813011087535),(1370,139104060383445),(1371,5771591696),(1372,1860046026913169450),(1373,14020088509751603503133),(1374,936862532081139847),(1375,14698537099),(1376,8855432564711244300430),(1377,6272586602632224104499),(1378,129207784136843),(1379,1666466560019808306),(1380,1058466322848465038),(1381,8892393606303452627088),(1382,9335133493863080435884),(1383,98967590600758),(1385,9335115470669551730844),(1386,1058448728581857422),(1387,139102985822269),(1388,1139544862318485724),(1389,13651108582383788974135),(1390,52780920676407),(1391,9335079442422691348680),(1392,990912328639144083),(1393,3481963),(1394,117269494144196338226946082),(1395,1418692713071067178),(1396,14161207430),(1397,139104060407989),(1398,130303873360014),(1399,842269349196808334),(1400,1139531663749259406),(1401,96218677321870),(1402,13355901074),(1403,8633913992245169840270),(1404,436884901674221593),(1405,11585073225236054728730),(1407,3416427),(1408,7708172398800220013494626989596701),(1409,11806492703664504217625),(1410,1139539913039519898),(1411,16443400338),(1413,576514084792107070),(1414,4722780864068645797914),(1415,38689869460746876731506730),(1416,4612122917624525439038),(1417,2028466290842674116885172300431366),(1418,8634067138824709456076),(1419,11806479192865823457309),(1420,120409141239986),(1422,1085497268139204777),(1423,38689205292383034577305622),(1424,13356005721448725102666),(1425,38689205292379186219532358),(1426,12765709902292852490266),(1428,12952715280),(1429,1139539913509396685),(1430,1139539913509298381),(1431,13577312604388663763017),(1432,7261726632732959085979889155498082),(1433,95663350464535),(1434,27918336062),(1435,4722929486155286560797),(1436,132506990485703),(1437,316941969902780279295553617942),(1438,113809789468811),(1440,576493191252230170),(1441,4722645736836559159318),(1442,114363102478471),(1443,122105197422654854925770786),(1444,9335151511563212128460),(1445,932356183876026503),(1446,12885606463),(1447,12482764847),(1448,114363102478536),(1449,29319808793404828972982298),(1450,986383986308145207),(1451,542278793643060787966204633110),(1452,8670987648019868237962),(1453,4969507303327817624782860611878960),(1454,8892393622247982137551),(1455,103366643826845),(1457,264948488215860274008162443278),(1460,8707921672962785788108),(1461,106115221553213),(1462,986394433817034909),(1463,106115422896285),(1464,132506990280809),(1465,34760011924705551143452694),(1466,851278747542053002),(1467,62266284428242797739458694),(1468,11806425149669825175577),(1469,1053937981860438159),(1470,869298643609649198),(1471,8412526041763293757582),(1472,38689020838445948128845853),(1473,1139540462862344379),(1474,106114683740217),(1475,12175256455500821782571),(1478,120410617757883),(1479,103366643843242),(1480,284758551638698843234070356047),(1481,1053944571010342955),(1482,316947410253449497213042663446),(1483,132505111232621),(1484,70730204164734479723225288),(1485,9335137988667957174448),(1486,11437499272096421175318),(1487,316946806196426601916638249030),(1488,129207784521837),(1489,1139531116543705242),(1490,1139544860908806301),(1491,1135036313882026189),(1492,76171182131347190535807180),(1493,106115489988665),(1494,12618009843415447429145),(1496,98967590600800),(1498,76473450479738995181469900),(1499,869298644482064438),(1501,120960977551547),(1503,2535581007851665260734022372622370),(1504,111225787599529900205940815),(1505,15839617226),(1506,76473413581748347780825288),(1507,9335115476168116633800),(1508,1085496718383251629),(1509,68723839295536),(1510,9335115476167445512380),(1512,1062978719844114637),(1513,102814740168758),(1514,132506990485680),(1515,1085495067505336465),(1516,76473450488742895968469198),(1517,1504253408134668358),(1518,8296332496021207130562548075782162),(1519,120960977182803),(1520,4722875442959758254142),(1521,13318999609771288756258),(1522,76473192009122789901680778),(1523,1139516821147566234),(1524,132506990739537),(1525,12685041810),(1526,842271548018737298),(1527,102815746965650),(1528,9335137988668561154249),(1529,120960977633482),(1530,103367400792108542938767439),(1532,70729097265498520244568235),(1533,1058452027854921882),(1534,4722803382066648408093),(1535,8634062628074497917066),(1537,11806492736650255753272),(1538,454634856505781752285016908601761049657410),(1539,11806749443478283337788),(1540,93694961032856553415557145),(1541,18777536205649432948052211607441383438),(1542,1441220604597854256),(1543,139102986395829),(1544,247605539200129040543652315146),(1545,4722888963654916128830),(1546,138554908508349),(1548,255041945181199821217651351566),(1549,103366643761299),(1550,8412584591307564245134),(1551,139104597278893),(1552,130306826453197),(1553,1589829498911146026),(1555,1777869),(1557,1085497268139303115),(1558,1139544862318100653),(1559,869297544769175725),(1560,102816485294234),(1561,1139543210836074669),(1562,119310971953354),(1563,1058466323519676623),(1564,120960977592525),(1565,76473229087284912872612040),(1566,8670987639222433071242),(1567,262473514573395310948597170186),(1568,13761568335255637671942),(1569,1139544861915488429),(1570,113813010046991),(1571,153824247165813226898073070772647151149090),(1572,4169450602750334599185),(1573,12765664862997775466522),(1574,13651153627726985224245),(1575,114363102224523),(1576,129206508961931),(1578,15680799886141133815856),(1579,121510666248348),(1580,123616834470152191827386402),(1581,563003285909995582),(1582,35365286459720864111280180),(1583,517250467903342506548398626695164291776578),(1584,9298244509318241714379),(1585,76171219020332837369405644),(1586,9335137998015148269772),(1587,11437499272096421175334),(1588,29319808829438024038457370),(1589,76170370280882236046180414),(1590,13355924648406880313355),(1591,114363102445713),(1592,114363102011463),(1593,84628054112583101765001223),(1594,8412701699739739078795),(1595,132502896590993),(1597,1058449279075868826),(1599,96218677100678),(1601,139102986346675),(1602,896312544523829383),(1605,72846340947973834312122568),(1606,9335137989768072790221),(1608,14228807859),(1609,120960977551507),(1610,1085463728604979342),(1611,120411087610010),(1612,114363102445743),(1613,13423403159),(1614,96218677100583),(1615,9335079442422691332250),(1616,1540350925771309078),(1617,70729023428980979902242951),(1619,16443138194),(1620,856725237389638869256136818714),(1621,15975159617400802197518),(1622,109417084343102678267330634),(1623,941365585442832528),(1624,38688024552122086167093270),(1625,98416425255046),(1626,1085464828720677008),(1627,100953939941839588544659470),(1628,27586958531725566733702461551460960173513735553030),(1629,102816082509963),(1630,788210208669253766),(1632,1053944573828915243),(1633,8670956116773820547210),(1634,6442983481),(1635,7711671320714378879023),(1636,869297543829471378),(1638,1058470171944542378),(1639,2089335797133173826439968242941962),(1640,9335151499467107565724),(1641,111829918476942290041921591),(1642,112443752373284640605503538),(1643,1878064824006098994),(1644,4722645732437975711782),(1645,9298086840441269624910),(1646,29922832695026112912244742),(1647,16443482301),(1648,76171182131347188388020378),(1649,1080926589241925649),(1650,277330306792417224490123542568),(1651,120410684416142),(1652,139102919409821),(1653,14832787602),(1654,6442836007),(1655,13355924648408021327914),(1657,8634058074443668545626),(1658,14564253830),(1659,85837127803408787347546131),(1660,13651113095330943262770),(1661,132506990543049),(1662,129207784546474),(1663,12322906976431257542726),(1664,702630267789516861),(1665,12987084357369814777885),(1666,1085496717980573866),(1667,120409141239978),(1668,8634058125027579388042),(1669,98967590600818),(1670,8412584591307564245127),(1671,68915892971992665942253714),(1672,2744631),(1673,1058449279075877039),(1674,68915893012529460567990440),(1675,8412526042313250930856),(1676,1139543211641364653),(1677,8707709930654252056605),(1678,103366643761291),(1679,846779546095444138),(1680,846779546095444141),(1681,864790096045736000),(1683,113811198189643),(1684,264948488215860274008162517009),(1685,99517547561103),(1686,864793943195304000),(1687,986399381686542483),(1688,105558418448448),(1690,5132053817309237202804256580010168),(1691,59485224696296469153607600217912557602),(1692,1139513522142945450),(1693,1139539913509036205),(1694,1080977169931051089),(1695,1135026963334570077),(1696,85221144526906),(1697,34156139337730742043402257),(1698,981886983817895994),(1699,702614874425614390),(1700,38689205310393034637434897),(1701,1139543212648366256),(1702,101716638163114),(1704,12765583798204147130397),(1705,8658067510),(1706,846779546699251858),(1707,806229005225246854),(1708,119858445107263),(1709,11677728831),(1711,11677876287),(1712,131953073193023),(1713,11677646911),(1714,6936818046561613463615),(1715,29319845722928921511976982),(1716,95667175809040),(1717,139100637470891),(1718,63229100056630),(1719,9335151511563211866284),(1722,71032730812578761746538634),(1723,864790096045735999),(1724,1058470170803527855),(1725,316941969755201819257287925785),(1726,105562780459024),(1727,12885835839),(1728,15385147569556775780426),(1729,96768768532615),(1730,139104060137653),(1731,117112015798416),(1733,7302553856236453113800483941245000),(1734,3578961118364252373021),(1735,8633913992795529773222),(1737,1139516821147680944),(1738,1896078671618916402),(1740,1139516821147615401),(1741,1139544862318485692),(1742,4169432588352093806640),(1743,623994626214584604382704558251),(1744,990912328639144093),(1745,13355929156955920621615),(1747,1058466322915647630),(1748,729142),(1749,13651113095330339184727),(1750,11142630651667019063334),(1751,9298212923638247186507),(1752,113256207949902),(1753,128649974718551),(1754,7651139671),(1755,1139516820946280621),(1756,96768768655499),(1757,128104850071694),(1758,8634058125027780444298),(1759,1135039612953428137),(1760,1135022565288525917),(1761,1080977166776803382),(1762,918845935957803149),(1763,11806492730053185994799),(1764,132506990534857),(1765,11806353092076257116216),(1766,1080994218401956011),(1767,128657693171867),(1768,869297544769167533),(1769,284755528844466903999616098330),(1770,50033618214966),(1771,10334953487),(1772,138554908500148),(1773,120410617364573),(1774,47834057990198),(1775,247606446115881703097323814922),(1776,134154915610729),(1777,106115489980585),(1778,9298240006267967250602),(1779,120410617364555),(1780,120406858768467),(1781,100949106403997718168084494),(1782,1139513522210095258),(1783,93694038682141518159069203),(1785,846779546028318867),(1786,1026919682631098536),(1787,927840490828922958),(1788,9335151504965135564988),(1789,113254932537383),(1790,37783101309046415067316241),(1791,1085463728806281351),(1792,122408351372412926619615298),(1793,8744598960837414461610),(1794,123315045737123898500644930),(1795,12987070839973862924305),(1796,1058466873409659027),(1797,7707793551371443539972945437532246),(1798,7674777865007989309526),(1799,70729798237268071574225031),(1800,1058466322915647623),(1803,8634058125026035843214),(1804,262473514573395310948597170203),(1805,27717009470),(1806,932341891634348167),(1807,576496490592567352),(1808,1062946276599734368),(1809,76171218808635065097347241),(1810,108202661326189092844003375),(1811,12952715292),(1812,1085473625216540847),(1813,76473450448211049077776560),(1814,128104917229738),(1815,85837127663793350608363532),(1816,932341341542989959),(1817,27717009467),(1818,16913399937),(1819,28992077886),(1821,576496490592534576),(1822,797207507151339576),(1823,79169199742992),(1824,1134975280180830263),(1825,1085496717980688557),(1826,62126769537071),(1827,9335119933581074186256),(1829,7600923328665922953231),(1830,4169450606599229636687),(1831,8043483056850581823504),(1832,9298140877039728304144),(1833,6490995067489639504846908025143343),(1835,4722803382066447106074),(1836,1103507265045233832),(1837,262473514573408822846990909467),(1838,1053962173397336139),(1839,37783175050993312379519038),(1840,8855491110951476633678),(1841,1139540462795194525),(1842,1080962878159519856),(1843,111829881506892948957519927),(1844,594245071879327059109264850984),(1845,9298244509318241558704),(1846,122407096840672632358789126),(1847,19109680895795185690677187267669344262),(1848,8043645193034236928064),(1849,1026919682966642856),(1850,1049464069583937707),(1851,108203104088588605979025455),(1852,1053948423999193194),(1853,9335151511563211907253),(1854,8596691704486682132559),(1855,8855491099955487432747),(1856,1080963428250927248),(1857,648565630643331087),(1858,15200680128819680215100),(1859,1080925489059192903),(1860,76472970675220451356410024),(1861,9298239962829606887517),(1862,138546787393625),(1863,56081603305559),(1864,7707939643711617773674649356976188),(1865,76473450479738993033724076),(1866,1067478468093370536),(1867,927820695726727249),(1868,9298212957725321977899),(1869,8855504605810728960144),(1870,111225787599529899735777297),(1871,7505387898412752829943628743000128),(1872,8670987639219748421766),(1873,8855139796093801996316),(1874,8855328947281171587153),(1875,15704342617),(1876,85768417255452),(1877,7600842265527267221642),(1878,1053939631262097546),(1879,8855419053355559501905),(1881,1062960574143283306),(1882,869298644482064498),(1883,103371200875429273300230166),(1884,981870487519322139),(1885,9298028311794029068460),(1886,131954348261404),(1887,1080959577744998449),(1888,76170370064718250629636177),(1889,70730204164734479723012267),(1890,15975362285431414972430),(1891,1414234198319259698),(1892,34156102444244244965580829),(1893,1139516821147615407),(1894,1080966725309087856),(1895,12987016787981838704669),(1896,1139531116342124698),(1897,11806767489217102094398),(1898,203417369329699),(1899,76473450479738993235148974),(1900,121508921319568),(1901,626468388938715869480406302854),(1902,113262583144512),(1904,109416420616143826665865263),(1906,109412029908202684592807978),(1907,120410752049294),(1908,71032804604059206840533146),(1909,932341339932147846),(1911,16175112400),(1914,932343540901691539),(1915,84628054252211733247762454),(1916,76171219020324041007947980),(1917,70729503089362892556976266),(1918,842269347116310662),(1919,113809789468807),(1920,38689574245281106233901082),(1921,4612095886679368613917),(1922,1139543212648112304),(1924,940906974040069923420387377230),(1925,79167991635984),(1926,138552290582606),(1927,827016490425324027076103684110),(1928,1135039063197065312),(1929,1932106369059225679),(1930,842269349062525062),(1931,792338148881836467957459828792),(1932,131948911910951),(1933,23690477630),(1935,1056882),(1939,1932092624492609558),(1940,27808651491857247890653213),(1941,12618036865013211848726),(1942,96768768688296),(1944,8412584594056276205740),(1945,72844717449827969792344232),(1946,71333560175304735186067596),(1947,1508776250423607376),(1948,936859786455957582),(1949,25569525822),(1950,1058448728514699406),(1951,4722848400468722704410),(1952,96718788498665283812450333),(1953,513463688196710448),(1954,1058466323519627465),(1957,1860035030454779926),(1958,70730241049204429214081162),(1960,864759854173741120),(1967,113811198918790),(1968,626470506071722390550658556075),(1969,1080925487582617655),(1975,103370241563672097019396151),(1977,12685041815)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526951 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24a409186fb1285 0x22cc42188cd142a 0xd644db88310026 0x4c196809506ce) (w 0x256230829108f2 0x306c770828500c5 0x1ec04f80a5036a 0x2bfc71b8a0f08c2)) (q (w 0x2d2a031c013166a 0x31e20d80c7028e 0x17c142c6d91679 0x34347405f8016) (w 0x29fc02f841b018e 0x16fc59a8aff00c6 0x28542a18bcd1a6a 0x4c4c180d30516))) (q (q (w 0x11f4148847708f2 0x2545528a6f08c2 0x288c3018bcc80c7 0x1184148806308f2) (w 0x174c5e64063812a 0x73c28886ca818f 0x3d8469a825100be 0x31c054828b142a)) (q (w 0x30b421241cf88f2 0x18c06381cf0516 0x11841488479012a 0x256145866880c7) (w 0xbcc11989830499 0x1ec05281b4839f 0xcb423081ce836b 0x18c145809500ba)))) (q (q (q (w 0x9364c180d2839f 0x19942ef86030061 0xa2c02e82d50c72 0x73c12640318152) (w 0xa4403180950062 0x81c20d406388c2 0x3a7a0c7c18f0d1e 0x2bfc1c28ee10282)) (q (w 0x1f6459a870d14fa 0x5d20e7c0131c36 0x73c25584cf02ba 0xbcc196818f001a) (w 0x5a0aec6650b7e 0x540078d2310f6 0xd6c770418f8026 0x2bfc1c288e51ce2))) (q (q (w 0x81c70d8b350e1a 0x1dc40c7815d036a 0xbcc16a85bf0bbe 0xa2c56c805d0cca) (w 0xcb40188983049a 0x18c290809500be 0x11f423080130522 0xc6048847708f2)) (q (w 0x17e2da843116d1 0x19aa031c2791a41 0x177c53784390446 0x186c53e87d88123) (w 0x5765ec8664812b 0x20f43228333180d 0x57450a85410b3a 0x121c4818493120a))))) (q (q (q (q (w 0xa9c30d861f0c42 0x1c343ec8a7d1216 0x237c45683711c36 0x2d0a0c7c0130062) (w 0x191458582f309a6 0x148450a859d120e 0x1854249890502ba 0x237c1b8890b090e)) (q (w 0x240c4898013115a 0x38ea0aec6210062 0x20c417984610d2e 0x28542ce89070c8a) (w 0xdc448580130a42 0x6d601888df115a 0x29f40da8141133d 0x4c59a8aff0fb2))) (q (q (w 0x231c46f88ad06e2 0x73e0188913031e 0x37dc2cf8c070c89 0x19a4607832d06b2) (w 0xd6414a8df68517 0x4641928ded0cc6 0x2414145852114aa 0x57430f829b039e)) (q (w 0x1c343ec8a7d0c42 0x237c45683711c36 0x244c0c788c70026 0x20c20aec0311206) (w 0x63e290865d17d2 0x2f6428b8c2b1629 0x73c31a8907031e 0x304c2438493120a)))) (q (q (q (w 0x237c1b8890302ba 0x244c2d28013115a 0x3dc483415d8062 0x15a40ae40f799f6) (w 0x576018890d1226 0x1a456c81b5082d 0x243c53785d30b6a 0xeca0c7c03102ba)) (q (w 0x4c290843301ee 0xfbc6a540f79216 0xcb41118df70b3e 0x18bc31680f70cd6) (w 0xdc453785b5031e 0x174c00988ad11be 0x2a94018815d121e 0x17f470d879c81ef))) (q (q (w 0x63e1008f1682bb 0x13920dac3bb0b0d 0x98471d41cf8e92 0xa4666b8b348517) (w 0xa560bc817d0b61 0x1f6a15bc0130fa5 0xb5e22582d58e72 0x1f4a1b2c47d0c15)) (q (w 0x2aa43ed436784be 0xe2e293855e8703 0x2a4a1ddc7770711 0x347a1f1c20b16f6) (w 0xf9e0fa834f04ee 0xfb61a6834f0dcd 0x38ea1f7cae30fb5 0x8ac68943f18eee)))))) (q (q (q (q (q (w 0xfc4457441d845a 0x1f6a23cc8e10873 0x2774046447f9326 0x2b434585290d4e) (w 0x5d4029883f122e 0x5ac11d81310282 0x3cc07c80f51302 0x2de417d8cb10e1a)) (q (w 0x1ec47a88651036 0x358c130837d0cfa 0x7c44988af035a 0x283c3798a8a811b) (w 0x16fc5c18926815b 0x15842fd85210a6a 0x11d4056876d0f4e 0x3cc0b887f504c6))) (q (q (w 0x5040b7816b107e 0x14a471340ad8cfa 0x3c6c23a867d0ac2 0x2b448b8b290cfa) (w 0x358c00f808d11c2 0x1ec44988af035a 0x1ddc388408d9232 0x22bc0d68d6311c2)) (q (w 0x2b604681711126 0x1b8c0e583dd008d 0x1b8435684750a4a 0x11e33e8263047e) (w 0x12d402386a30e41 0x158400d83dd020e 0x10b429289b30dc6 0x246c48c867d08ea)))) (q (q (q (w 0x1b844ed86ad11ea 0x1fd4131823f1302 0x87a00dc893035a 0x2dc0e583dd096a) (w 0x26cc37185fb0ac2 0x19f423a842d0a4a 0x1e7437089db0d5a 0x2464131823f1302)) (q (w 0x6c17782f10576 0x98c11f86dd13c2 0x6b404680ad0fea 0x22bc47a88651236) (w 0x206a00dc8931ac6 0x6c48f404795f2 0x2366b184388037 0x1582056c0e50569))) (q (q (w 0x89c5c7410788ea 0xaf406682ac8397 0x1bcc1c282e905de 0x38dc13682670e2a) (w 0xc24432891b1c76 0x87e2338562819b 0x7c45787770199 0x3364708b4d0026)) (q (w 0xd2c3ec82bd0cdd 0xe141c4821904da 0x246c0a48e1b0e1a 0xab6323830910ca) (w 0x100415ec5290a15 0x5043488919122e 0x219400f881b01f2 0xc9408c88af11ea))))) (q (q (q (q (w 0xba4177829b0552 0x1f6459a89e1149e 0xcf41368921031a 0xe240c7832d0432) (w 0x219448d870d070a 0x3341e282ad107e 0x6c0098b4d11c2 0x4c70d801f115e)) (q (w 0x9c455b40cd969a 0x386c3868e3b162e 0x23841e280cd124e 0x2c62066c013169a) (w 0x18bc37342ad86a6 0x131e33e89188903 0x14d443387a5020d 0x9dc3738acd124e))) (q (q (w 0xc2412a827b143e 0x20fc49082330bd6 0x5c43fa847502de 0x7d453f44cf9232) (w 0xe546f183050dce 0x131c267801f0036 0x41a267c01f0036 0x382c29a87cf13b6)) (q (w 0x133c280c353124e 0x5c441f87f51232 0x33400f84c702de 0x2a944fd44c79242) (w 0xf9c10083530a4b 0x8041f385248ab3 0x7c2f5801b098e 0x121464c4525819a)))) (q (q (q (w 0x94c62b803d0acf 0x2744289841702ce 0x10f45528ac50b7a 0xa042928c8302b6) (w 0xc8c60d8d1f171e 0x131c100855918f6 0x7c00d85eb019a 0x1b9c60d8d2a819b)) (q (w 0xf9c125827b143e 0x8cc18482011346 0x3340d0801f0036 0x37d2263c4cf087b) (w 0x7d46b782d31bc6 0x1fd4280891885a7 0x19dc1a8883f02e2 0x7c2638353124e))) (q (q (w 0x2b3221ec43d1242 0x9c474e44c78332 0x22bc13883ba899f 0x4c5a6870d11c2) (w 0x10f41e24501887a 0x149604b8250878b 0x95406681a10036 0x14043fa83c51c76)) (q (w 0x10f44708b4d0026 0x10f40098b4d1c36 0x3361008a6e8037 0x16fc6c286f70c11) (w 0xf160ef81f50b5a 0x22bc1e287771e2d 0x386c38688e1003e 0x4c5a687db15c6))))))) (q (q (q (q (q (q (w 0xf1600d89230096 0x1c341e282550775 0x22bc48f85691c36 0x23845a680131242) (w 0x33400d89230096 0x6c491801f124a 0x18247018a94819b 0x95402389188777)) (q (w 0xf16170898c808f 0x11441f982d71205 0x183403d85bd08c2 0x3cb4716824f1b7e) (w 0x273a16bc01b1246 0x9440c6869107fe 0x6840d485c50552 0x16242d6861b0052))) (q (q (w 0x2b8c53e85870572 0x1f642c786e71326 0x36fc2b48b0f0fb6 0x8040fa8921152a) (w 0x238402382d703be 0x219448d8013169a 0x7c49288af11ea 0x334493801b1246)) (q (w 0xfb41ca4029923e 0x8040fa8dbf1e62 0x2aea21ec283123a 0x112c48c87351436) (w 0x11441f9883f1206 0x16f41a885bf08c2 0x378c58e860d00f6 0x3cb4716824f1b7e)))) (q (q (q (w 0x7c0148283087a 0x334493801b1246 0x11441f48cae8053 0x183432285bd0186) (w 0x38b41278dbf060e 0x7c141843d1e5a 0x246221ec01b1246 0x192c30584611062)) (q (w 0x1f6c57185ad0b7e 0x77c10089210ad2 0x6c491801f05ae 0x10f45a68013123e) (w 0x23840238621124e 0x3340148621087a 0xa65528925115e 0x248c2e984810ccd))) (q (q (w 0x7c37383570036 0x3365c7801e808f 0xb5e30682550871 0x372a21ec0290119) (w 0x206c17d84f30686 0x23d4432891b0a62 0x3b4c02e4343915e 0xd0c493862d0cd2)) (q (w 0x1b544498d6304b6 0x6c4918919123a 0x1c3421c84e70a42 0x24644c588311c36) (w 0x1760148d6308c2 0x249c29a8173107d 0x20c402e88e10096 0x358c00d89231232))))) (q (q (q (q (w 0x147202ec02908c2 0xd4409b83251922 0x149c29a8917107e 0x24646c388310a42) (w 0x112c1f9892708c2 0x26b439d87f5010a 0x248c025890308c2 0x9ac57c801c826f)) (q (w 0x1c8447086a304be 0x12d421083d1026e 0x113448c88311316 0x1743fa80850896) (w 0x1c3435487610e76 0x7c4818e1b135a 0x6c45788f51236 0x118401488931ac6))) (q (q (w 0x20fc1ad8208803b 0x24742938529124e 0xd4c018405d9232 0x6c491801f1746) (w 0xd9c47040318882 0x33209bc32d06a2 0x58c03a8199044a 0x130c29a883f026e)) (q (w 0x5040188519124e 0x139c02e89171776 0x7c418898b0a42 0x118401488931ac6) (w 0x11f43fa891d0ee2 0x6c491801d1232 0x7f40ec8046803b 0x7c53780bb138a)))) (q (q (q (w 0xc6552801b1246 0x9541498e830479 0xfb41828394808f 0x183402ec59f0dce) (w 0x11e71b8a0f008e 0x3374154877705d1 0x21c044825b04ae 0x1b7c15c823b0b12)) (q (w 0x167c48f86e7035a 0x6c49188af0b1e 0x38dc3798a0f124a 0x240c6b187db1326) (w 0x33647080291126 0x7f402388e105ae 0x6c491801f03be 0x240c01488931ac6))) (q (q (w 0x3343064047803a 0x341400e843d04aa 0x2a94023801b1246 0xdfc17440cd91c2) (w 0x109c3eb86590c26 0x8dc5a3844b0e3a 0x38dc3798e1b0f8a 0xee421c89ad0e76)) (q (w 0xae42c58589095a 0x167437381ad0766 0x246c2c7859f123e 0x247445788f510ca) (w 0x264c492801b1246 0xa44498d630fb6 0xfc209bc8e1124e 0x4dc306820984aa)))))) (q (q (q (q (q (w 0xc445788e1019a 0x7448180291ac6 0x33f400d89231a0a 0x16dc2df85bd07e6) (w 0x172018caa5008e 0x283448f405d8c02 0x3345eb8e82819b 0xc402e860d04aa)) (q (w 0x7c0238d050b6e 0x2a9400d8923115e 0xa44498903003a 0x1fd404280cc8063) (w 0x248c45782550526 0x11e01488930036 0x1740cc822d0395 0x248c023860d0c16))) (q (q (w 0x7c481801d0036 0x163c73b891e808f 0x248c45782090c1a 0x248400e89250036) (w 0x358c01887db1326 0x11c47080291126 0xa46b184788063 0x6c491860d04aa)) (q (w 0x306c7064047803a 0x116c5a28b7b064e 0x3184023828f07da 0x8ac0188029003e) (w 0x6c491860d0c0e 0x248a066c5a5003a 0x238209bc01b0096 0x22bc066813707e2)))) (q (q (q (w 0x183412a80291ac6 0x33600e801b1246 0x245c53681190a15 0x369c0b7832707e6) (w 0x8ec03d81df08b6 0xfb448f81ad141a 0x224c4578047051e 0x7c30682550062)) (q (w 0x283c00d8923138a 0x24844d687591c6e 0xa46b1801d019a 0x248423f8e76808f) (w 0x31bc3fa40cd924a 0xed4470808d04be 0xc43ed89930b16 0x22bc0d680470b1e))) (q (q (w 0x358c449801d123e 0x175c02e40318052 0x182c6d685b680bb 0x38dc507803100ba) (w 0x163c48f81ad019a 0x22bc00f801d008e 0x224c6b1801b1246 0x246200ecaa50052)) (q (w 0x12c49340298cf2 0x4c00d89230052 0xfec1c0401b803a 0xa62938830803b) (w 0x32a2018cd9f0775 0xfec286404794be 0x22c445688bb0926 0x23679d865880bb))))) (q (q (q (q (w 0x3365a884331731 0x4de27484ed0e41 0x359c2af86111845 0x22e20e5c67109de) (w 0x22fc0098209961e 0xe3c0aa8bb685af 0xc9400d81cb05ae 0xfcc45985210c42)) (q (w 0x5560ef88bf0a26 0x360c16bc1930371 0xd0e4eb820d0dd2 0x199c4608d530411) (w 0x72c4d38d8309ae 0x55400d83191966 0x3cc4088a790686 0x22fc45b8a310152))) (q (q (w 0xfcc45985210c42 0x10640ef88bb0a26 0x1d820aac43300d2 0x22f408385c11572) (w 0x26422887eb0c16 0x230406e867902d6 0x89c11089c1056a 0x83c10586830332)) (q (w 0x22cc290862102aa 0x77c45d851307e6 0x55621980690832 0x268c21580391965) (w 0xf8c714888c8397 0x174c74042098332 0x364c33382090396 0x2f9c6aa82b5194e)))) (q (q (q (w 0x1b641a9832501ba 0x159a104c17102d2 0x6641f18a891c52 0x3524456434393fa) (w 0xd0c0e5840f1112 0x1c3c1f985490752 0x22c4243851f13fa 0x2bd400d854b09c2)) (q (w 0x5a407980dd056a 0x1b6450481710fd6 0x20444478d030ec2 0x20d445985350cf2) (w 0x22fc10488c102de 0x22b456481548687 0xed41de851f0e1e 0x138c45c88b1090e))) (q (q (w 0x195c457854b09c2 0x3cc1a18325065a 0x1d84504853502d2 0x223c68187631436) (w 0x20d445986791022 0x82446088bf02de 0xcac7b9832682ab 0x48c285415582aa)) (q (w 0x117c56483f31162 0x28243a884e3076a 0x12c4604209914e 0x19e41c0c8bd0687) (w 0x223c2af89b30773 0x826104801a8777 0x223c4578ddd09c5 0x82445643e39022)))))))) (q (q (q (q (q (q (q (w 0x20d40b480f307c6 0x28240aa888f02de 0x22cc40883bb0ec2 0x157a104c1710fd6) (w 0x1e3c4ed88b31132 0x1c3c1f985b10a42 0x22e4203868f0ad2 0xcac0ef81550026)) (q (w 0x32cc42b80df117e 0x2a465d81cb1176 0x158a1ddcbd3143a 0x1e3c4ed88b309de) (w 0x6c45f85690b62 0x22e400984611022 0x28740e581551176 0xf8e054845f07e6))) (q (q (w 0x13bc2b18a170d31 0x4c45f88b307db 0x22c423088110036 0x82468d883487e3) (w 0x22c41f8816f0722 0xf8c3748ac90b66 0x269c718845f03be 0x1eac079803b1b06)) (q (w 0xf8e00580a9143a 0x174c4bc848513ed 0x230433585d90b66 0x22a4408888f0dca) (w 0x5bc0b681591166 0x2c458814702b6 0x95471883e3001a 0x2a44d188a704a2)))) (q (q (q (w 0x22a419989c282b3 0x3b9c28b43f18026 0xfc41418ac114e2 0x4cc6d38835018a) (w 0x9544538159081e 0x38c412889a303be 0x56605483e30232 0x2a942a386ed1bc9)) (q (w 0xa0c6868a710f1a 0x5c40a3820115aa 0x3400588b702de 0x14a44f1856087e3) (w 0x11841f981191166 0x102c1f880131162 0x4c441a8ac908be 0x56401e8c9907c6))) (q (q (w 0x223c4c544398152 0x10e44db88b31022 0x102c23083f10026 0xf422f8c991592) (w 0x56605483e302b2 0xfc633c85351061 0x2b3c65184d715d5 0x2c37481b715e2)) (q (w 0x23041f888b2836f 0x11840998835036e 0x117c64c86cb0a26 0x229c3748045007a) (w 0x56405483e30016 0x10e66ea8508836f 0x354c2b087610ea2 0x2f3468d88c11166))))) (q (q (q (q (w 0x46445b846109ae 0x22c409888351b7a 0xc7405482510036 0x504684803d1c62) (w 0xf8c0db81590016 0x16c42b488be887b 0x346c285875715c6 0x3b0c22d843507e6)) (q (w 0x9440ef831d087a 0x20d401e88b91c62 0x50409888b11a12 0x4640ac88bb036e) (w 0x566054800b07c6 0x440328af51679 0xeec0548f5f1df6 0xb5c374406582b2))) (q (q (w 0x19422f8069041a 0x31fc0ac83bb0152 0x3d7a032c1590152 0x19f41c041b782b2) (w 0xc54523833b0026 0x1d6c3a8869f0ec2 0x14a421c88b10a52 0x77c45388af1162)) (q (w 0x20d41dd813b0232 0x6dc1018857025e 0x1184459815900ca 0xb5e009898a825f) (w 0xb5c0b78d470411 0x82645380451162 0x2874459889902a2 0x2a445b8461025e)))) (q (q (q (w 0x4be0ac80650776 0x271215ec1230579 0xe2c45e88c107ca 0x5bc3f5801308ea) (w 0x1d8415e883502da 0x8243a18a09149e 0x59444c801b09c6 0x22c41da88a701e6)) (q (w 0x23041968ad28413 0x20d42948f031e52 0x287215ec8b31162 0x22cc15e812d0412) (w 0x215c0ef83bb114e 0x369c22e81590406 0x116c2d9840b07e6 0x1940db80a9025e))) (q (q (w 0x4b65528d7480cb 0x4be1be8333056d 0x5661de8f271359 0x6de009867d0771) (w 0x1d845048bf51171 0x157c23488508413 0x22640db82090ac6 0x8264598065115a)) (q (w 0x147c28d84bf1dcd 0x229c1f9807b0282 0x292471984491376 0x158c3b088b9077a) (w 0x82445884691b52 0x19445688b3036e 0x72c7a68bfe856f 0xaf60a08a2b1976)))))) (q (q (q (q (q (w 0x31dc05d813f0419 0x954230816b15e2 0x3cc4608521117a 0x2c2c5f08d8d1316) (w 0x26dc45c8159166e 0x22a441a82bd114e 0x1fac0b8809702da 0x8244588da9056e)) (q (w 0x22cc0db8065115a 0x292c2ad40658036 0x19445f41b78f36 0x157c3b7876080cb) (w 0x23619a808c8413 0xade23784731449 0x1a3215ece810729 0x151216bc3470692))) (q (q (w 0x124c2b643818846 0xfbc2d843b98d36 0xf8e290808c8777 0xf96161820517d9) (w 0x2b8c73b8b211c41 0x225c3ec87db0eea 0x15a44598f2d147a 0xd640098945127a)) (q (w 0x250c1f98193069e 0x88c1168229127e 0x7a4573870887df 0x22cc79682a7112e) (w 0xfbc466893d0ad2 0x64c19682290446 0xfbe4a183f3127e 0xeec2c786091c69)))) (q (q (q (w 0x1dd444b8d5b1cee 0x102e2b485b10f16 0xeec18886490c35 0x3cd44668045054e) (w 0x1e4434f89450816 0x15a42d8878b14fa 0x373c53a861a8817 0x102c4e0866b0c42)) (q (w 0x16c43c58a7d1166 0xfcc0ef8227044a 0x250c49e856907de 0xbcc6334225927e) (w 0x4c3c883950de6 0x7a40d683bb0b62 0x2e3c44b8d5b119a 0x64c0cc88b31e5a))) (q (q (w 0xfbc112893d0ad2 0x89649f83f31286 0x7a4788827901a5 0x2bfc49f83bb0b56) (w 0x2b1a205c045166a 0x102c59a888d0312 0xfcc13c82770026 0x11449f893d0ad2)) (q (w 0x6645c788cd054e 0x89445983ef0442 0x12cc4d2440b9286 0x102c44b81e90b62) (w 0x24f44668569008a 0x95411088b3171e 0xfcc4a183ef044a 0x2e3a112c93f0332))))) (q (q (q (q (w 0x1dd422943ef8332 0x1b6c36e818913c2 0x246415389a5035a 0x23340f488b3127a) (w 0x8a412a893f07de 0x24f2205c9430442 0x102c4a184398ad2 0x102e49f88971ab6)) (q (w 0xfbe114822107dd 0x145c4a28f1107c5 0x24a431084870cce 0xa9c733861b0c3e) (w 0x10e40c488b31232 0xfbc4668045166a 0x9dc00988e51286 0x8a4115840b04f2))) (q (q (w 0x2392115c225127e 0x1b141b7838d1756 0x15a4153893911ee 0x4c59a43e383d2) (w 0x186c1ca818907df 0xe52205c6210c72 0x239430484398c7a 0x77c362836f1282)) (q (w 0x25141f180d31e5a 0x22cc15380450cce 0xfba1f1c93d0ad2 0x368c1798aff072a) (w 0x89c796889701b2 0x15a420583e30b7e 0x64c459893d054e 0x36649f822b008a)))) (q (q (q (w 0x264c71a8b711ced 0x1c2400986ff06c2 0x24f415388970d62 0x8b411188b31e5a) (w 0x24fc0c980d9065a 0x199c71a40d98456 0x2e3c7998639044e 0x664009834f185e)) (q (w 0x3114483422d8326 0x6b42aa86df132a 0x77c0fa88971ab6 0x331c03d8a0c87c7) (w 0x241c1da845708be 0x23940d68555132a 0x3cb41a788971ab6 0x246411683e3171e))) (q (q (w 0x64c0cc88b3127a 0x89449f80d9119a 0x2d0206cc9430456 0x98411d4225854e) (w 0x8b663280f68457 0xf8e5ce8a011805 0x204c46c80fb07d9 0x12121f7c8cb119a)) (q (w 0x16ac47d440b87d2 0x18a221ec399073a 0xcd404686550976 0x2362229ce1b0f8a) (w 0x21dc54444799c66 0x342a0a1c0110286 0x271223fc289051e 0x2492240c0bb03b2))))))) (q (q (q (q (q (q (w 0x139c32244ad9b6a 0x12fe1ad8b5e8967 0x3342280c2051a39 0x15a404a4559898a) (w 0x24343a78902812b 0x156e4828913121e 0x1f822b3ca631279 0x37a4270458789de)) (q (w 0x175e3ec8a071616 0x38a2ffc26110cd 0x10dc6e240e3877a 0x186667c8848886f) (w 0x227c44e85511129 0xb422a8c8a31126 0x4c4d6864386e6 0x195613989408c93))) (q (q (w 0x20c2336ceb71209 0x340447246778a52 0x34f44bf89408d03 0x1a5e10085b68d17) (w 0x3c32351c7a50ac1 0xf5c39746a78096 0x222c5c68d588d53 0x3ec4e546b3808a)) (q (w 0x5c41418ac08dc3 0x4ec42d803d04a2 0x147c5c68517027e 0x145e0548ab3008a) (w 0x233440988c91af5 0xed433880450036 0x50457a8a1c8dc7 0x2acc28b8ce70dc6)))) (q (q (q (w 0xdc416889f708c2 0x3ec27145178152 0x282400d86e389de 0x233440985610ec2) (w 0x19c4022816f1a8a 0x2acc1da837105a2 0x1b9628b89f708c2 0x209c41488671059)) (q (w 0x1d9c50487a10dc6 0x19ac53685610ec2 0x95414184d71582 0x94c12889a3063a) (w 0x4e465e803d0036 0x19c464d816b1466 0x2acc1da80a912f2 0x5c428b89f708c2))) (q (q (w 0x1bde1b882d102de 0x25147888b5b05b9 0x250433580f114da 0x39cc49f8ac114e2) (w 0xa0c13d839309ae 0x268c18e831f04aa 0x350401e825304a2 0x2a433880450272)) (q (w 0x5c44fb84611566 0xe52381c93b02de 0x93c68a81f51e62 0x101e0e584068e0f) (w 0x1c0c50e803b0db2 0x2acc28b86e50dee 0x145e054837105a2 0x29c468a8dbb0061))))) (q (q (q (q (w 0x10c4387854914ca 0x2a40e58c990d96 0xb4c2a4870e8dcb 0xa0c53883251dce) (w 0x72c12986cb0862 0x1eac01d89a71b06 0x5c40548a650016 0x5fa0e5c16502de)) (q (w 0x2a41288a671b06 0xeac1d7848482ff 0xe4453281cb134e 0x5940b8817f0506) (w 0x2074370893682ff 0x59420341cb9082 0xf3437244078152 0x2b842a483a90762))) (q (q (w 0xe441a984070812 0x3400880df01b6 0x5bc0b8816502fe 0x20a20bfc37105a2) (w 0x1d8437187e10ce6 0x142c3aa8751140e 0x2dcc4a141cb8396 0x72c40f892901f6)) (q (w 0x106c21a8b8314da 0x9444d182831b9e 0xb441da803d0036 0x72e08c83f306e2) (w 0x2a946878c831bc9 0x315c14182010646 0xa0c1c884850756 0x1b2c21882011446)))) (q (q (q (w 0x4e465e81cb1932 0x5fc0b58a330282 0xdc4168817102de 0x5bc082417f8152) (w 0x103c209885b0f56 0x1eac0814105808a 0x232c5a98119143a 0x233423a883707e6)) (q (w 0x72e02287ed11ae 0x236c46485350ac9 0x72c20485e50cd6 0xe4441b88cd08ea) (w 0x235c13b825502de 0x235414087ed0506 0x1141b882d1020a 0x101e01c885a8647))) (q (q (w 0x233423a83ef0035 0x94c03489d7081e 0x235c05486710646 0xb4414087ed0506) (w 0x232a191c04506e2 0x11408c813b16a6 0x6c36683ee8827 0x19c419188cd08ea)) (q (w 0x1fb414188d70152 0x1141b882d10502 0xed456484c68647 0x132c37185470a92) (w 0x37406a82dd0036 0x204c3b08a1d1412 0xe4423a81070826 0x5bc46688370726)))))) (q (q (q (q (q (w 0x234460e83f30ce2 0x1fb414188d70152 0x1141b882d10502 0x35619184330a42) (w 0x103c20884070dd1 0x269c0c04407808a 0x72c2428253189e 0x28740b7840718ae)) (q (w 0xb4414082830152 0x354191843306e2 0x19c0b781468397 0xc8c06a81cb0a26) (w 0x2362033c37105a2 0x1d8453985b10ad2 0x19ac46d85350ac2 0x5bc4668461106e))) (q (q (w 0x88c6e788d31932 0x8343d5803d044e 0x114082885b11aa 0xfcc1b882d10ce2) (w 0x93c03481df04a2 0x183206ac0a900ce 0x11d422e88d7076e 0x103c1f7410588c2)) (q (w 0x1140dc8193041a 0x41400d80690ce2 0x3446681710fda 0x19c128824f01aa) (w 0x114054851702fe 0x1ba033c37105a2 0xcb448a8e611b62 0x1c1c6f18d991e7a)))) (q (q (q (w 0x35602288c71216 0x8042808d070259 0x336c3518866820b 0x37dc2638147922a) (w 0x95413d82770722 0xb420bfc90f1222 0x18a20e5c3711d96 0x341c25889050a9a)) (q (w 0x37dc00d81f5175a 0x378c36383050f6e 0x3c241968347072a 0x1d8c5048a1b1d22) (w 0x158413782690ec2 0x72c48a8cdb028e 0x2424338890f02fe 0x1fcc4308045118e))) (q (q (w 0x244440c816f107a 0xb4448381711a7a 0x2a94670414786e2 0x344c06a835302ce) (w 0x804483816f107a 0x41206ac045118e 0xb440a380d50722 0x35602288c706e2)) (q (w 0x28fc4318df31e61 0x36fc3838d150146 0xa0c2c2890b0096 0x114463837105a2) (w 0x2b846ba410581aa 0x10ec55280e50a92 0x1824431842b1b0e 0xd4c01a81670c1a))))) (q (q (q (q (w 0x344c125824f1c5a 0xa0c2c281050402 0x231c0b8816f01aa 0xdc4168804500ce) (w 0x356552855680cf 0x2df4082c59f0c19 0x16fc2cf8608828f 0x15843b18a1b0cb2)) (q (w 0xcb45be814708c2 0xdc416883790ce2 0x2a844bd41478a6a 0x6c44a84ef0dc2) (w 0x359408c81670282 0x20cc4078147072a 0x114445889702de 0x51e1b882d106f2))) (q (q (w 0x1acc0bfc54b1145 0x203c07d8bad090e 0x340c3b08a090a6a 0xb4444b816f1066) (w 0x72e338837906e2 0x72c207817f1129 0x3ec45285350ce2 0x5bc41988970036)) (q (w 0xde4407837105a2 0x225c407801b09de 0xdc4168804b06f2 0x356420786b282ff) (w 0x228c5d6854d090e 0x41c3b08a090036 0x228423a880f0ce2 0x225c0b887e902fe)))) (q (q (q (w 0x5fe1b882d106f2 0x14a46ac840f1775 0x20cc0bf81cb8a42 0x114445889702de) (w 0x5fe1bc837105a2 0x3ec2778d070aa1 0x21cc00d84250536 0xe441448897101e)) (q (w 0x2c4452814702fe 0xb4402283791116 0x51e1bc889106e2 0x225c40784ef1ac5) (w 0x1246b28a388647 0x2e546ac8b551a0e 0xc8c00d80fb1146 0x225c0bf814706a6))) (q (q (w 0x2244407816f1066 0xde416880671116 0x19e338804506e2 0x4640988dd31065) (w 0x22220a3c0451116 0xe3c6b2417f80ce 0x27346df8d608647 0xcb45db83911182)) (q (w 0x21dc1938be71b82 0xc8c45988bb14f6 0xfbe0088045114e 0x103c22882091161) (w 0x8243018394880f 0x2aac03788b1065a 0x358402585571182 0x19c42da85bf1a86))))))))) (q (q (q (q (q (q (q (q (w 0x1144538323106a 0x2a94459888f0c86 0x5aa104c8bf115e 0x72c1048155080e) (w 0x223c45788bf07de 0x204402288a70ce2 0x20d40b887eb1166 0x2aba0e5c64302de)) (q (w 0x22b20abc1570786 0x72e033817f0396 0x72c42b81551679 0x22b402288a70c86) (w 0x5aa0e5c06702fe 0x229c0e580a502aa 0x19c32188ad008a 0x374c45f415582fe))) (q (q (w 0x504458888f115e 0x22cc41a81550232 0x190c453881102de 0x556033804502fe) (w 0x19e0aa806700c9 0x55622f843108b9 0x11720e5c62f1cf5 0x1d3c47142098136)) (q (w 0x23b447588e111e2 0x23ac04a88f087df 0x30e204ac01311da 0x66469c44078a7a) (w 0x11466e685e50827 0x37e2280c3591a15 0x5aa28bc3a90c5a 0x15fc74a454b81b6)))) (q (q (q (w 0x155e1308e7e8aa3 0x34a2b2ca810025 0x4f4395417f82fe 0x3de02580f68bcb) (w 0x340a321c6a70025 0x19ec60146a38cf2 0x1ace33f8dc68d4f 0x41a370c3791349)) (q (w 0x19e41c541078cfa 0x145e1d885168717 0x19a10fc67d043d 0x2d8c03346e59a52) (w 0x1c0e52680668def 0x1f1a388c045153d 0x19fc7a0471b8cf2 0x10b633e842c8cff))) (q (q (w 0x19a38fc0111e99 0x3b9c251472393aa 0x1cae02287c28947 0x1a5a115c3730455) (w 0x289c5e6441d883a 0x1cd654180668e63 0x19a399c73300cd 0x1146c6449f893e)) (q (w 0x1d6e5958ba68e83 0x7c225cc4b900cd 0x11409741f182f2 0x236022808c825f) (w 0x8b21f1c67b07c5 0x11442f1422d8096 0x178e33c8b3688a3 0x39ba3b7c373132d))))) (q (q (q (q (w 0x441f247778736 0xdce1b98e5287cb 0x2c2a04ac2d10129 0xc000478b8026) (w 0xe10082d28003 0xb4e1be8013070d 0x23236fc3790dbd 0xc8c4c1408d8cf6)) (q (w 0x19ee33e8be08647 0x2172c20105c9 0x10d420d4001800a 0x10d62ba8588800b) (w 0x7ae4bc81eb08b5 0x210a3c7c1190629 0x289c74447918246 0x11044bf47a386a6))) (q (q (w 0x3a341f88ea88f4b 0xb5423547bf9316 0x262c0d98b0a8f87 0x3a34293881c8367) (w 0x1f1e2b1856109de 0x181a3f4cde5049d 0x175402f860b1cea 0x36bc49b481b99fa)) (q (w 0x20cc33c8e5c9067 0x72419ce350c86 0x24a4483893f1e22 0x8c26e483f9c6a) (w 0x206e40d8bb490a3 0x296c41b834511b5 0x137e1de84de90a7 0x218628d8ceb0a3d)))) (q (q (q (w 0x218e2da85510b79 0x217a09ac4110269 0x2382208c13f0276 0x4c4c5881509de) (w 0x1eb2432c46105a2 0x1eb6054845b134e 0x1eb4432c86511c9 0x222e0548ce710be)) (q (w 0x219650e8865134d 0x238407d87a905e1 0x27840d088c3102a 0x2a437488a90fb2) (w 0xb4400988650282 0x77c4c785608f53 0x23cc12988e50676 0x2b7c230803d0a42))) (q (q (w 0x369c564899912f2 0x23a400987a9081e 0x50446181190152 0x1ea643281331072) (w 0x175a432c0c502e9 0xb4400988e509de 0x2874470881501e6 0x222c3d4c7a90822)) (q (w 0xf443282509117 0x1ea428a87ad08be 0x2a40998411027e 0x104463a888a8823) (w 0xee2208c0a911d2 0x116c22e83f3076a 0x268c09c87808773 0x1ea607d88248f03)))))) (q (q (q (q (q (w 0x3ba3d6ce871221 0x322a077c1a1035a 0x22e2432c4c512ee 0x1ea626f84e10f52) (w 0x222e477846711bd 0x412448c46711ad 0xe64602410584fe 0x108622483998842)) (q (w 0x224e4888c1912b9 0x227e10f8a1709bd 0x3812450c72d0fa5 0x22962af856308ca) (w 0xc4402b821303e1 0xf5410d41f18626 0x1a6c08484e48437 0x98c60c48af8926))) (q (q (w 0xfec75948dd810a 0x1ce422748e187e6 0xfec22549038fb6 0x17d62e085f4922f) (w 0x11e00987df008d 0x279457d8ad719a5 0xbec47147df8312 0x9842fd491d903a)) (q (w 0xf0c0d8858c924f 0x1a64528863e8787 0x8dc0f749738926 0x8c090811d0426) (w 0x33fc2a985af10ce 0x29243a88a730f42 0x17042a787610ece 0x11043f888030d16)))) (q (q (q (w 0x84e1fd87f90a6a 0x2c2c3fac4ef0fe9 0x1f843fc85350cf2 0x84c524891692f7) (w 0x1a2c2a78ec90ec2 0x1fe429a84411006 0x8c352808a8427 0x1d84524844b19fe)) (q (w 0x2d4c2b08121023a 0x1844402408b87f6 0x286c28385ab0ca6 0x1d843b1875114e6) (w 0x1fd42af46a587f6 0x118430585bf0d4a 0x35a414187e10116 0x1fc43f5897b06f2))) (q (q (w 0x1fe429a86790fca 0x48c780408b8426 0x22c6be80130a56 0xbe40d3866e8427) (w 0x18946778c1103de 0x171440286150c22 0x196432b8121023a 0x293c57f8a1b0aa6)) (q (w 0x8cc59a87d90fce 0x4c29587fb0fe2 0x22c3f783451afa 0x1a320d3c7eb0426) (w 0xbd417c8ae503c2 0x79c04386de83c3 0x184607e8dee8427 0x10a620f84290b55))))) (q (q (q (q (w 0x7060e481c10b11 0x16261d987710e79 0x234a337c6790fad 0x22ea352c8d50ad2) (w 0x2a470b473d9ada 0x1f960f486e08faf 0x1fc661b8f450765 0x240a3fac73b089d)) (q (w 0xfec16880131a62 0x2ed23fdc8e311da 0xc42481c5d317a2 0x11a44c5497b8d3e) (w 0x24fc2b38cac92fb 0xd1442349819282 0x36ac48d498f92c2 0x15e42b9892b12a6))) (q (q (w 0x1ffc3a788009237 0x1cb471d49978fee 0x250435589448e5b 0xcc55e4999919a) (w 0x1f8419a83668067 0x7c46484ef1d1a 0x4c33c8e7886cf 0x2c0508efc9337)) (q (w 0x20c42f8808c8143 0x10744fd499d9796 0x268e747893c883b 0x1d5450380670f52) (w 0x13f40b78a6d0a0e 0x260a3aac4930c8e 0x2696168837100ca 0x6324d7c3bd16e5)))) (q (q (q (w 0x16442c987210c4e 0x26de5a787bc8c4f 0xde40428ddd0899 0x29b42b087611492) (w 0x11a433884fd02de 0x356c03381711ad2 0x26e600d89a50c8e 0x203c00d854d1145)) (q (w 0x35a423489b91112 0x5bc0b88d5b14da 0x2694033864709fa 0x13bc07d8d669373) (w 0x27161c88d149387 0x22e44128a591385 0x272e00d852709fa 0x204c46480fb1675))) (q (q (w 0x1fb42348671008a 0x114453852702e2 0x272c4d2801b077a 0x2a943f449cb80ce) (w 0x1fa61008ad50506 0x4b63f4809d0259 0x110432384fd1396 0x1fa64dc89a500ce)) (q (w 0x233403384410259 0x191c02284fd0fd2 0x69a096c9b9134a 0x5c40db883708d2) (w 0x19c33888d302de 0x26e400d812d11aa 0x23344648527134a 0x34428541a7808a))))))) (q (q (q (q (q (q (w 0x1fc3a881ef0a0e 0x1cd410a879d0106 0xfec54d88670e66 0x24fc4c487f911ee) (w 0x4b44dc8233008a 0x1a2c27e816f14da 0x19c22081710bd6 0x1c620dbc9a50c8e)) (q (w 0x45c03f80f501da 0x10c2cb80b9022a 0x6a05cc5750002 0x209c45d89650a9a) (w 0x15843b387a110ce 0x13f40b78a6d036e 0x17ac34582550ce2 0x191c033844102e2))) (q (q (w 0x377a076c9a5025a 0x34409481c7068e 0x17ec32c802300a6 0x141c14a843d0b5e) (w 0x286c67f89170aa6 0x29243a88a730f42 0x1143b087670ec6 0x4b44dc82330ce2)) (q (w 0x1a2c27e816f14da 0x191c22081710bd6 0x19c1fd8575134a 0x77c12741298b82) (w 0x2b8c48b85af00f6 0x17ac34589b90e72 0xfec076844102e2 0xa564d280670b82)))) (q (q (q (w 0x137407c8041021d 0x344090814b05ae 0x1f342a985070cb2 0x9bc14a86b50eae) (w 0x22cc43688f7036e 0x4a42a787f91086 0x15d475383fb0b82 0x5c409680670ce2)) (q (w 0x2694323816f14da 0x3440f7410f89fa 0x141c2d7802300a6 0x29cc13489170aa6) (w 0x1fe40db8a490ea2 0x2e7c726879d072e 0x1141fd85c10bea 0x29b44dc82330ce2))) (q (q (w 0x17ac34584fd02de 0x191c033844102e2 0x4b475381ef934a 0x1f345b58658887b) (w 0x3a9c17985c1052a 0x4b4338843d021e 0x2694323816f14da 0x7ba087c0ed09fa)) (q (w 0x207c41385610252 0x5bc536812d0ce2 0x5c42f5868b09fa 0x269432380670882) (w 0x137407c8c72887b 0x4840a582d701f3 0x141c32c81c701a2 0x21b447b81b70aa6))))) (q (q (q (q (w 0x1f343fc88431166 0xa542a786b50eae 0x19c41fd85c10252 0x5bc536817100ce) (w 0x43c27e89a50c8e 0x2142094c575087a 0x15ac08080d10242 0x19c3388b531646)) (q (w 0x18a404184988203 0x12c439083d31e1e 0x6de3dd85750bd6 0x31a408e814b01f1) (w 0x4041fa83fd036e 0xd1c0e3868d0d2a 0x1bc62486530692 0x11042f5868b0ce2))) (q (q (w 0x15d421e810f00ce 0x1ae447d88791176 0x286c3b08a490eda 0x200442486730ec6) (w 0x4b4094893f02e2 0x2694323816f14da 0x10436840f989fa 0x189c1ee85988083)) (q (w 0xbdc075871b022e 0x1a4c3bf868d05ae 0x15d434384dd0d22 0x123c1ee8bbe8203) (w 0x3d428483470222 0x43c08e8cf701d2 0x23ec43c88bb087a 0x1d443b686c10d72)))) (q (q (q (w 0x200442486730ec2 0x4b4094893f02e2 0x2694323816f14da 0x2d4a074c0f909fa) (w 0x44603383fd0242 0x22ec08780e90201 0x172435c88fb10f2 0x3e42f780410b8e)) (q (w 0x29b4339876d0d5e 0x44421e880109fa 0x5bc0948849127e 0x5c42f5868b025a) (w 0x269432380670882 0x3a417e80b881d3 0x1ae407c85c70bde 0x2004339876d0d5e))) (q (q (w 0x21e447d8849127e 0x29b409681291176 0x17ac34584fd02de 0x191c033844102e2) (w 0x2e621e810f134a 0x1a3416b80eb0165 0x450580f509ba 0x13741e0895a8003)) (q (w 0x1a341ca832d19ee 0x292400082f305ee 0x171c13786b90d82 0x36743b687610b92) (w 0x20043398a350222 0x23ec4a58849127e 0x2e40f788bb10f2 0x1a2c076843d021e)))))) (q (q (q (q (q (w 0x4b403384410bd6 0x191c0b78a6d02e2 0x2712000c4fd134a 0x25341798a3f1b7e) (w 0x3ec00d40b38506 0x258c0598a0b0173 0x2ce0b8894b1002 0x33746dd82b916fd)) (q (w 0x16bc6778a950b8a 0xefc12781df03ea 0x26e44d286470506 0x19c1fd81a7025a) (w 0x1be417b8ef681d3 0xb5c03785c50d1a 0x47426e80e9129e 0x154c03d80230232))) (q (q (w 0x4440598cff122e 0x29b409689b900ce 0x427e864702de 0x1d44524876d0d72) (w 0x69c1c5876114e6 0x22c40040eb934a 0x26940b8812d00ce 0x8c67b80e88117)) (q (w 0x32dc16b8cff00f6 0xdec45a88bd1176 0x1b045248a7301d6 0x11041c5876d0ec2) (w 0x4b44dc823306fa 0x13f4323816f14da 0x22c23481110002 0x6a074c9a500ce)))) (q (q (q (w 0xb5c71740eb89de 0x8c2e584dd0d1a 0x2c8c391842f023a 0xe8c1fa807116a6) (w 0x1b043b3811101d2 0x3ac33885610eda 0x29b4033808b08d2 0x191c4d284fd02de)) (q (w 0x5f4677887881d3 0x33fc47d40ed82f2 0x3b407480f9872e 0x15843b08a4914e6) (w 0x19c338808b08d2 0x191c0b78a6d025a 0x2122074c4fd134a 0x20bc41d87e30d7a))) (q (q (w 0x1be417e81148203 0x46408e80090d92 0x245c2a9807b0046 0x260c3806719fe) (w 0xfd4391807b0e0d 0x25344b180b30506 0x8cc1be80091176 0x4440218187037a)) (q (w 0x1ae402281710202 0x1d843a88a490eda 0x29b403384690ac2 0x3e433884fd02de) (w 0x158407587611492 0x40404580e908d2 0x26e40338671008a 0x5bc5368171025a))))) (q (q (q (q (w 0x13f44d28647034e 0x2e443aa40b38002 0x2694323816f14da 0x250c03383fb09fa) (w 0x6c059812d127e 0x2a546dd87068167 0xa0c03d824f03ea 0x1f8441488090dee)) (q (w 0x2cc40f8823104e 0x5c40b7812d1372 0x44d28647034e 0x64c0fa8f2c8167) (w 0x3e6323803081d3 0x1dfc2cd80430011 0x20c08e83d30d0e 0x1bdc3728cff01d6))) (q (q (w 0xdf447e89631052 0x2cc00089b90466 0x29243b686b90222 0x1d8453980ed0ea2) (w 0x40404584690ac2 0x5bc536804502e2 0x269433884fd0c8e 0x3e2004c067025a)) (q (w 0x4b44dc80090506 0x2cc2c789a5034e 0x250414180308013 0x4059858f0012) (w 0x26944dc812d034e 0x7d479840098c8e 0x27147968031947e 0x10e32383bf1b7e)))) (q (q (q (w 0x24014c6790051 0x22e2f685608107 0x11462c87bb08a5 0x3ae100841c8167) (w 0x36d44e640ed954a 0x10ac29a8965124a 0x5c40588943100a 0x2dbc45f884d06f2)) (q (w 0xcb42f5896d1afe 0x3e602288d9064a 0xc9407c83531afd 0x228a07cc04511b2) (w 0x35fc45f800306f2 0x23642f589550632 0x35fa001c0f9008a 0x11446c800317ce))) (q (q (w 0x2a240728bfe8007 0xde445180ed1976 0x25b40008935117e 0x19c22080f90006) (w 0x602288d90bd6 0x238412a8c550ecd 0x14a45a98395020e 0x1a2c4268805126a)) (q (w 0x5bc0b881411286 0x19c220867114fe 0xc6c18f81190bd6 0x35fc000804511b2) (w 0x25b410081528007 0x24d4372800912ca 0x5044a1884d100a 0xde40b781711146)))))))) (q (q (q (q (w 0x4640018d7f117e 0x602288d90002 0x24d456a86e512c9 0x250c08c814102ce) (w 0x5bc426804511b2 0x228c1418171100a 0x44b488bf06f2 0x249424389c28007)) (q (w 0x2429a89351512 0xc2158a2112da 0x20ac42682830b0a 0xde40b788a31286) (w 0x110402288d9117e 0x35fc000896900ce 0xe0018d7e81f3 0xc2080c0fb093d))) (q (q (w 0x3e414189550632 0xdc4478804511b2 0xc60008969117e 0xdb449a83f31719) (w 0x25b403d80090a6a 0x20140188be7049e 0x5c40568943109a 0x23c41418e2902de)) (q (w 0x19c33888bf06e2 0x44b4804511b2 0x66af800301f2 0x5c4055840f1b7d) (w 0x2f9c6838b8d1d6a 0x11bc5cb8c5e8007 0x1f141f884f508c2 0x21344028e1b18b6)))) (q (q (q (w 0x23fc0b781711056 0x159423f800112a6 0x25b44a189350a4e 0x36d43b5403197ce) (w 0x11fc001803081f3 0x5ac09c8011001a 0x2b415a813901ba 0x42568b0a8007)) (q (w 0x14a4018c9430aca 0x341c42689351286 0xe001834d02de 0x1b7c5a180fb123d) (w 0x3740b5807b0002 0x22fc45182f31aaa 0x250c2b281df0536 0xc18c882b063e))) (w 0x21f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,933951),(1,72844901917265407950274674),(2,1067481769178652810),(4,8389353535),(7,1026919682631073927),(9,1572993),(10,1026919682631073939),(11,657604719695413264),(13,86),(14,38689611206323248063561770),(15,1523798),(18,10847144907794660253719),(19,8634058130525808877772),(20,563003285842821182),(21,114363102257223),(23,117570471080877648846643206),(24,933980),(25,114363102060679),(27,837755300987322429),(32,82209907568657337927475207),(33,72846414577305448078499965),(34,516155),(35,579421832443650263272653307930),(36,1053962721006289067),(37,16980517057),(38,1139543211641249949),(45,247610677356250354299502420008),(46,856725237389638826925274611738),(47,8707921672962785812686),(49,1085470876840091821),(50,1433654),(51,639039),(53,105558955261975),(54,85837127731351193309552651),(55,37782916796574629567627293),(58,111611974123661),(59,93695994050526330417889302),(60,12765664863547799822362),(65,68725987041360),(69,38689795660256485684412464),(70,563009333223759931),(72,9335137998015013953709),(74,1053947873706115122),(80,113812004266123),(86,14161445043),(87,13208386729564038815782),(88,1135039060446134318),(89,174245343363429134513617616438640542883874),(92,3691192343),(93,1139543212648169648),(99,76473450479740094089068732),(102,8634071641874446803144),(105,11677450286),(106,132506923425997),(108,15704891488),(109,103366643605651),(113,103367400792108542871592982),(116,102816149790893),(117,9298240006267967332527),(118,1135039063264813231),(119,6272532552837344190503),(123,139104395919438),(124,4612199482117329707070),(128,255044967790932805511861952537),(130,132505111224489),(131,1585329197751697425),(135,72844901917268706820735090),(151,35738087718941),(154,8412701699742826209419),(155,123314123386405015691821122),(161,8634062628076712738963),(162,120410080764043),(163,3529523067207765513798879319416878),(167,1098997069824589993),(168,8670996655768945770638),(169,1139516821147631786),(170,113813212414094),(171,1740992017309407211618714185540408982871948857367444209681),(172,38689426653311919024750614),(174,4722875446807511941168),(191,11677581358),(192,94018043199622),(193,98416089710726),(194,124804368777350),(196,3416435),(198,14905419600110310195234),(199,792352656434416219274722394168),(200,96721149956649937485152312),(207,503638508409663170661393010583121042931746),(217,623984045235574551670631891006),(218,13208337187768711700553),(220,11275657350),(221,11678310534),(224,1612345298024603689),(229,1139542662825124021),(231,1932092074401251350),(237,76171219020309195453202601),(240,528168413846539287180160827843960281284642),(245,8744783628215493673102),(248,52174349017582079009859655311515041832),(249,6126025544605040431963892701560870),(251,1085463729074913426),(259,9335079442422288679059),(260,936862535235526801),(261,1053937981860438154),(262,1053944578930204810),(263,1053944579064422538),(265,38689426612764127604891659),(267,1666447868389384290),(269,3166841946426044148030950735741819418986127386),(271,1585329197751664719),(274,4722884429266077171738),(277,11142342363015744405542),(278,9335137998015148163150),(279,1080969473349263407),(284,34088149114895),(294,12886327342),(309,11806492703664235683857),(313,131948912320601),(314,2271877479334687806636249575604240),(318,3187019),(322,13892796555),(325,4722875425365827190831),(328,4722888963653842223154),(334,2028404386284037923462673126735878),(342,1139531115201519794),(344,103916332540050),(345,12483723443),(346,12081062034),(347,117269494288329120636485649),(350,72542670466868099532832912),(351,112443752373284640605765714),(353,129205167079563),(355,72846414644858892733243558),(360,12885426239),(361,1441187619047702576),(362,22482518078),(370,76170997623352613364146330),(374,116009685147786),(385,247607352773352924822072737816),(391,11677671470),(392,1414163272303001642),(393,1414163272303001626),(394,1414163272302936090),(395,1414162721943142426),(401,842274846822055999),(417,132504104173622),(421,2515266397298923014271456770277404),(434,1085497266461343889),(435,5111627777340887417804586217881647),(439,562985691509047338),(441,792357796324418884869007278127),(442,8892267506062434107567),(443,108202698242195238399959087),(448,307042983687451524422865059874),(449,11806479192865622130736),(454,19109924334234076596652248870003597359),(460,454634856505789181738788928763192979030086),(463,12952453136),(464,1085481323207188614),(466,14499591248083033849922),(475,15637995687),(476,515045623493276532892129493079),(477,4722848421910810181674),(479,16175112368),(480,12322888955985366491143),(481,13208332681419566800903),(482,7302553856236453104770742550421544),(483,827042477460455760500823244872),(485,62267059155462897364172935),(493,1139543212648267957),(495,1135020364117237831),(496,8412701699742960402574),(497,37783174906860530037088278),(498,129205166882955),(499,106115422871725),(502,316947410253449496662817054742),(503,13651644576717525745714),(504,563003285104476189),(507,70730204160226477888061574),(508,91277847263391892178780174),(513,12175256455500821782538),(514,12175328513094859710491),(515,139102919450829),(517,1080983221607956624),(520,986402130733948992),(521,139100771688618),(523,995415378242396298),(528,55497419007054343473973257905663180870),(530,1053956123936522411),(532,1630361895557537869),(533,1058448728716075162),(534,1855545175393804336),(538,1612345298226266150),(539,111611974221965),(540,128106058186928),(543,62871780364736984255660168),(548,1504246261309063238),(549,1504246261309063182),(550,1504246261309030414),(551,1504245711217672206),(552,1080994218401956027),(554,52780920676377),(565,100949475365900790123339790),(566,12987084341976249262157),(572,227061634433138),(576,1139543212648169641),(580,96768768565387),(586,14563156031),(589,1085496717980950733),(590,282280555275775397087943393298),(591,31133418919791602235334678),(593,14228807822),(596,121510666330258),(598,933977),(601,134155989352537),(604,34155954870290006558629910),(607,139100771729565),(611,1139542662825083061),(615,111225787599529899735916561),(619,130307833077937),(620,1058466323049865370),(622,14351864145614343323654),(623,12618036865563303231567),(624,1540279456911474710),(625,1540279456911376406),(626,1540278906820018198),(633,123314123386405014953541657),(635,247614909629780805311978291224),(637,981847947866824794),(640,9334903784443024310386),(643,1558296054712647754),(644,1558296054712647706),(645,1558296054712582170),(646,1558295504352788506),(648,13356040359),(651,139102919499964),(658,96768768655505),(667,2515266406971510306941989988876316),(673,1139536064882999453),(674,307042983687456028022492430370),(677,846779544618819726),(678,284755528881373902947058376729),(679,1585329197751697487),(680,130304208887976),(681,12765628834750780792858),(682,316947410622438421332469669935),(683,72544183090809514660061227),(684,76473561097148644541825180),(685,13651644576718465384498),(686,1585320401323098192),(687,1585337444088905816),(688,1585337444088905808),(689,1585337444088873040),(690,8657977441),(691,128650578780256),(694,1544785255830536266),(695,2150183023526277184971203076702218),(706,102816149790859),(707,648571678628700176),(708,8892357580805170102448),(714,24846642980786600741089406530492738447876611440646),(717,1621357445551554600),(721,9003092090641509187752),(723,63145347830456800377835441619514777626),(732,71032804635589902595661994),(742,277331515939561726010775109666),(743,307042076882487431396084695084),(744,13429788193594314162220),(747,542264285573855104046893350934),(752,132505379643537),(753,563003285641347101),(754,102814740168732),(755,38688024574640084908064782),(756,1135039063399170220),(767,111225787599529898595065903),(776,93694961032858202682998803),(780,916146356987535491015058538524),(789,1675407238955171892),(793,138554908508340),(799,12765561280206010277917),(801,132504976629838),(804,28724166703),(810,16107044953),(822,846816880928945627130434871318),(823,4612208495364301094974),(826,1085497266528444561),(827,4722803382066648432669),(829,508960090113040446),(831,11806479219254303776797),(832,864776898751496253),(833,8633918497494601515146),(834,120409074057386),(836,1630433364417462346),(837,131955220938833),(838,14315123789751604543522),(839,113813010628742),(840,14942159955973048975366),(841,15089733908562725388294),(842,15089887040847405711394),(843,1062978719843836079),(844,12618090910408166268950),(845,12618090910408166268998),(846,11621863147636018077725),(847,3547451),(848,8707921672960638042284),(849,1585335794821431325),(850,1053944575104409658),(851,1441220604597854264),(852,31738066265497961972989986),(853,563012080190840879),(854,3514641),(855,3547409),(856,4722848401019082522671),(857,1441214007528095791),(859,3514649),(861,3186971),(863,3514653),(864,3547421),(865,14499591230488700059682),(866,4612194984015730008106),(867,14794739135668052885538),(869,70730204160225930346872970),(870,120960977100942),(871,10884029392041627942946),(873,11031603344631304355874),(874,1085492868750647441),(875,797233348962942992),(876,1237131),(879,4722830383870988599310),(880,11142297321521979711530),(881,12618009843414642122777),(883,98967590600790),(884,8633913992245169733770),(886,1139544860908855483),(889,3547447),(890,990912328102002771),(892,10335928343),(893,4722884429816101527578),(897,3579064705553996587022),(898,9298086840439994327101),(899,68915893003516213932130446),(900,11585037196439035723823),(901,80273610948709),(903,120960977617083),(904,32340979549720044529565710),(906,3547457),(907,14647165200672710262850),(910,14942313105852063088706),(911,8634062628076712550547),(912,15052993570294320398402),(913,3579082722151529324558),(915,284758551601733291994249576486),(916,1080944184179867760),(917,11806492703664504242205),(918,72541969292404120854446136),(919,31738066224965565326655522),(920,1139540462124204220),(924,3481935),(925,3514703),(926,128650578780214),(927,130305953980587),(928,436884901942657053),(930,139102919286941),(932,3514711),(935,111829881547431942942285874),(936,3383643),(937,2842935),(940,3514715),(941,129207784661197),(942,1630361895557636173),(943,1139544861982597307),(946,132505044328583),(948,114852675792881974466011165),(949,563003285842886718),(951,38688024574640084908064806),(952,1085492868750647503),(953,11585118278274758623261),(954,3449191),(955,2332724718724998253256490438705158),(960,71031734548770148404281482),(963,11437733460926311882774),(964,14020088508102268911676),(965,864744460943818814),(966,134702725243050),(967,1414215499172503594),(968,702614324535320603),(971,277331515939597768003812868140),(973,100949254004974105169363023),(975,13355960682153647882282),(977,9334921798841533825192),(978,648580475191435343),(980,1540279456911474767),(981,113810661916807),(982,1080977167783485511),(990,12483674158),(991,9297861645066738204734),(992,1026919683100868776),(993,316946806011882599434980302862),(995,106394770266955611009376336),(996,576493741612023834),(1001,576496490592567344),(1002,71032804635591001771557038),(1003,1053962173465092266),(1004,28186771518),(1005,28455206974),(1006,316947410474810426097557692478),(1007,8458391268877788209022059355234330),(1010,91277847448039477437923375),(1011,38689574245281106435366974),(1016,8670996655769617293516),(1018,1932087675817869326),(1021,8634058116773255315470),(1022,810742502202146832),(1030,80273610948632),(1037,626470506330030860124707995828),(1048,576514084792041534),(1049,9298212975323011620939),(1055,623994323983066660770618523690),(1065,1135009371148263485),(1067,80273610948662),(1069,837749804301860922),(1071,864771402066083904),(1072,120410080493714),(1073,1058470170803470504),(1074,8892375604000712237256),(1077,8043483057952845250653),(1079,7084252354570109820987),(1081,8633923006042299809964),(1083,1053958323832209555),(1085,576496490189807633),(1087,4612194984014522073136),(1089,120410483581133),(1091,1135006073687965820),(1093,8855365002463449587776),(1094,9335151511563211866289),(1095,53332287078425),(1096,8855274878243026100282),(1097,4868288370025719521417251082592270),(1100,6510288950),(1103,34155954870290006558785615),(1104,72541969292404120854446140),(1106,8276094666767776804783863443873858),(1111,103367400738063147178860569),(1124,102261091672122),(1134,279805581928444819058503049233),(1153,76473450479738995382894798),(1165,24832065637),(1166,981890277923299383),(1171,111225898279994890608189487),(1188,98967590600806),(1196,284744949599716521441556217878),(1207,783705507583754289),(1208,1914089222441812010),(1209,284754017687192385712879280150),(1210,100949475365906288218857546),(1211,125359158403281),(1212,113813011112078),(1213,1950091627960090666),(1214,4722803380417313882129),(1215,927820695659610193),(1216,109417084915129651072598090),(1217,12886327359),(1218,13577312604388730871887),(1219,13429788193594314154028),(1221,576514084523606078),(1222,108816532138533191453835302),(1223,1134992874849968189),(1224,1080943082252017745),(1225,3481959),(1226,38689869460746876463071270),(1227,916146359275057856943535570960),(1228,9298239979321207300143),(1229,1053913238821748833),(1230,316950433158321367939996434491),(1231,7505387898412236316570225952514146),(1232,4612194984016132833342),(1233,6845833303),(1234,1572927),(1235,936862533691826311),(1236,1441214007528063023),(1237,8855419025868775497821),(1238,28723642430),(1239,284757342270103324890753482774),(1240,8855301932278463569979),(1241,1585329197751664657),(1242,15839617194),(1243,12483674175),(1245,12322888959833724805134),(1246,1661884893925785638),(1247,1062978716488294539),(1248,139104596893867),(1249,29319845718422571830403097),(1250,8412584596256037658792),(1251,7490080713748104462364),(1252,1139543212648317130),(1256,80273610948694),(1257,594282251329500161835642519694),(1260,11806492703664571375664),(1261,3514721),(1262,34155733486838174628380719),(1264,3449143),(1266,3416379),(1271,80273610948704),(1272,19084608424911073897227272737965378333444705984738815713230877),(1273,3481903),(1275,114363102478511),(1276,78621524475950),(1277,9298240006267967209642),(1278,120410617782426),(1279,960671695881713977011655163933),(1281,12766061192959392145434),(1282,16980418780),(1283,3449175),(1284,3383639),(1286,4722830383871055749134),(1287,3547439),(1288,21435890738124688538264389997746659345),(1290,1139536064883155144),(1291,2892119),(1292,123324084749816303177859122),(1294,113811198787734),(1297,113811266068650),(1298,14315123807345938333762),(1299,16980418748),(1301,120409073827982),(1302,153521189446297461233054695446),(1303,102814740168794),(1309,96723363286691964153946159),(1311,1085473625686343855),(1312,2580791),(1313,18136064257745605194104854),(1314,38688024574640084908032014),(1319,3416411),(1322,38689869393186286123597850),(1323,981897975645864011),(1326,837755299443515453),(1330,6936818041062713122950),(1332,132505715417264),(1333,8855414550312466382990),(1334,138553096110173),(1335,1139543212648317098),(1336,131955691233424),(1339,11806492703664302841873),(1340,1026942225639661710),(1342,3449203),(1343,103366643884202),(1346,13208332681418425950255),(1347,132502963200105),(1348,8634062630277010899082),(1351,119852807610407),(1352,1053947873639292992),(1353,10335928459),(1355,76171219020335036056862892),(1358,2744635),(1360,113808983547975),(1361,76473450484243694387601553),(1362,227),(1365,9298145413631751454874),(1366,869297544030929050),(1367,16616688715103144019930474951534026758),(1368,2170465435547780508135207559380998),(1369,113813011087535),(1370,139104060383445),(1375,14698537099),(1377,6272586602632224104499),(1378,129207784136843),(1380,1058466322848465038),(1381,8892393606303452627088),(1386,1058448728581857422),(1389,13651108582383788974135),(1390,52780920676407),(1391,9335079442422691348680),(1392,990912328639144083),(1393,3481963),(1396,14161207430),(1398,130303873360014),(1399,842269349196808334),(1401,96218677321870),(1403,8633913992245169840270),(1404,436884901674221593),(1405,11585073225236054728730),(1407,3416427),(1408,7708172398800220013494626989596701),(1409,11806492703664504217625),(1410,1139539913039519898),(1411,16443400338),(1413,576514084792107070),(1414,4722780864068645797914),(1415,38689869460746876731506730),(1416,4612122917624525439038),(1417,2028466290842674116885172300431366),(1419,11806479192865823457309),(1420,120409141239986),(1422,1085497268139204777),(1423,38689205292383034577305622),(1424,13356005721448725102666),(1426,12765709902292852490266),(1430,1139539913509298381),(1431,13577312604388663763017),(1432,7261726632732959085979889155498082),(1433,95663350464535),(1434,27918336062),(1436,132506990485703),(1438,113809789468811),(1441,4722645736836559159318),(1442,114363102478471),(1443,122105197422654854925770786),(1444,9335151511563212128460),(1448,114363102478536),(1451,542278793643060787966204633110),(1452,8670987648019868237962),(1454,8892393622247982137551),(1460,8707921672962785788108),(1462,986394433817034909),(1465,34760011924705551143452694),(1466,851278747542053002),(1467,62266284428242797739458694),(1468,11806425149669825175577),(1471,8412526041763293757582),(1472,38689020838445948128845853),(1473,1139540462862344379),(1474,106114683740217),(1475,12175256455500821782571),(1478,120410617757883),(1479,103366643843242),(1481,1053944571010342955),(1485,9335137988667957174448),(1486,11437499272096421175318),(1488,129207784521837),(1490,1139544860908806301),(1492,76171182131347190535807180),(1494,12618009843415447429145),(1496,98967590600800),(1498,76473450479738995181469900),(1501,120960977551547),(1504,111225787599529900205940815),(1505,15839617226),(1506,76473413581748347780825288),(1507,9335115476168116633800),(1508,1085496718383251629),(1509,68723839295536),(1512,1062978719844114637),(1513,102814740168758),(1514,132506990485680),(1515,1085495067505336465),(1517,1504253408134668358),(1518,8296332496021207130562548075782162),(1519,120960977182803),(1521,13318999609771288756258),(1522,76473192009122789901680778),(1523,1139516821147566234),(1525,12685041810),(1527,102815746965650),(1528,9335137988668561154249),(1529,120960977633482),(1530,103367400792108542938767439),(1532,70729097265498520244568235),(1533,1058452027854921882),(1534,4722803382066648408093),(1535,8634062628074497917066),(1540,93694961032856553415557145),(1541,18777536205649432948052211607441383438),(1542,1441220604597854256),(1543,139102986395829),(1545,4722888963654916128830),(1546,138554908508349),(1549,103366643761299),(1550,8412584591307564245134),(1551,139104597278893),(1552,130306826453197),(1555,1777869),(1558,1139544862318100653),(1560,102816485294234),(1561,1139543210836074669),(1562,119310971953354),(1564,120960977592525),(1565,76473229087284912872612040),(1566,8670987639222433071242),(1567,262473514573395310948597170186),(1568,13761568335255637671942),(1569,1139544861915488429),(1571,153824247165813226898073070772647151149090),(1572,4169450602750334599185),(1573,12765664862997775466522),(1574,13651153627726985224245),(1576,129206508961931),(1579,121510666248348),(1580,123616834470152191827386402),(1582,35365286459720864111280180),(1583,517250467903342506548398626695164291776578),(1584,9298244509318241714379),(1585,76171219020332837369405644),(1586,9335137998015148269772),(1587,11437499272096421175334),(1589,76170370280882236046180414),(1590,13355924648406880313355),(1591,114363102445713),(1592,114363102011463),(1595,132502896590993),(1597,1058449279075868826),(1599,96218677100678),(1602,896312544523829383),(1606,9335137989768072790221),(1609,120960977551507),(1610,1085463728604979342),(1611,120411087610010),(1612,114363102445743),(1614,96218677100583),(1615,9335079442422691332250),(1616,1540350925771309078),(1617,70729023428980979902242951),(1619,16443138194),(1621,15975159617400802197518),(1625,98416425255046),(1626,1085464828720677008),(1628,27586958531725566733702461551460960173513735553030),(1629,102816082509963),(1632,1053944573828915243),(1633,8670956116773820547210),(1634,6442983481),(1636,869297543829471378),(1638,1058470171944542378),(1639,2089335797133173826439968242941962),(1640,9335151499467107565724),(1641,111829918476942290041921591),(1642,112443752373284640605503538),(1643,1878064824006098994),(1644,4722645732437975711782),(1647,16443482301),(1649,1080926589241925649),(1650,277330306792417224490123542568),(1651,120410684416142),(1652,139102919409821),(1654,6442836007),(1655,13355924648408021327914),(1657,8634058074443668545626),(1658,14564253830),(1661,132506990543049),(1662,129207784546474),(1663,12322906976431257542726),(1666,1085496717980573866),(1667,120409141239978),(1668,8634058125027579388042),(1672,2744631),(1673,1058449279075877039),(1675,8412526042313250930856),(1676,1139543211641364653),(1681,864790096045736000),(1683,113811198189643),(1685,99517547561103),(1686,864793943195304000),(1687,986399381686542483),(1691,59485224696296469153607600217912557602),(1693,1139539913509036205),(1694,1080977169931051089),(1695,1135026963334570077),(1696,85221144526906),(1697,34156139337730742043402257),(1702,101716638163114),(1704,12765583798204147130397),(1707,806229005225246854),(1709,11677728831),(1712,131953073193023),(1716,95667175809040),(1717,139100637470891),(1719,9335151511563211866284),(1722,71032730812578761746538634),(1723,864790096045735999),(1724,1058470170803527855),(1728,15385147569556775780426),(1729,96768768532615),(1730,139104060137653),(1731,117112015798416),(1733,7302553856236453113800483941245000),(1735,8633913992795529773222),(1737,1139516821147680944),(1738,1896078671618916402),(1740,1139516821147615401),(1741,1139544862318485692),(1744,990912328639144093),(1745,13355929156955920621615),(1747,1058466322915647630),(1752,113256207949902),(1753,128649974718551),(1754,7651139671),(1755,1139516820946280621),(1756,96768768655499),(1758,8634058125027780444298),(1759,1135039612953428137),(1760,1135022565288525917),(1761,1080977166776803382),(1764,132506990534857),(1768,869297544769167533),(1771,10334953487),(1772,138554908500148),(1773,120410617364573),(1776,134154915610729),(1777,106115489980585),(1779,120410617364555),(1780,120406858768467),(1781,100949106403997718168084494),(1786,1026919682631098536),(1789,113254932537383),(1790,37783101309046415067316241),(1791,1085463728806281351),(1792,122408351372412926619615298),(1795,12987070839973862924305),(1796,1058466873409659027),(1799,70729798237268071574225031),(1800,1058466322915647623),(1804,262473514573395310948597170203),(1805,27717009470),(1806,932341891634348167),(1807,576496490592567352),(1809,76171218808635065097347241),(1810,108202661326189092844003375),(1812,1085473625216540847),(1813,76473450448211049077776560),(1814,128104917229738),(1817,27717009467),(1818,16913399937),(1819,28992077886),(1821,576496490592534576),(1822,797207507151339576),(1823,79169199742992),(1824,1134975280180830263),(1825,1085496717980688557),(1826,62126769537071),(1827,9335119933581074186256),(1829,7600923328665922953231),(1831,8043483056850581823504),(1832,9298140877039728304144),(1835,4722803382066447106074),(1836,1103507265045233832),(1837,262473514573408822846990909467),(1839,37783175050993312379519038),(1841,1139540462795194525),(1842,1080962878159519856),(1844,594245071879327059109264850984),(1845,9298244509318241558704),(1846,122407096840672632358789126),(1848,8043645193034236928064),(1849,1026919682966642856),(1851,108203104088588605979025455),(1852,1053948423999193194),(1853,9335151511563211907253),(1854,8596691704486682132559),(1855,8855491099955487432747),(1858,15200680128819680215100),(1861,9298239962829606887517),(1862,138546787393625),(1865,76473450479738993033724076),(1867,927820695726727249),(1868,9298212957725321977899),(1869,8855504605810728960144),(1872,8670987639219748421766),(1873,8855139796093801996316),(1874,8855328947281171587153),(1875,15704342617),(1876,85768417255452),(1877,7600842265527267221642),(1878,1053939631262097546),(1879,8855419053355559501905),(1884,981870487519322139),(1885,9298028311794029068460),(1886,131954348261404),(1887,1080959577744998449),(1888,76170370064718250629636177),(1890,15975362285431414972430),(1891,1414234198319259698),(1892,34156102444244244965580829),(1893,1139516821147615407),(1894,1080966725309087856),(1895,12987016787981838704669),(1896,1139531116342124698),(1898,203417369329699),(1899,76473450479738993235148974),(1900,121508921319568),(1901,626468388938715869480406302854),(1902,113262583144512),(1906,109412029908202684592807978),(1908,71032804604059206840533146),(1909,932341339932147846),(1911,16175112400),(1914,932343540901691539),(1916,76171219020324041007947980),(1919,113809789468807),(1922,1139543212648112304),(1925,79167991635984),(1926,138552290582606),(1928,1135039063197065312),(1929,1932106369059225679),(1930,842269349062525062),(1932,131948911910951),(1935,1056882),(1940,27808651491857247890653213),(1941,12618036865013211848726),(1942,96768768688296),(1944,8412584594056276205740),(1947,1508776250423607376),(1948,936859786455957582),(1950,1058448728514699406),(1951,4722848400468722704410),(1953,513463688196710448),(1957,1860035030454779926),(1960,864759854173741120),(1969,1080925487582617655),(1975,103370241563672097019396151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526951 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x466c81ad12bd 0xe5412a8111917e 0xc644a18565021e 0xe451800303be) (w 0xad416681710579 0x3702087c00317d6 0x77c083816f17ce 0x5c44028263047a)) (q (w 0x26b471b89db141e 0x5ac4a1807b0aca 0x43c09c80dd01ca 0x228c000800312d2) (w 0x43e0008e368007 0x25b208ac1711009 0x14a429a8935055a 0x213400189430062))) (q (q (w 0x77c5ac400382de 0x250c6da89b2822f 0x276c0258969022a 0x47678f8001135a) (w 0x25b44a1800101f1 0x30fa07cc935023a 0x2c2c257849d000e 0x2ff46a8846f08e6)) (q (w 0x213440285291702 0x1d644a9816f02e2 0x1272003c001135a 0x3cfc58584af054a) (w 0x2ff46a8846f08e6 0x213440281230a52 0x22fc4a9816f02e2 0x1c00089ad0eb2)))) (q (q (q (w 0x236445180f9126a 0x1e4a18f1f0006 0x21345fe81711d2d 0x1c4a1844102de) (w 0xc46c89351e3e 0x1594256898a800f 0x12b44be40f98002 0x15940008171100a)) (q (w 0x2a943ea411d9286 0x474489800312aa 0x7a40884007800e 0x25944a1856511b2) (w 0xc5c0a683108223 0x1f40b7829d109a 0x9644af86df0102 0x2cd44f2811104ba))) (q (q (w 0x23fc4a180310aca 0x7a445f800112a6 0x228c00388d912ca 0x3022001c1150006) (w 0x22fc4af82fb035a 0x408786f3124a 0xc47880131146 0x119439040039056)) (q (w 0x13cc585898b0a46 0x1e4d689db08da 0xc612d83011c75 0xfcc2908f370895) (w 0x86a03ec51f0a32 0x178c1f88e1f0d7e 0x3392040c535135a 0x32d2087c1c907b2))))) (q (q (q (q (w 0x23c2088c251192a 0xa0c021411d870e 0x11841f889428087 0xdd400141218002) (w 0x954141811c8253 0x38dc38a81210252 0x3c7c001800112d2 0x25b446c884d0676)) (q (w 0x250c29a8106823b 0x386c5e587610dae 0x48612a80030002 0x46409181511269) (w 0x3c7c090412992aa 0x3a12090c96d109a 0x1f24094896508f2 0x93c0ef89430a6a))) (q (q (w 0xc054811d0242 0x2364426833b1e3e 0x14d44a1411d92da 0x19d2090c96d0f12) (w 0x19642308e970b7e 0x25a44a1853507e2 0x259470d87c50242 0x3c7c4b680030002)) (q (w 0x1e5c0c58c5c8243 0x19642328463096e 0x1f142b086a30cae 0x23fc70d85350ec2) (w 0x21344a189130002 0x4a423383f08253 0x213419d80011286 0x47409085a51226)))) (q (q (q (w 0x25b446c884d0676 0xd5c280411d9e3e 0x4a678280c68243 0x4b65ea87310c15) (w 0x11320a6c1f50825 0xa0c671418789aa 0x62e00188f10dae 0x61e33d8467030d)) (q (w 0x69e22f80690d95 0xf3434780691b79 0x63c35388d8836f 0x22fa0c7c0030002) (w 0x18344b441ef9e86 0xed42218f388437 0x201212ec3f308c2 0x119c23a89130412))) (q (q (w 0x3a5a104c4610006 0x48428b8b9b012e 0x162c0d082c704a2 0xecc0ef85af04ba) (w 0x17744b2895f1e5a 0x2ec306859d0b7e 0xc4aa81050c16 0x1f6c57187d90eea)) (q (w 0x3e423080010aca 0x162c4af412184aa 0xed404d82510342 0x11d41048913100a) (w 0xc090896908ce 0x42b287d90eea 0x86a090c25501f2 0x1184090858f0be6)))))) (q (q (q (q (q (w 0x4860f7825501f2 0x6347008c5f1615 0x2014132847308de 0x9442a8809b0572) (w 0x22040d081bf0496 0x386c3e2895311fe 0x4844b680010aca 0xc30585bf020a)) (q (w 0x3e423081ef04aa 0x86c015858a8437 0x42b287d90eea 0xc306858f12be) (w 0x7bc12a80f908c2 0x257c1de89248057 0x149210dc02b1226 0x3a5c10d858b0342))) (q (q (w 0x18344af858f0056 0x42b287d90eea 0x7bc12a80f908c2 0x2cc46c402b8006) (w 0x63c07588bf05ea 0x2a940ef85af12ca 0x26c22d824f07e6 0x11d42f88913100a)) (q (w 0x25b4015896908ce 0x22040f782550242 0x386c386800312a6 0x42b287db15c6) (w 0x10fa000c0f908c2 0x64c0e88173086e 0x26c22d82510a22 0x408a88f08057)))) (q (q (q (w 0x27141ae811c8137 0x89c2a88f31147e 0x1834082860b1c5a 0x191c04d847512d2) (w 0x62c230800312aa 0x26e00088f101f2 0x824489802b1009 0x12c4b4846708ea)) (q (w 0x1184001809b12da 0x447880f90316 0x9441db845c8003 0xae09480ba8007) (w 0x250a001c0030c19 0x163c73540018002 0xa8c248861e8137 0x1e4c3ca84dd0e2e))) (q (q (w 0x71c2f785d10a8a 0xf4c02a8023043a 0x283c057824119b2 0x6243ed89931c6e) (w 0x15a41dd8423166a 0x20b4004881c8167 0x3e616a8cfe81d7 0xc4208ac7b9057d)) (q (w 0x4761538c67046a 0x20b433e804b1051 0x1e440e41218cf2 0x41c3b081410ea2) (w 0x4a608c87e10002 0x3344538878108b9 0x35e4289841702ce 0xd4c63d815b158a))))) (q (q (q (q (w 0xd4c6b78aa50dda 0x1e8c31782830502 0x5360a68ecb04f6 0x56e45e867d1165) (w 0xe52090c121103d 0xd4c20982211ad6 0x133406b80f082e7 0x3c618282dc81af)) (q (w 0x7540ec84c50c89 0x3c43d18cd11b32 0x5bc1928b1901ae 0x2e342ac40d786a6) (w 0x7540ec85b30c8a 0x1e8c5c780ad1b32 0xd4c6b7875f02de 0x5c474d418b8096))) (q (q (w 0x62c0ca82cd1b26 0x35e025875f01ae 0x151a0c5c4d916ed 0x44105818b17a2) (w 0x329c056831f001a 0xf2c0c0418f8996 0x59c0b28c571876 0x21cc58c82c30272)) (q (w 0x75c0b8818f064a 0x1e8c5c78d99039a 0x35c317865d0996 0xd4c5138aa502de) (w 0x2a3a06bc173029a 0x5961488cd90926 0x63e499867d1251 0xc3c0698147112d)))) (q (q (q (w 0x22646a14147912a 0x356c6b08d6906f2 0x20742948128839b 0x4a632a84ef1d52) (w 0x7463f08c491051 0x19f46248f0b19b1 0x7ac345854c83ab 0x75445e89331356)) (q (w 0x6c000812903a2 0x1a2c46e41298b7e 0x250449e81eb120e 0x73409488b30ff2) (w 0x5bc58c8167028e 0x18b4000804b0036 0x289c0ef85bf0dda 0x1e8c6cc828d04aa))) (q (q (w 0x5cc43985b3064a 0x303c5c78b83029a 0x241a094c35301ae 0x22cc3fc894111ba) (w 0x51e3458897127a 0x63c36d849319ad 0x19c0bf8165047a 0x5ac5bb807b0882)) (q (w 0x147400d80010536 0x4406d820b0b66 0x329c056831f001a 0x77c12a828d0252) (w 0x18843d18b8f1b32 0x35c3768b83181e 0x5cc0a683530096 0x20a407d88bc81af))))))) (q (q (q (q (q (q (w 0x22741bc88b88253 0x214599849e829b 0xef46b4870308d2 0x19c6ad814d02e2) (w 0x26cc727855e829b 0x207c07d8ca082cb 0x39fc33e8cc082e7 0x266a0bfc7bd0096)) (q (w 0x3a620e6c93f0cfa 0x4c0bf88cd0cf2 0x5fe0e681e90466 0x22f440180851125) (w 0xa7c55841d18882 0xbac0d181ab0552 0x221a0eac67105de 0x38d20ebcbb10cf2))) (q (q (w 0x5fc0f5c01301ae 0x8262b4898c83df 0x86e49e867912c1 0x12c480867911ed) (w 0x19e449c425d8026 0xaec361426592ae 0xbc40e4898d0efe 0x25840d68e770ad2)) (q (w 0x5e4338800103aa 0x9942f581cd03c6 0x75600981ef0096 0x1fe2137c1ad0435) (w 0x75a146c8070cf2 0x19e41a14295869a 0xe5214ec0131166 0xa8e009831b14fe)))) (q (q (q (w 0x4c6188aad03ad 0x167c54b8b76854b 0x2fbc152800d0022 0x8cc0ef82a3155a) (w 0x7bc025817102fe 0x389400d42a38026 0x42b487370eea 0x4c1a78294854b)) (q (w 0xab61de801a852b 0x21415682a5089d 0x73414e8f0d1066 0x1a1410d8171051a) (w 0x4c0f7804b0546 0x4a152c1df02fe 0x11841dc41218242 0x24dc190854d02ce))) (q (q (w 0x1a14000829514da 0x77c14e82a31b7e 0x3a34090816f02fe 0x4c0f7804b0cf2) (w 0x1bcc4c981d4855b 0x434c874b0e8e 0x5fc1c88d07126e 0xa7409080fb04ba)) (q (w 0x7bc0258e8d03be 0xa920eac6790026 0x14220eac1d5055a 0xbcc08c82ef0ea6) (w 0x124c1ca832119da 0x414a8a6d1252 0x19c41518dbf0d0a 0x48407d816f02fe))))) (q (q (q (q (w 0x7bc14e80130096 0x2a82151c1d503be 0x8fc2c6850700f6 0x1bc44f989930eb2) (w 0x3502156c6710dde 0xaa41908ab10032 0xbbc17882fd0536 0x42498567055a)) (q (w 0x86c53689290572 0xa241378d0703ae 0xa8c12a8391051e 0x99412e817f0ce2) (w 0x12c09080fb02de 0x7a40f7829d0026 0x9be0ea81df039a 0x24a441989af0001))) (q (q (w 0xe44683821b14da 0x7541378f0d054a 0x5fc0ef829d01f6 0x7bc025812102de) (w 0x375c178417f8026 0x5fe0bf801a83ab 0x7be45986791181 0x187c2c684db0035)) (q (w 0x1dd436d81890ad2 0x1b8436e89e105e2 0x482137c1ad0ce2 0xa8e0f7829d81f6) (w 0x86c0f7826f0001 0x28b2152c2550536 0x12c15242ad8ce2 0xa96009817f039a)))) (q (q (q (w 0x38d215dc5811cb1 0x4475642bf854a 0x22342638b8f194e 0xb0c26382b28587) (w 0xa9615f82a50466 0xaca15fc04b0025 0x4c1ca82cd01ae 0x15a400042c3854a)) (q (w 0x18f430485bf0b5a 0x6b417486ef15c6 0x38d40f786710436 0xa941ca82f3039a) (w 0xb0c0bf829b0026 0x233433c88da854b 0x38d41a982b28587 0x1c42163c2cf0026))) (q (q (w 0xc44520867103aa 0xa6c15882c301c2 0x36fa070c1ef065a 0x38414a82b1851e) (w 0xafc0f7821b035a 0x4c15281cd058e 0xac400940e182fe 0x264c04d8e76854b)) (q (w 0x415383110dfe 0x7340bf80130722 0xa5416181ef065a 0x1da04dc21b054a) (w 0x21cc00d82c301f6 0x66407086710002 0x1b744f081ad0242 0x954119821b0dc2)))))) (q (q (q (q (q (w 0x4c04d8305072a 0x10e203bc1ef02fe 0x4c2cf81d70512 0xb0a158c0770136) (w 0xbcc2a8838d14fe 0xa241ca860904ba 0x86c00082a503ae 0x4c04d80770562)) (q (w 0x7bc13281cd0bd6 0x213c33c884280ef 0x4c02580768137 0xa96249850680ef) (w 0x23320a9cbf902a5 0x210a158c8d70cfa 0x215fc84b0cfa 0x19f45d842c78c2e))) (q (q (w 0x5c400942d59cca 0x9be153826e85af 0xb7649e867d12b9 0xc06483867d1221) (w 0xac4187c26f05b9 0x1dc000825502fe 0x4c11980e102a6 0x54e06b801281c3)) (q (w 0x52c08984ef01b1 0x1adc4f28311062e 0xa9c5ce86f10dd6 0x5bc15f800101f6) (w 0xac40a5c01b0026 0xc1416a812102a6 0x3841ca82f3060e 0x73403b817f0026)))) (q (q (q (w 0x56a070c07702b6 0xbdc1c0415380ee 0xe342d885ad04b2 0x200c16e856904de) (w 0x5fc43e894f11fa 0x9660de81cd00ee 0x96433e896f061d 0x73403b817f0466)) (q (w 0xc4437f8ae30242 0x415882d5054e 0xcb4323807702fe 0x3841a9835f06c2) (w 0x38d416b81530026 0xb1c272407780ee 0xd341ca40e19c4a 0x14843ef41538026))) (q (q (w 0x96618282d482ff 0x6c78683bd01c1 0x59c2d9845b0436 0xa9c16183250f1a) (w 0x2784503877505e2 0x12c0f780770ce2 0x38600982db0002 0x9be49b86791251)) (q (w 0xfcc1da801b16e6 0x369c22d845d14da 0x8fc03d80850c86 0x19c40b780e10dba) (w 0x4c00080770096 0x4c1448bc881c3 0xc6675d8012861f 0xc6e4a2854d126d))))) (q (q (q (q (w 0x5cc457810b02ad 0xbbc0bd82a9053e 0x19c44f08a0705e2 0x400d81ef04ca) (w 0x1b043e589290242 0xc6c33c865b0fa2 0x1c3c146812114da 0x4c00d862102e2)) (q (w 0x7bc0d684610002 0xc641a8829d0136 0x37640de825d0436 0xcb416d8cdf03ae) (w 0x4c00d804b03de 0xc1c18281d68217 0x180c07041578026 0x12c149828d04aa))) (q (q (w 0x2c645b440e18026 0x18c40708b5d0d42 0xa8c14781d70576 0x6c2c08233072a) (w 0x55c10d81ad154a 0x7bc03b8635061e 0x42a070c0130096 0xa3c58e860d0b7e)) (q (w 0xc3c07082db03ae 0x4c02580770c6a 0x17e02f860681c3 0x2a9424d863501aa) (w 0x38603b80e10baa 0x175406a875b00bd 0xab414d80f080bf 0x6741d982a30992)))) (q (q (q (w 0x9541f481df052a 0x181c4da86a103ae 0x6b41198b1d0c12 0x6c32281ef0436) (w 0x3840ab8aa500be 0x3c603b80130096 0x325c6e0855d1251 0x1bc408c812313b6)) (q (w 0x26c15382f11486 0x75c14a835d0586 0x139c0f780130ce2 0x5ca085c4bd065a) (w 0x190c3f88a6d0aba 0x1d244ed84e3077a 0x48407d84e700ee 0xa32132c1ef0036))) (q (q (w 0x5c428384dd00da 0xf0c3608a4f0efa 0x18543a58743131a 0x196c4948ca10c26) (w 0x3ec536831b0cf2 0x5ec04d80130036 0x1c3c00081ef0552 0x1bc43bc87cf05e2)) (q (w 0x6f418c835104ca 0x97425e810b032a 0x25dc1ca83b3065a 0x19c4230860307d2) (w 0x139c10d81ad0bd6 0x48407d85bf0002 0x2a9402f80f10afe 0x55c00d864500ee)))))))) (q (q (q (q (q (q (q (w 0x4c02581ef01c2 0x124c2b6869880db 0x5bc53683f304de 0x284432187f1186a) (w 0x18345eb8255051a 0x15fc09080fb00da 0x6c000805f01e2 0x1dc32284e7154a)) (q (w 0x7bc07081570436 0x9ba02fc0130096 0x48c32183b51dd2 0x290c1bb858b0232) (w 0xe54377832d1326 0x1a84153860105e2 0x8cc00986710586 0x163c0f781ad00ee))) (q (q (w 0x29b4285406d8afa 0x2c64527811904de 0x8ec14d86db064a 0x16d40ef83f3055a) (w 0x54c12a8601136a 0x5bc04d806d052a 0x2a94000801b0546 0x17c2ce859f03ae)) (q (w 0x19c40ab821b035a 0x4c02581ef00ee 0xe541118d0480bf 0x4c02f828900ee) (w 0x18f4187406d954a 0x17e036805f00ee 0x1b6009830704b1 0x51c33e81d11221)))) (q (q (q (w 0x8cc12a82870d16 0x26e009801b00be 0x51c33e82730ab9 0x1bc44ed82d70d16) (w 0x26c1ca82f318ce 0xb7455281ad0faa 0xac400d815b0466 0x1484000819b01ae)) (q (w 0xd8403b85db0cd6 0x26e02f8e350026 0x1d6431f816f057d 0x63c2498cd30f62) (w 0x19ac00085210136 0xd8462185db0c42 0xac400d807702b6 0x17c0098e3501ae))) (q (q (w 0x2a9432e86a08137 0x14844b984e70c8a 0x2eb467640e18002 0x1f7c375874305e2) (w 0x4153849301c2 0x48409181d901f6 0x5bc0b882bf052e 0x1dc0ad82330ce2)) (q (w 0x38d406b82b10036 0x17c04d806d0026 0x3ec6768a4281c3 0x1c043ac8d510242) (w 0x56c153849315f6 0xafc091832d0036 0x1b4070839506c6 0x38d406b82b10136))))) (q (q (q (q (w 0x402f818f0026 0x25443ea87ac8137 0x1dc119867d0dc6 0x1bc43a48aa50136) (w 0x6c09080fb05e2 0xac400082a70ce2 0xb740d68e3501ae 0x386009805f02b6)) (q (w 0x38449d87d5028d 0x1dc1198aa502e2 0x17c71a80d70036 0xb5202fc09b0026) (w 0x5bc0094077898e 0x9dc6f18f2c8137 0x4c338805f01a6 0x36dc179814a81c3))) (q (q (w 0x19c402f80d30242 0x77c009804b02b6 0x4c02582b101c2 0x17c0698de300ee) (w 0x7ac009804b0ce2 0x3cc203bc0130096 0x17c06980130726 0xb52070ca270ce2)) (q (w 0x19c402f80d31bc6 0x168a078c0130096 0x26c2a38c57098a 0x19c402f80d31bc6) (w 0x1dc33385d90cd2 0x3c431780130096 0x4342ca409b81c2 0x139427182fd092e)))) (q (q (q (w 0x1bcc5048041173a 0x17e43d3879d0d5e 0x21b447b89410ff2 0x3c60ad80fb1272) (w 0x9cc2ae8a170dc5 0x484078867d0217 0x1fe2078c01b02b6 0x4820a5ce470cfa)) (q (w 0x19f400d815b0216 0x33341228ac88217 0x369a0a9c3b50f5a 0x34f40abcccd048a) (w 0x19f40a9810b08c2 0x19c402f80d30502 0x42e55280130036 0x54e230815712fd))) (q (q (w 0x3334207824512f1 0x335424b8c4082af 0x11242c180550c3e 0x62402082f108d6) (w 0x1d0c35786f30e72 0x139c271874b0e8e 0x3c407d858f0c8a 0x55c18083bd0242)) (q (w 0x21b447b894102a6 0x2a9416e814b0216 0x6c06b82b1054e 0x14842a08a15057e) (w 0x199c334815b0b7e 0x169432382b90c5e 0x41408255144e 0x19c402f80d3072a)))))) (q (q (q (q (q (w 0x4c03b804b01c2 0x12c6f182d50136 0x19c402f80d30026 0x2f4219807280ab) (w 0x26fc2dd866b02be 0x7e42ed824f0462 0x34c03b805504ee 0x156009867100be)) (q (w 0x1ce02a86631785 0x63c1588f29057d 0xd4c1b1832d07e6 0x12c0ef80550a42) (w 0x2a7422440778026 0x6c15383bd0622 0xac4345830105ba 0x1dc207800102b6))) (q (q (w 0xcb4025807307e6 0x77c009805506a6 0x15433189b480e7 0x1dc0b8807280ef) (w 0x26ec18040738026 0x1ce416e80a90d16 0x92c0ef83110dfe 0x17c069804b065a)) (q (w 0x4c00d80550ce2 0x1de00082a700f6 0xc041788d110895 0x48464c80fb0d16) (w 0xfcc3228cf50816 0x26d467e85bd0cbe 0x68401a824703a6 0x345c02582a700ee)))) (q (q (q (w 0x1cc5028f3106be 0x17c069805506c2 0x4c00d8aa50ce2 0xd4c158807b0002) (w 0x19400980550096 0xd6338805f01a6 0x2562039c29d0035 0x1cc15880778ce2)) (q (w 0x9440d08353065a 0xb5c01a824f03be 0x4c02580550002 0x194338805f01a6) (w 0xe44338805f01a6 0x15201ac01300aa 0xc02039c0130722 0x8342d88a2307fe))) (q (q (w 0x1ed426e804f03da 0x2e740bb82f719aa 0xf0c24b80fb1486 0x187c1cd81210036) (w 0x264c57189e114fa 0x191c57d86ff0dfa 0xa9c0398353065a 0x17c06982dd0ad2)) (q (w 0xd8400081cd0ce2 0x4c01a80550096 0x7944bd87b2809f 0x13743da868d19aa) (w 0xcb432381770362 0xb742b482a7037a 0xd8416a8001039a 0x46c08f803506be))))) (q (q (q (q (w 0xd8c02582bf009e 0x137204dc01300aa 0x7943bd868d0786 0xbc403b86f302f2) (w 0xa9c0de832d0136 0x73433882dd0ad2 0x46c08f80350002 0xafc027812101f6)) (q (w 0xd8402582d506c6 0x26e009805506be 0x2f647e867d11ed 0x44c50a84e7029d) (w 0x2b8c35b8189133e 0x2e7437786f10dd6 0x15e404d82c50596 0x73416e856900da))) (q (q (w 0x46401a81970002 0x3ec05e8123031e 0xd8c15f804f0242 0xd7c1b0804b05aa) (w 0x26ea027c01300aa 0x288c03d89090d16 0xbdc0ef82490136 0xbc45ce83110342)) (q (w 0x1ebc379869f0e72 0x4153832d0f66 0x17c06982d705ba 0x48407d80bd0ce2) (w 0x1cc00980550096 0x186c310804e80db 0xb742b482a700da 0xd40258001039a)))) (q (q (q (w 0x56a01ac01b0026 0xd601a80130096 0xd4c01a804b0561 0x38d201ac01300aa) (w 0x19c402f80d30506 0x38d2027c0350026 0x29a43224055806a 0x361c21d86330906)) (q (w 0x35343068609032a 0x5c45118e2d1e5a 0x17c069804f00aa 0x13e01a80130ce2) (w 0x13c01a8e230529 0x17c06980130506 0x121c795406d8ce2 0x5a405480e71e1a))) (q (q (w 0x9443a48d2b02ce 0xb6418881a10e02 0xdac15380771c52 0x6c07d806d0586) (w 0xcb411180010436 0x34c141804f03be 0x5bc0f7867100be 0x1540908013006a)) (q (w 0x1b631e8608806b 0x13c6f183050aa2 0x15401a8a3f0506 0x4c338805f01a6) (w 0x1bcc01ace370027 0x25c0b5404f85e2 0x2a24072868480ab 0x1ce00989ac80bf))))))) (q (q (q (q (q (q (w 0x7c203bc01302b9 0x26e0e282a705ea 0x2f678580851bf5 0x158a070c0130711) (w 0x4c2af40e78026 0x42e00985fa81e3 0x17da089c0130cb1 0x4c2b041218026)) (q (w 0x53e00986568297 0x17f20a9c0130709 0x4c4ec41578026 0x5760098b1e82b7) (w 0x2d0a0afc0131615 0x4c70d418f8026 0x73600987d8838b 0x1f6a0e8c0131669))) (q (q (w 0x4c3f341d38026 0x7660098b0083af 0x38ca0f5c0130fb9 0x4c58141ef8026) (w 0x7e600985e683e3 0x265210dc0131315 0x4c60942318026 0x91600988308477)) (q (w 0x1ac2123c0130b4d 0x4c3e942498026 0x9760098b0e84b3 0x29da132c01319b1) (w 0x4c506426f8026 0xa260098e56850f 0x1552135c01304d5 0x4c522428d8026)))) (q (q (q (w 0xa4e00986fa851f 0x1da214ac01313e1 0x4c43d42978026 0xa8e009876e853b) (w 0x1b7a156c01316ad 0x4c58642b18026 0xafe009846c8577 0x38ea161c01314a9)) (q (w 0x4c11242cb8026 0xb56009872a844b 0x56216bc01307d9 0x4c1dd41598026) (w 0x76009801c85b3 0x1f1a16dc0130bad 0x4c3df42dd8026 0x6ce00981b28603))) (q (q (w 0x1f0a148c0130521 0x4c1b943058026 0xc6600988a0861f 0x3cfa18dc0131c3d) (w 0x4c452431f8026 0x84e00982128643 0xc21a1c0131c79 0x4c1b340318026)) (q (w 0xa2e009828a868f 0x22a1a8c0130e59 0x4c4ce408b8026 0x1e009800686a7) (w 0x1f21aec013124d 0x4c4be407d8026 0x206009808086bf 0x2ca1b0c0130ced))))) (q (q (q (q (w 0x4c07c40b38026 0x4e009816481f3 0x23920b2c9b111ad 0x244a243639332) (w 0xdc416843679252 0x76e0c981da86db 0xdc645880091181 0x1f121b9ca571301)) (q (w 0xbec18d4375838a 0xcec123831486f7 0x912123c1230a56 0x1a743b9431588d2) (w 0x2741018c7e8703 0xc5446f42038016 0xe16230814a862b 0x63a1c3c2fb1025))) (q (q (w 0x15a44b84389854e 0x2434487838b83a6 0x13ec2d6438d80ce 0x760e98ae3003a) (w 0xe4e46a823111a5 0xa8438482c90521 0x482164c0350d3e 0x2862090c10b0d52)) (q (w 0x39dc45343a398b2 0x311a1dbc8d511a6 0xa9c04a43b988e2 0x39dc45443bb9152) (w 0xf2e3db8cd48787 0xf0e47583c311d9 0x235c466867b118d 0x22f417d838887bb)))) (q (q (q (w 0xc7a1f4c8ef1052 0x48c16143ed854e 0x20d42f188c087eb 0x22a21fdc8b309ce) (w 0x229c06b83fd892a 0x514755440b808a 0xfcc25e84a70946 0x21429a872300fa)) (q (w 0x5c43f588b308d2 0x19c22088891306 0x19402288a70282 0x20d420583711182) (w 0x102e0ef8bee828b 0x22f220ec1df05b1 0x26cc1cf442f8cf6 0x12c45e439f89ce))) (q (q (w 0x1a221cfc39f0873 0xecc1f98cfb0e7a 0x22ec61c88b717e6 0xfcc39e85aa887b) (w 0x12f455a8adf0b7e 0x74c571843d0752 0x22dc61c87f11176 0x1cf46c5443d828a)) (q (w 0x22d40e687751172 0x10fe456801b028a 0x10fa221cc8d18c9 0x22b4232871d0f06) (w 0x14cc45588b5087a 0x118445e84430a5e 0x14a445884e701ce 0x10f645b8521106a)))))) (q (q (q (q (q (w 0x17c4335832d04b1 0x1cf41f985ab0b7e 0x22dc5e283a917e6 0x2b8c45d8c390bd6) (w 0x22b461c87f103a6 0xe7c454843d043e 0x51427388b701ce 0x20d429488b10a42)) (q (w 0xe7c0e28760873f 0x139c0af439f828a 0x2fca1cfc39f028a 0x10361d6840d0a7a) (w 0x5141fd839f1165 0x1a6450381cc828b 0xfee3b080e6873f 0x38aa032c0651111))) (q (q (w 0x10f661682290336 0x10fe122846119f5 0xa1a221c5df19f5 0x95413c824d010a) (w 0x1b543fc812d04f3 0x3dc21f893d0886 0x10f450a86610a72 0xdb42ef819b0a42)) (q (w 0xbec1a1443d8096 0x3c4307881f11ca 0x167421e84e712ee 0x66c2ef8521142a) (w 0x12c1b681c50ec2 0xc6c170861a887b 0x230c46a86a5015e 0x73453e877511a6)))) (q (q (q (w 0x46437a443f86da 0x10fc15382930c3a 0x29f43108c330862 0x163c025836d039a) (w 0x2a94537859d178e 0x177c335832d0446 0x307c0cd80011a32 0x19ac1148609087a)) (q (w 0x150a114c5df087a 0x10c6026819b0886 0x24fc49e879b0035 0x74c12287391252) (w 0x11042908aa51206 0x8a4218846101ee 0x10c6026804b06da 0x7340af8a0702e5))) (q (q (w 0x148421884e70036 0x8a4025836d009a 0x1e141e28cd4809b 0xbe436386950f6e) (w 0xcb409643c585ea 0x21641e283430636 0x84432385eb119e 0x73453e87750bbe)) (q (w 0x34da218c04b06da 0x10d40d6843d84b6 0xd0c074824d035a 0x1dd410885eb0596) (w 0x10d2074c36d039a 0xa7c07483c505c2 0x199c310861b02f6 0x191c2f5843106b2))))) (q (q (q (q (w 0x29f43ba85df0422 0x3a6025836d039a 0x2445da84410459 0x372443240918336) (w 0x66c07b890f0c82 0x9e4400417b8bbe 0x12c2ef812d0bc2 0x19ac333862d02f6)) (q (w 0x3a42b486a506b2 0x8a455280910bbe 0x33bc0ef8b8e81d3 0x25dc303417b91da) (w 0xf0c2c7817b01ee 0x19ac2b48063049a 0x238c46188ed06b2 0x66c0cc809101d2))) (q (q (w 0x7343ba8aa50bbe 0x12c1b681d315c6 0xd0c09640638452 0x2092074c3590bbe) (w 0x23ac074812d85f6 0x12c1b6806311a6 0x23ac199829280c7 0xf12074ceb9108e)) (q (w 0x77c4958a6f19e6 0x2bec188812302f2 0x191c2f5833305aa 0x1c541538aa50422) (w 0x29f43ba80350d3e 0x18c074836d039a 0x5ee114804d0096 0x29bc33386210775)))) (q (q (q (w 0x89414981df065a 0x177c0bd88e30246 0x18c55282290096 0x5ee2b488488247) (w 0x199c31080910c31 0x5ec1e240918bbe 0xcb4111831b14de 0x20bc41c88450122)) (q (w 0x1dd453e80e90246 0x2a9403182a7039a 0x13410886470bd6 0x136114804b06da) (w 0x2031c7911251 0x392c3fd404d809a 0x35c469409191be 0x9417440e9808a))) (q (q (w 0x6ac558402585d6 0x4d464988568247 0x102423b8b45116e 0x4d60a283a70a7e) (w 0x2e4c32582171b41 0x30d41f9825d0b56 0x7442908a7d15fe 0x22e439e815f039a)) (q (w 0x22ec459814509ce 0x4d645b81350fe2 0x4d40bdc4610435 0x4d645984e7117a) (w 0x85e45984e702f5 0xe2c2d581ed0805 0x368445388b90e7a 0x13f40a283b3097a))))))))) (q (q (q (q (q (q (q (q (w 0x22dc3f888bb0b82 0x9f40e88aff0a42 0x109c2968471144a 0x19c273821b02be) (w 0x22ac45a88b30882 0xe2c5c385aa83db 0x22ec03388b90e7a 0x289445e827d0b82)) (q (w 0x22d41d483cf1df2 0x22ec45686471156 0x1cf40548b308453 0x22f409a88891172) (w 0x22b43f8822903da 0x1dd410d8427042e 0x22dc0e88aff039a 0x22c40af852d0c8e))) (q (q (w 0x4d627388b30ed6 0x22c409a8bdf0f51 0x57c29081450ed6 0x73450388b309ce) (w 0x122c29b41358036 0x22d445c87a917ea 0x52427384651156 0x6c21388b3028a)) (q (w 0x22c4638869a83db 0x22dc00d82170fe2 0x281c09a81ed115a 0x22cc0af821b039a) (w 0x13f4013422989ce 0x122c25d823a804f 0x1c7424981148477 0x8a439e823b0a6e)))) (q (q (q (w 0x22d423884750fd6 0x109c0a281491156 0x22cc273821b02be 0x4d400d81cd14fa) (w 0x14dc1eb81b4822b 0x3194013873d0476 0x22b445c8115117a 0x6c09a88c103da)) (q (w 0x52445b88ab116a 0x57c2138217028a 0x281c45984e70436 0xff2013c1cd0eea) (w 0x309c0a2802702de 0x45616782b2804f 0x22ca09ac367107d 0xfd20a2c8ad085e))) (q (q (w 0x207c40e88130a52 0x3ec5ce41b59012 0x7320f6c8b3119a 0x4f465d421794fa) (w 0x233446483dc8453 0x9e66d88906849b 0x5ca167c5870ff1 0xb863a489db01e2)) (q (w 0xbec2498bad11c9 0x73c03942eb923a 0x214c43788f2839f 0xb0c32782908687) (w 0xa4615384930526 0x25221acc3750f11 0x67449d84ef02b2 0xdd6411819b032e))))) (q (q (q (q (w 0x2c841a4805b0715 0x74457f83590b82 0x5ec303405b8ad2 0x5ee49d857f0afa) (w 0xa6c1538b6d11a1 0xec41d78549031e 0x208c07d800105e6 0x63e2c0857d0c8a)) (q (w 0x25340e885691b01 0x242c0bd840f12a2 0x252449d837509de 0x65c0ce8001110e) (w 0x2fcc1f988230336 0xec441180fb031e 0x41c0b887fc82f7 0x1d842308eef12a2))) (q (q (w 0x65c0ce81ef048a 0x2814290893b0336 0x5841b4418f91a2 0x199c0cd819d031e) (w 0x63e502857f0b02 0x57c1a4c2f30965 0x1484196857d0636 0x15fc2c08667140a)) (q (w 0x63c3d18d231276 0x63e0cd819d032e 0x3c410d852d0771 0x19141df84e712a2) (w 0x1d8417982f504aa 0x16040e2831b04b2 0x23e4438857d0ae2 0x6740c788871276)))) (q (q (q (w 0xd6645b819b032e 0x95410d83490595 0x160430383bf08c2 0xd2649d857f0afa) (w 0x1b821b4c5c10715 0x253434b80d304c2 0x77c1a4895106d2 0xcb419a88d1171e)) (q (w 0x15ec01a8359141e 0x63c00088870afe 0x6740cb819b1292 0x397c4964349916e) (w 0xfcc4ba890b1752 0x24ec1d7857b10c6 0x63c0e98739110e 0x25440cd8197033a))) (q (q (w 0x139c0bd892c86b3 0x221c49d821b0052 0x6740cd86e7031e 0xd2447488b7032e) (w 0x119c5a8890a8053 0x25342b48b2107e6 0x24ec1d5895106b2 0x2bfc3738949110e)) (q (w 0x65c0ce818f03a2 0x118477784610336 0x2eea014c0010052 0x24b434b82290832) (w 0x5bc004889b0a92 0x1e8c45b888706f2 0x66c0cb857b033a 0x23442bf83b1075e)))))) (q (q (q (q (q (w 0xa40338441008a 0x65c0ce80291aee 0xa2c46140098336 0x66415a402991ae) (w 0x5ee5f786830416 0x63e1a188531185 0x65e3fc8e510295 0x66e00487710065)) (q (w 0x1d20ceca0907f5 0x1d8203ac43702da 0x11f416780e71e96 0x2d221a1c48708c2) (w 0x143c20784bd01ee 0x110425584a7080e 0x66c25e80f68693 0x143c25443598882))) (q (q (w 0xd26583834886eb 0x9721d3c0df128a 0xf8c49e88cd0816 0x1454207893f0002) (w 0x37c079844100ce 0x12ac1d388b307e6 0x22cc47282fb01be 0x11840ce43a7903e)) (q (w 0x4441aa8162833b 0x7dc6ff8df500ea 0xa740698e0f04a6 0x130c1a1841b0a2a) (w 0xec0cd803302aa 0x1b641ba8039014a 0x1104033801b0206 0x241d380df01e6)))) (q (q (q (w 0x34c1a382da80eb 0x14543028e1d02f6 0x130423e841b0c8a 0xcc1ac8155097a) (w 0xe4052803b0336 0x19c00d81030db2 0xbcc06f80f30882 0xca03ac3a700ea)) (q (w 0x40c2778bad033a 0x1d440a88a90036 0x1d61d380df090e 0x58e20780df0955) (w 0x5b4180407580ea 0x1184253834914e2 0xe9c220806708ba 0x37c081803b014a))) (q (q (w 0x1024252407580ea 0x2b0c6ca419b875a 0xc040e688b30ace 0x11840bd820f01ee) (w 0x1104033845d0222 0xec01c86d9090e 0xe606f8103014a 0x401c8a7108b9)) (q (w 0x40c01d80a5097a 0x5bc0b884a701be 0x66c0b1841b0a2a 0xe603a80df0db2) (w 0x22c441a8529020d 0x1d645988bd0fd6 0x117a0b1c03b15d1 0xe601c816302d2))))) (q (q (q (q (w 0x99401a80bd1955 0x58e00483b2817b 0x520b4c0090b71 0x2400740158012) (w 0x5ee0048c62801f 0x29e20cdc009178d 0x241f0419d8012 0x83e00487c083ef)) (q (w 0x1dc21a1c009193d 0x2460e43478012 0xd560048df48693 0x2dfa1acc0091545) (w 0x2406343758012 0xe9e0048f30818f 0x39ca103c009040d 0x2411643ab8012))) (q (q (w 0xeb60048706845b 0x21921d7c0090b11 0x240a843b18012 0xece004881a82a3) (w 0x1f521dcc0091389 0x2401543bb8012 0x7a467682648013 0x24fc12a828301a6)) (q (w 0x27fa015c8cd008a 0x46c12484dd066e 0x6ac1f682a7023e 0x33b4069411f8346) (w 0x2e1412441a3808a 0x68c00082a718ce 0x7344f080d3127e 0x1e1a0d1c8b3008a)))) (q (q (q (w 0x12246dc80610df2 0x36fc7964061841a 0x233401581a30096 0x12c6df81b8866f) (w 0x8340058db9077f 0xac46681a3066e 0x2e4177402b81b2 0x364030824b0342)) (q (w 0x11440f81cd13c2 0x27da030c8b3119a 0x349c2d740b987e6 0x94c12a81df10fe) (w 0x3ec17781a104a2 0x7444f08aff0036 0x22cc4a28f11039a 0x110403380a9103e))) (q (q (w 0x20d1c93f1282 0x35c07d88cd0712 0x19c40f88b30036 0x10c015424b8882) (w 0x92c4a281a30087 0x2a24176816a8347 0x93c2c281df026a 0x21fc68383668497)) (q (w 0x251412a83910486 0x77c0a081348487 0x24fc121824f0496 0x2514021868b1282) (w 0x2ffa121c1a302e2 0x7fc09a81410a96 0x944129839103be 0x251402181a30486))))))) (q (q (q (q (q (q (w 0x11412a8dfc826b 0x4d40ffc8cd00c2 0x1fe449f80431282 0x25140d1890702e2) (w 0x1fe40ff893e826b 0x7fe0d1890702e2 0x241c3fc83051279 0x24f42b38c0a8487)) (q (w 0xd9c02f800103be 0x3c440ff801b0486 0x5c43fc893f1282 0x1ec4a281a3120e) (w 0x27405189ef02ce 0x10e4a28043026a 0x2abc348807f016d 0x3d42e181c3031a))) (q (q (w 0x1045ce810b18ce 0x27843ce82b90002 0x71403b8bb10d5a 0x9ec13b8073039a) (w 0x1144a0868b04aa 0x35c466802b00c2 0x1fe40d189070086 0x5bc0b88843103e)) (q (w 0x24fc49c88f710da 0x72c5d840419166 0xbcc6db827b0087 0x17e06b802b0082) (w 0x63449e83c10d21 0xc4402b811b03ca 0x17c1ca832d0526 0x207c3fc82fd05ee)))) (q (q (q (w 0x23dc43681710f4a 0xbcc0b788431272 0x1a7c039873b0082 0x24fc0158941006a) (w 0x233445982a7008a 0x3b1c579405f81ae 0x17c4fc80431bc6 0xd434f8001054e)) (q (w 0x36dc466802b008a 0xbcc459823301ae 0x327417840438082 0x46418886f903be) (w 0xd414989e10d3e 0x233419d82a7039a 0x210c02189451166 0x8cc4fc806702de))) (q (q (w 0x77c6838a6c80bf 0x24f44a0836900b6 0xc241d683b90506 0x251449f893900be) (w 0xbf40b788430086 0x104459881f05ee 0x411989f900ce 0x42c17189bc80b7)) (q (w 0x3c44345825510fe 0xef451f83951282 0x2ec449e8567069a 0x25141798dd10036) (w 0x10445981710086 0x449f805b0882 0x9a42c8829480bf 0x1f1449e856715fe))))) (q (q (q (q (w 0x1a2c0e88dfd1342 0x1140f789411e22 0x402f88cd0056 0x23dc436805b0882) (w 0x10c4a2893f1272 0x5c43fc816f1086 0x104459881f05fa 0x8a42438a8880b7)) (q (w 0xb7c17181410e4e 0x241c459893f06ce 0x5041148a8880bf 0x73c24384931252) (w 0x17e48383bd00be 0x36fc0ef8f110715 0x17c2208a2300ce 0x3ec13d893f127a))) (q (q (w 0x1046f1836b0036 0x654021819302de 0x440f88b300b6 0x10e07d88168083) (w 0xcd4353809b1819 0xe6c1ce8ada80b7 0xe5c0e7405f842e 0x23d402188f50736)) (q (w 0x20ec29a89c28087 0x23dc47a8901102e 0x1861cd80d702de 0x17a03fc2150add) (w 0x17e4628001008a 0x17c021806106d9 0x35c47240439156 0x2a4416c405f928a)))) (q (q (q (w 0x5aa030c5a505a2 0x30c41ba40938126 0x2761008f3d15de 0x1dac0af8ec112d5) (w 0x2de0e2876101ce 0xb7432a8475059d 0x2de0e28761016e 0x874130825b0a89)) (q (w 0x86c2948eae81eb 0x21c26e411b82be 0x1b8a09ac0430112 0x229c00d88d3077a) (w 0x14d40a587611412 0x1fb423488db106e 0x5bc0338813119a 0x59e0b880450096))) (q (q (w 0x2a940b486330c89 0x167c08282011b0e 0xa0c03384411b7e 0x6540b3817101ae) (w 0xe3c68981da82d3 0x59c06b828302d2 0x28fc1f383a682d3 0xa0c0b381690772)) (q (w 0x203c1bc881082cf 0x6c277814c82d3 0x5360b381691ab6 0x14d46ec8de10115) (w 0x9c460883500fa 0x19c1bc808504c6 0x26dc6b080b10282 0x19c220868b02de)))))) (q (q (q (q (q (w 0x356c0b88d69029a 0x22e1a682bc80fb 0x1a2c46684ef0201 0x110407481711026) (w 0x229c00d814d00ce 0x234a058c0d7008a 0x235c46688c90972 0x6c40980fb029a)) (q (w 0x256a022c045114e 0x3a60338ea7113e 0x19c037889f108d 0x191429a8e7c80df) (w 0x170403784e71d52 0x1c0a037c06701d2 0x110440186550f5a 0x3a3444f40e980ce))) (q (q (w 0x3054074806f12c2 0x1ec58c832d071e 0x121c2508ce701ca 0x11040208a8917fe) (w 0x2c400d814d00ce 0x8a40a0816f02e2 0x2c40a680ed008a 0x22c03e406f808a)) (q (w 0x5340a0806f0646 0x11602281710162 0x13bc16b849f125d 0xdc4075836701f6) (w 0x2c40b8868b008a 0x53403384410036 0x35c07640458002 0x1be48183da80cf)))) (q (q (q (w 0x269203ec20514dd 0xbc3a64045808a 0x2c4c27c844f0a1a 0x268c48f402f8086) (w 0x6cc23482ce8117 0x1ca058c0450602 0x11401a40e9808a 0x39e27780e6806b)) (q (w 0xeca075c0450435 0x15a420e406f80de 0x3b602280011836 0x250409486550559) (w 0x1eb437188288203 0x59e02281c4829b 0x7344f08f1905e1 0x4a445e829b01a6))) (q (q (w 0x200a0b4c0451246 0xa044a0865506be 0x64e4888045072a 0x6564a0865501e1) (w 0xb340b4819307d1 0x235c08a82b30252 0x45602289230002 0x5920b4ca1d01a5)) (q (w 0x23ba0b2ced11cf6 0x25ac19a833b1d7a 0x258c46b824902ca 0x32cc14d82b302d2) (w 0x45426c800d0022 0x45602280e50276 0x257478c877f0411 0x53c2e286250d86))))) (q (q (q (q (w 0x6f45c7832d0226 0x253c43e8e650416 0x25ac06981c50f8a 0x1140e9899312c6) (w 0x3b6076895c8227 0x40088113069e 0x44e09d84d912c6 0x3b64b183f301d9)) (q (w 0x11443af8a1d0225 0x27f400680111966 0x147c1f98ae10a42 0x4ec26c8115055e) (w 0x4ec77a411381ca 0x8fc17a8122829f 0x8bc14e826b047a 0x28ac03d80991006))) (q (q (w 0x71438688ef129e 0x11402181d313e6 0x258c089814f01a6 0x4465980c909b2) (w 0x39408a88bd001a 0x62a089c0450276 0x394006801102e2 0x3940088a890402)) (q (w 0x2fec2f489b50276 0x3940088a8913fa 0x3d8c18d41238276 0x11445e8b8f065a) (w 0x44c09188ef055e 0x276c0ca414f822a 0x53c10080d30c92 0x2a2457085210246)))) (q (q (q (w 0x4ec07280110226 0x1e2a091c045022a 0x39457085210caa 0x48c06b80451282) (w 0x14840ca40e5822a 0xac403d86cd022b 0x25740e28761117a 0xcac0ef842b01a6)) (q (w 0x48e022813b01ca 0x11411882e709c9 0x53c50e87ac829f 0x248c24380df0c3e) (w 0x1d240c483f30a3e 0x15a403981d105b2 0x258c34188bd12ba 0x77c00080110246))) (q (q (w 0x11409d80e50656 0x37c50e887680e7 0x37c09d8a1c81cb 0x39420781008247) (w 0x2572072c9230276 0x11409180d3050e 0x59603d8ce68203 0x34c11781011179)) (q (w 0x40602281650246 0x39409180111985 0xfe408f8ebc82d3 0x5a44b181d313e6) (w 0x21f40b28101117a 0x235c09180d3129e 0x114021800101ca 0x39404c8ce681cb)))))))) (q (q (q (q (q (q (w 0xdbc0b788ee81cb 0x4ec0728ed112d6 0x47c0ea83f88203 0x22f415381011096) (w 0x74c0e689f313c2 0x253c43e80d31cfe 0x39426c89630002 0x10c02288d70276)) (q (w 0x1ba40d0804e8203 0x4450e80a901e6 0x40409d80e509b2 0x11400088d7054e) (w 0x337c076404f917a 0x147c57084d90226 0x3b6027813b01ca 0x3945708cdf00e5))) (q (q (w 0x13c09d80ed064a 0x1ce022837a809f 0x1140e287610229 0x4a40e740e58e1e) (w 0x13c49184870f5a 0x248a072c04501ca 0x1140b783e90252 0x250432a835e81db)) (q (w 0x114401804f1222 0x3b4425404f82e2 0x13c47782fb05aa 0x7bc3868829117a) (w 0x13e00080e511ae 0x3c2072c4930701 0xbec13740ed9356 0x250432a80ec8203)))) (q (q (q (w 0x4a41cf80008227 0x13c49989230caa 0x11411f404f808a 0x48e022823c822b) (w 0x382094c0450481 0x11416940e1808a 0x5a602282ee82cb 0xba20a9c04502a5)) (q (w 0x1141784189808a 0x64e0218ab08317 0x2c420afc04502bd 0x11458b41a3808a) (w 0x716022876a8387 0x7420e5c0450399 0x1140e941cd808a 0x74e02281d683a3))) (q (q (w 0x1a4a0eac0430d21 0x10c38e41d78086 0x7be021872083b7 0x13720ffc0430749) (w 0x10c5ee42058086 0x7ae02281ea8413 0x333a069c04501a5 0x11411842178086)) (q (w 0x8c602282448437 0x38020f9c04503e5 0x10c65c423d8086 0x11412c423f808a) (w 0x90e022825c8483 0x992122c0430b9d 0x11411c424b808a 0x93e02282888473))))) (q (q (q (q (w 0x178a129c0431cd9 0x11433d4259808a 0x98e0228c6a84bb 0xb0a132c0450575) (w 0x10c2794269808a 0x9be02282ca84d7 0x5620c8c0450321 0x10c27b4159808a)) (q (w 0x4de021813684ef 0xb6213dc043056d 0x1141f84281808a 0xa5602282da8513) (w 0x6ca156c0450601 0x11418241b3808a 0x11e02280468567 0xc6a15bc0450631))) (q (q (w 0x11430842bb808a 0xb0e0218320857b 0x782077c04501dd 0x11401841e1808a) (w 0xa2e022828a8063 0xd4a165c04506a1 0x11433742cd808a 0x10c022800685a3)) (q (w 0x1de0228076800f 0x202087c043021d 0xd82040c043008a 0x11405942d3808a) (w 0x11407c40b38086 0x61e022818681f3 0x93205ec0450179 0x11418a424d808a)))) (q (q (q (w 0x73e02281ce85af 0xf7216cc045073d 0x1140da42db808a 0xb7e022838a836b) (w 0xe4a00ec0450039 0x11416442e3808a 0x9602280248593 0xa420a2c0450289)) (q (w 0x11411d4291808a 0xa602280288477 0x2da021c043023d 0x11408d40b7808a) (w 0x43e2ba810e808b 0xb9208dcca31b1d 0x1e0404e411f9a76 0x5ce0b9891885cb))) (q (q (w 0x48a155c2ab063d 0x22a2173c165061a 0x8c2174c8c30526 0x382475042ed88c2) (w 0x324c55f8185157e 0xbbe37480d2830b 0xbc612f80850245 0xc06057899303a1)) (q (w 0xc162348e8d01d5 0x13541048bdb026d 0xcb4398420981fa 0xc661ff8c6c862b) (w 0xc4e18880570625 0xcc44c98a7d0789 0x7440e5826f0ad2 0x253c4b18bcb0482)))))) (q (q (w 0x37a4078431b90fa 0x1c4c50489db09c2 0x814346431f8e1a 0x384420781848643) (w 0x25c05487f2830b 0xcde05982de8647 0x9021a7c4e91625 0x3a2040c3450102)) (w 0x1a2c3bd0fea 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,114),(1,8892267506061763010702),(2,1067481769178652810),(3,15052993577442152669209),(4,1139543212648005808),(7,98967590600839),(9,106393515609144219029741656),(10,98967590600851),(11,657604719695413264),(13,86),(14,8043298389475321307178),(15,1523798),(18,767611684168065468537604784168),(19,14563565622),(20,8855301948767514066991),(21,1085496166010273888),(23,2121223766165842655979432094595885617087930002585692553222),(24,35737282355225),(25,114363102060679),(26,432),(27,837755300987322429),(28,14161666199),(32,128655813894240),(33,2332742053813671624023010051375133),(34,8855419053355559485469),(35,70730204155719026278400026),(36,1053962721006289067),(37,16980517057),(38,139104395567159),(39,16107331696),(42,96217603424401),(45,53175488817531951890484530488921219118),(46,856725237389638826925274611738),(47,102812659482688),(48,7084067697090454093866),(49,981870487116668955),(50,442414),(51,1080993116138725551),(53,105558955261975),(54,132506990354608),(55,9335137998015014060238),(57,35738154885145),(58,12987588811659330846774),(59,62129386946608),(60,12765664863547799822362),(62,9335137998015013806219),(63,2150183024433192946639856491315210),(64,37782621648656803884671002),(65,68725987041360),(69,835673),(70,563009333223759931),(72,70730204155719030103605295),(73,84672462856327),(74,1053947873706115122),(77,427413762655321143917864083924467887513646),(78,1058448728514576526),(80,113812004266123),(86,14161445043),(87,13208386729564038815782),(88,76169927396920719559024719),(89,168799163856272483143475468774585410043938),(91,76171182054740908705538135),(92,114363102257227),(93,1139543212648169648),(94,927820691297132586),(99,9335137998013873062076),(102,8634071641874446803144),(105,1425454),(106,132506923425997),(107,16980123835),(108,15704891488),(109,103366643605651),(112,175926222979120),(113,103367400792108542871592982),(114,309519769833269774274917711901),(115,1585320400987488281),(116,428),(117,6510280784),(118,106394327545113236149641304),(119,765690008891220007),(120,193520556802136),(122,307042075775556668590215520290),(123,139104395919438),(124,481935193277063238),(128,11806208971389616201745),(130,132505111224489),(131,1585329197751697425),(133,1657386792527724592),(135,4132543599405718667321),(136,1085463728605069454),(137,1585399024860758128),(138,1360113478899384334),(139,8670987648019867975723),(141,8633913992795529773191),(142,6369444173129812637842476311650351),(143,8670987630975357657242),(144,7464206541237453734074509424951330),(145,1360113478899417102),(148,1360112928808026126),(150,56079455559735),(151,35738087718941),(154,14351922699557398528015),(155,15052993577442018517068),(161,8634062628076712738963),(162,131955220480054),(163,8855364992570999177303),(165,193520556802128),(166,103372012942009277421903927),(167,6936868843000473018281953585455155),(168,1058466322848104590),(169,175926223011896),(170,113813212414094),(171,1657386792259289136),(172,463919145969901590),(173,1441187618913476656),(174,3579064714900986707990),(175,6510313560),(177,14228750536),(178,175926223011888),(179,413),(180,1396146674501730326),(185,1540350925771309111),(189,9298244509316899528908),(191,8458391237142673787398800298926106),(192,94018043199622),(193,98416089710726),(194,1058466873409667279),(195,100949475338879192359165966),(196,1396146674501828646),(197,1396146124410372118),(198,14905419600110310195234),(199,1135012671697158205),(200,11806781000567619321912),(201,264949393471234821048244518918),(202,193530153533532),(203,12987642854854053462032),(205,1139540462795325640),(206,121510599188622),(207,503638508409663170661393010583121042931746),(209,563003285842837578),(211,70730204160225930347110542),(217,9298086840444423774296),(218,8043618171437680615448),(219,70730204160226479834251398),(220,11275657350),(221,11678310534),(224,1612345298024603689),(225,1441220604597829661),(226,68725987041368),(229,420),(230,416),(231,47834259308566),(232,424),(233,481935743771099215),(234,1823976541990764550),(235,1841990940500246534),(236,940939013525403965817992208413),(237,1824012830304206920),(240,64473683330876377718920003313610309666),(245,4243215057748501389391),(246,93698613726895920537600025),(247,1837523629186318408),(248,1441187618846318617),(249,747805852612901954708832616486),(251,986402131404865678),(252,2398346971951317467150),(255,1769969634775760968),(257,15772016779),(258,1751918947952836614),(259,1139531115939823763),(260,454633859523945113938808465196839636058135),(261,1053937981860438154),(262,1053944578930204810),(263,98968060395688),(265,3800385095994014294027),(267,255045873156951779398740230154),(269,517972787932479526),(271,1585329197751664719),(274,517946396431958042),(276,12550791307),(277,11142342363015744405542),(278,1139543212648136782),(279,1080969473349263407),(280,6510313552),(284,3288653839),(285,517967839459205205),(286,14942425704640249831496),(287,411077715827796721407849408258558233034758),(288,4362567728),(289,517972787932512298),(290,37480722275694266527842348),(291,940939013525403961419945697309),(292,481918149437308975),(293,26391433527334),(294,131955221282874),(295,53332421484570),(297,14942272559708702466054),(300,68725987016733),(302,62128917250127),(305,9298140903428007329856),(306,50583642456090),(308,517964540790104090),(309,15052993577442018426905),(311,4362534960),(313,131948912320601),(314,2271877479334687806636249575604240),(315,30226429398166602210934808),(316,13825155150),(317,14315123814493300858897),(318,3187019),(320,58830449360938),(322,13892796555),(323,463901001410535438),(324,68725986951197),(325,62126769504303),(326,34760565381070958293868591),(327,2398346971951317434382),(328,37783175023969513712836634),(329,517946946456313882),(330,8080367511959618904086),(331,14020088505352482938909),(334,35737886384145),(337,2398346971951317467174),(338,12765664863547799822410),(341,4243233054552072863763),(342,138548934877264),(344,463901001343385614),(345,4169428079254035374094),(346,12081062034),(347,1080959577744744508),(349,4362567736),(350,11437373171306787553299),(351,1585320401255915597),(353,123323420671525002857349199),(355,6644457523),(356,4243233067197262110767),(357,1080959577744744504),(358,4612194978517769265211),(359,79170810601488),(360,563013732344275036),(361,53332421509149),(362,1441187618846343197),(363,7600923302829278887953),(364,517963990832963606),(365,1080977172749549626),(366,12987642854850899402832),(367,517973337956999210),(368,15828288250545003225143),(369,8633913959253377761318),(370,8670866033785418399882),(371,792372901440366748789819793422),(372,7084387457061372788762),(373,846816880412436791415219347481),(374,14026547292),(375,8633913987295756763182),(376,11142189240628413808657),(384,517972787999858726),(385,247607352773352924822072737816),(386,1134975282328494097),(391,96723363809133160428929071),(392,1414163272303001642),(393,1414163272303001611),(394,1139540462124204093),(395,1414162721943142426),(396,13355924648407215857675),(397,4868357695575536308215592518082608),(399,97024377391585950889074710),(400,247603725516224686323537100806),(401,96216864636944),(411,20605366676720917908702815054700265506),(417,1139531116342476954),(418,463918595677175822),(419,132505379938511),(420,869293696008708238),(421,2515266397298923014271456770277404),(423,136129065503743931046655107892832507150342),(426,98967590625448),(428,9335137998564300038289),(430,13577312604387119996975),(433,9298239982625782235183),(434,1085497266461343889),(439,562985691509047338),(441,7342856270845887760129676859498592),(443,108202698242195238399959087),(449,11806479192865622130736),(450,193528073035868),(451,837705268711596087),(454,8634004031248475471914),(460,454634856505789181738788928763192979030086),(464,1085481323207188614),(465,503638508409680501217406367671255275282466),(469,98967926169768),(471,1085484072322039984),(472,1085495068377948360),(475,108207494769468566795665455),(477,8670987648569691291822),(479,8892384591955493183622),(480,12322888955985366491143),(481,108207494796490164559937583),(482,33801217365466830882112354177482867187114928603170),(483,827042477460455760500823244872),(485,120906233110587044828446770),(495,1135020364117237831),(498,129205166882955),(502,4243233054552609906714),(503,13651644576717525745714),(507,70730204160226477888061574),(514,12175328513094859710491),(515,139102919450829),(518,139103993290957),(520,986402130733948992),(521,139100771688618),(523,995415378242396298),(528,55497419007054343473973257905663180870),(530,1053956123936522411),(532,1630361895557537869),(533,1058448728716075162),(534,1855545175393804336),(540,139101173841974),(542,3991985854153201052113576856492454261295464482),(548,1504246261309063238),(554,52780920676377),(576,1139543212648169641),(589,1085496717980950733),(607,139100771729565),(611,1139542662825083061),(615,111225787599529899735916561),(619,130307833077937),(623,12618036865563303231567),(626,1540278906820018198),(643,1558296054712647754),(645,1558296054712582170),(677,846779544618819726),(679,1585329197751697487),(681,12765628834750780792858),(683,72544183090809514660061227),(685,13651644576718465384498),(691,128650578780256),(717,1621357445551554600),(742,277331515939561726010775109666),(754,102814740168732),(767,111225787599529898595065903),(789,1675407238955171892),(822,846816880928945627130434871318),(831,11806479219254303776797),(832,864776898751496253),(833,8633918497494601515146),(834,120409074057386),(837,131955220938833),(838,14315123789751604543522),(839,113813010628742),(842,15089887040847405711394),(843,1062978719843836079),(847,3547451),(849,1585335794821431325),(850,1053944575104409658),(851,1441220604597854264),(853,563012080190840879),(854,3514641),(857,1441214007528095791),(861,3186971),(865,14499591230488700059682),(866,4612194984015730008106),(867,14794739135668052885538),(869,70730204160225930346872970),(871,10884029392041627942946),(873,11031603344631304355874),(880,11142297321521979711530),(881,12618009843414642122777),(889,3547447),(890,990912328102002771),(898,9298086840439994327101),(901,80273610948709),(903,120960977617083),(906,3547457),(911,8634062628076712550547),(916,1080944184179867760),(919,31738066224965565326655522),(920,1139540462124204220),(925,3514703),(926,128650578780214),(927,130305953980587),(928,436884901942657053),(930,139102919286941),(932,3514711),(935,111829881547431942942285874),(940,3514715),(941,129207784661197),(942,1630361895557636173),(946,132505044328583),(954,3449191),(955,2332724718724998253256490438705158),(967,1414215499172503594),(975,13355960682153647882282),(981,113810661916807),(1003,1053962173465092266),(1010,91277847448039477437923375),(1030,80273610948632),(1069,837749804301860922),(1071,864771402066083904),(1072,120410080493714),(1077,8043483057952845250653),(1081,8633923006042299809964),(1083,1053958323832209555),(1089,120410483581133),(1093,8855365002463449587776),(1095,53332287078425),(1096,8855274878243026100282),(1100,6510288950),(1124,102261091672122),(1165,24832065637),(1166,981890277923299383),(1210,100949475365906288218857546),(1216,109417084915129651072598090),(1218,13577312604388730871887),(1219,13429788193594314154028),(1222,108816532138533191453835302),(1223,1134992874849968189),(1224,1080943082252017745),(1225,3481959),(1227,916146359275057856943535570960),(1233,6845833303),(1235,936862533691826311),(1236,1441214007528063023),(1237,8855419025868775497821),(1241,1585329197751664657),(1248,139104596893867),(1251,7490080713748104462364),(1252,1139543212648317130),(1256,80273610948694),(1257,594282251329500161835642519694),(1261,3514721),(1262,34155733486838174628380719),(1266,3416379),(1271,80273610948704),(1273,3481903),(1275,114363102478511),(1277,9298240006267967209642),(1281,12766061192959392145434),(1283,3449175),(1287,3547439),(1294,113811198787734),(1297,113811266068650),(1301,120409073827982),(1303,102814740168794),(1309,96723363286691964153946159),(1311,1085473625686343855),(1323,981897975645864011),(1326,837755299443515453),(1330,6936818041062713122950),(1333,8855414550312466382990),(1334,138553096110173),(1335,1139543212648317098),(1336,131955691233424),(1342,3449203),(1346,13208332681418425950255),(1347,132502963200105),(1348,8634062630277010899082),(1351,119852807610407),(1352,1053947873639292992),(1353,10335928459),(1362,227),(1365,9298145413631751454874),(1369,113813011087535),(1375,14698537099),(1378,129207784136843),(1380,1058466322848465038),(1381,8892393606303452627088),(1386,1058448728581857422),(1390,52780920676407),(1393,3481963),(1398,130303873360014),(1403,8633913992245169840270),(1404,436884901674221593),(1407,3416427),(1410,1139539913039519898),(1424,13356005721448725102666),(1426,12765709902292852490266),(1430,1139539913509298381),(1431,13577312604388663763017),(1436,132506990485703),(1438,113809789468811),(1442,114363102478471),(1443,122105197422654854925770786),(1444,9335151511563212128460),(1448,114363102478536),(1465,34760011924705551143452694),(1466,851278747542053002),(1468,11806425149669825175577),(1478,120410617757883),(1479,103366643843242),(1481,1053944571010342955),(1486,11437499272096421175318),(1488,129207784521837),(1490,1139544860908806301),(1492,76171182131347190535807180),(1494,12618009843415447429145),(1504,111225787599529900205940815),(1509,68723839295536),(1513,102814740168758),(1521,13318999609771288756258),(1522,76473192009122789901680778),(1527,102815746965650),(1528,9335137988668561154249),(1533,1058452027854921882),(1535,8634062628074497917066),(1543,139102986395829),(1552,130306826453197),(1560,102816485294234),(1566,8670987639222433071242),(1567,262473514573395310948597170186),(1573,12765664862997775466522),(1574,13651153627726985224245),(1576,129206508961931),(1580,123616834470152191827386402),(1584,9298244509318241714379),(1587,11437499272096421175334),(1591,114363102445713),(1595,132502896590993),(1597,1058449279075868826),(1599,96218677100678),(1602,896312544523829383),(1612,114363102445743),(1619,16443138194),(1625,98416425255046),(1629,102816082509963),(1634,6442983481),(1636,869297543829471378),(1641,111829918476942290041921591),(1642,112443752373284640605503538),(1651,120410684416142),(1652,139102919409821),(1654,6442836007),(1668,8634058125027579388042),(1681,864790096045736000),(1686,864793943195304000),(1687,986399381686542483),(1691,59485224696296469153607600217912557602),(1693,1139539913509036205),(1695,1135026963334570077),(1696,85221144526906),(1707,806229005225246854),(1722,71032730812578761746538634),(1724,1058470170803527855),(1729,96768768532615),(1730,139104060137653),(1731,117112015798416),(1735,8633913992795529773222),(1741,1139544862318485692),(1745,13355929156955920621615),(1752,113256207949902),(1753,128649974718551),(1758,8634058125027780444298),(1759,1135039612953428137),(1760,1135022565288525917),(1761,1080977166776803382),(1773,120410617364573),(1779,120410617364555),(1781,100949106403997718168084494),(1789,113254932537383),(1791,1085463728806281351),(1795,12987070839973862924305),(1796,1058466873409659027),(1804,262473514573395310948597170203),(1806,932341891634348167),(1810,108202661326189092844003375),(1823,79169199742992),(1824,1134975280180830263),(1825,1085496717980688557),(1826,62126769537071),(1829,7600923328665922953231),(1831,8043483056850581823504),(1832,9298140877039728304144),(1837,262473514573408822846990909467),(1841,1139540462795194525),(1844,594245071879327059109264850984),(1848,8043645193034236928064),(1851,108203104088588605979025455),(1852,1053948423999193194),(1853,9335151511563211907253),(1861,9298239962829606887517),(1862,138546787393625),(1865,76473450479738993033724076),(1873,8855139796093801996316),(1874,8855328947281171587153),(1875,15704342617),(1876,85768417255452),(1879,8855419053355559501905),(1887,1080959577744998449),(1890,15975362285431414972430),(1892,34156102444244244965580829),(1894,1080966725309087856),(1895,12987016787981838704669),(1898,203417369329699),(1899,76473450479738993235148974),(1900,121508921319568),(1901,626468388938715869480406302854),(1902,113262583144512),(1906,109412029908202684592807978),(1909,932341339932147846),(1919,113809789468807),(1922,1139543212648112304),(1925,79167991635984),(1928,1135039063197065312),(1929,1932106369059225679),(1930,842269349062525062),(1932,131948911910951),(1942,96768768688296),(1950,1058448728514699406),(1960,864759854173741120),(1969,1080925487582617655),(1975,103370241563672097019396151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2526951 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb041a8c3d90e5d 0x1d840b280e1043e 0x1bcc0c543538e1a 0x62a1afcced006a) (w 0x8f40c643618342 0x23347628034847b 0x63c1494367927e 0xdae63b80d286d3)) (q (w 0x7ba1b6c1190449 0x14410b43718d2a 0x59c386824b05ce 0x28fa028c035141e) (w 0x834111822700da 0x88e72d81a280db 0x39e412c816f1091 0xed4637880108ea))) (q (q (w 0x3ac3a484610dc6 0x248441388bb01d2 0x5644ad42279d4e 0x22ec4908ea701f6) (w 0x566113890f104e 0x8601080230435 0x8e02b80590501 0x22a02bc1f501a5)) (q (w 0x3cf406941f5877a 0xb9e19a8072844f 0x6b471282c70315 0x22c40f588b8858f) (w 0xcc40ad4375915a 0xde62a0884282b7 0x19b204ec09d01a5 0x72c07d8a0705b2)))) (q (q (q (w 0x414069437586ea 0xdee6bc80d2820b 0x26a1c0c25504dd 0x13b41cc409b86fe) (w 0xef42a7846709d2 0x231c46782db12ea 0x25721c4c8d711a6 0x16a1c5c90d04ba)) (q (w 0x7344f281670e1a 0x5e40bb812880b7 0x963678024871f 0xe4609485570229) (w 0xe4e11884450a15 0x55e233835302ad 0xd4e23185310295 0xbfc34a826b0585))) (q (q (w 0x1e740ab42ff86a6 0xb0a0abc70d02b6 0x15dc4c2415b826e 0x79418843958aea) (w 0x5dc115887c872f 0x24a452b8c4a8733 0x7600e838c8737 0x201a1c6c39b127d)) (q (w 0x17142d64305860a 0x261c140439b83ca 0x1eec66a830b0b5a 0xcbc19886950f32) (w 0x16b2185c1cb14fa 0xc0210ec1e5043a 0x9bc18581c7037e 0x7ba180c5690576))))) (q (q (q (q (w 0x42440a41ef87a2 0x1d6429483928213 0x14335439381d2 0x6162308184800b) (w 0x236a070c26d01c1 0x231a136c8cb0106 0xbe4070439d9122 0x3a4c110800881c3)) (q (w 0x2ea110ced714de 0xf1205dc5d306b2 0xe7e2b48301043a 0xe964a5805b12cd) (w 0xc6a1d3c36f12c1 0x3084332439f873e 0x187c31084871692 0x1b1444243ad8c36))) (q (q (w 0x5f60bc817d10f2 0xece4b582e71051 0x1cc21dcc04101a5 0x1b1446043cf8b7e) (w 0x1cf445d88bd1726 0x5660ac893e87a3 0xf5e22f8c8518fd 0x2582121c3f30485)) (q (w 0x38c4634037806e 0x2a121edc8d31196 0x2e459240b38166 0x232c13688db08c2) (w 0xed463084568173 0xedc4698a850b1e 0x141418b43dd8d4a 0xd434f82a10592)))) (q (q (q (w 0x85c12982aa8543 0x170c20082a1031a 0x22d439e82df0b62 0x6940e68aff10aa) (w 0x10820d2c8b9035e 0x119c2a783bd072a 0xd3a0d7c4ed09d2 0x7140d180ff01fa)) (q (w 0x9b446d83db08ca 0x3b540748749118e 0x85e0e58a7d0926 0x2182150c4690105) (w 0x4fe008813f082a 0x972059c0b31b45 0x1b8c41482ab835e 0x276c3a4873b077a))) (q (q (w 0xb260b3879d01d2 0xd9a18bc2550179 0x34c75f87f9010a 0x25ac123884a86cf) (w 0x8c42a7839d1d5e 0x3a44ed87591a7e 0x59c3e280350d3e 0x11d446480ea848f)) (q (w 0x27da1edc8d70fda 0x10341dd80a913a6 0xf860b8840f154a 0x16d45d4843b13ed) (w 0x2a941f1c40f0776 0x4c07643e187c2 0x7c27781b481db 0x3a44ed80ed81da)))))) (q (q (q (q (q (w 0x20721f3c16f02e2 0x3aa42778e8d01ca 0xf841f340e59a7e 0x7c50185bc87cf) (w 0x8943ac81df154a 0x18c49488cd01d2 0xf9c466816f07c2 0xa5e29a829687c3)) (q (w 0x288a106c9c10419 0x1f921a4c0a90692 0x34c6d18e770bde 0x188473d820d0692) (w 0xd450785690c36 0x2bfc0e58a7d0eea 0x8361538abf039a 0xd26045899101d5))) (q (q (w 0x18840af85211691 0x15a4106861b04e6 0xf6c15384070692 0x72c53e817102b2) (w 0x27dc069420d87c2 0x276c10680ec87b7 0x3b60b7817101d2 0xa22106c5c1052d)) (q (w 0x236c3f6883708ea 0x83440343e791ae 0x9cc12c420d88ea 0xab4751820d12d6) (w 0x59c07687c507ce 0x5bc0b883e102b2 0x7a4021824a81db 0x210c02080d31d7e)))) (q (q (q (w 0x3b449c88cd10da 0xf840ac817102de 0x9cc0d783488087 0x169427e801f1b62) (w 0x1cec0b3879d13b6 0x5c434580eb01d2 0x39c0da40ed8086 0x3a44ed80ed003e)) (q (w 0x10c0b8868b02de 0xfcc5d0810a81db 0xef40c584490472 0x24f400f82b301f6) (w 0x5c43fc881f154a 0x3a439d88cd054e 0x59c3ce80350de6 0x1a2c0768941120e))) (q (q (w 0x3aa076c04302e2 0x10c0b8868b04f2 0x16a41b6851a836b 0x7fc39283c707e6) (w 0x211c412853309ea 0x1cec1d685691346 0x14840e58a7d01d2 0x7a0ffc2a7096a)) (q (w 0x3aa4764881d01ce 0x3a44ed824d03fe 0x1e741ca80eb0462 0x3b40ac816f02ce) (w 0x6d402181710d16 0x253c0ff89aa81cf 0x5bc0da80e711ae 0x3b411880eb02b2))))) (q (q (q (q (w 0xab402181710d16 0x10c0b8868b02de 0x1041b3890681cf 0x10c0b880ed01ce) (w 0x10e02580418002 0x3ac290818514d9 0x39e07489db01e2 0x118420789f70775)) (q (w 0xa9c00f82ad01ca 0x10c0b780e71192 0x2a408840e5954a 0x2acc1d0803d01d7) (w 0x9e2076c40f0776 0x7c058c1b30162 0x5bc0b880e501e3 0x288a072c0010086))) (q (q (w 0x379c14041118506 0x72c53e861f090e 0xa0c0548002830b 0xa2423083dd01a6) (w 0x72c3ba88db106e 0xefc005806c8007 0x5bc14180eb0222 0xb7c12a8a8680db)) (q (w 0xdc0f487e51cee 0xa9c03680d30492 0x5bc02081590006 0x72c3ba8035141e) (w 0xe00080e50086 0x5c40b7804301e1 0x3b403140038006 0x44668aa50526)))) (q (q (q (w 0x12c4a2833b0056 0xde0b78843119a 0xd140c5807b01dd 0x16f400f83f301f6) (w 0x2a94153831103be 0xd4379869f0002 0x251419d8037120e 0xac466893d0096)) (q (w 0xc0b78843103e 0x5fc13440038082 0xde15383ac8057 0x6ea020c0fb1025) (w 0x80406940438466 0x18e05380d28097 0x2aa036c0a301a5 0x94406940a38466))) (q (q (w 0x2ae13f80d2814f 0x34a072c2330415 0x2a40694097812e 0x3ae57b80d28153) (w 0x34a076caed01a5 0x8cc5ba40ef9566 0x446119887681e3 0x30f20bfcc7f01a5)) (q (w 0x342406941b38466 0x6ee65d80d2836b 0x34a0ffc23317c9 0x299406942019aea) (w 0x83650e80d28417 0x34a126cd8301a5 0x269c06942519932 0x46e08d80d284b3))))))) (q (q (q (q (q (q (w 0x3b6a13fc2330775 0x8cc11042838466 0xa2611986828443 0x122159c2330849) (w 0x31ec06940498466 0xd2621580d28677 0x34a1b3c6cb01a5 0x8cc439411f823e)) (q (w 0xe5634b80d286db 0x34a1d0cd3b01a5 0x8cc0a143bb9e5a 0xefe6ff80d28287) (w 0x34a1e3cad501a5 0x8cc15b43dd8822 0xb9617280d2856f 0x34a165c2330595))) (q (q (w 0x28406943e18fae 0xf9e70e80d28143 0x34a0a3c233028d 0x15406941a7834e) (w 0x8ce78a80d280ab 0x34a101c20301a5 0x8a406943e99dd6 0xfc66c780d28453)) (q (w 0x34a033c06701a5 0xf5c06943238646 0x2e605c80d287af 0x204a04fc09f18a1) (w 0x233446383bd0dc6 0x223c0af40d391a6 0x223c4d9843887eb 0x20440b887eb1166)))) (q (q (q (w 0xfe600181670ec2 0xfe4460853507e9 0x22cc408816f106a 0x95405340038006) (w 0x1bcc633826f0342 0x164412243f5806a 0x90403b810b0662 0xcb4120410b8136)) (q (w 0xfe607f81d4848b 0xfee054813302a1 0x1e3a1fec16d0fd9 0x103c0a883d703be) (w 0xffe035801a87af 0x3dba200c20901c5 0x100e1ee88e30926 0x25d40d785030055))) (q (q (w 0x100c46f825d0a9e 0x230c47588e511de 0x1e743b081cd0006 0x3a43a4873b02ce) (w 0x68402081688807 0x1bcc1378255014e 0x100c1c38041806a 0x2a42d280010036)) (q (w 0x94c07f82d8880f 0x63448e81370056 0x202419883fb0d2a 0x26c3a08241085a) (w 0xbec17a88211016 0xc070840707ea 0x1a7c0b3870d039a 0x400d8403006a))))) (q (q (q (q (w 0xfd204dc0a90b4a 0x100c04d88d71ec6 0x2a42d280010036 0x233456e83f48137) (w 0x6c20180a90136 0x153a04dc5a50002 0xb6c1c4839d0802 0x233c46988d7118e)) (q (w 0x1cec0b3876110b2 0xc8a16cc0e90e92 0xfd41388239030e 0x1bcc1378b9d18ce) (w 0x61e074873b006a 0xb2410484ff039d 0x9742a783bd12ea 0x2084405881908ce))) (q (q (w 0x16940c382fb104a 0x59c3b0801b0002 0xb640a680e90e76 0x1d2400d80010b4a) (w 0x7b440f414d81d2 0x100c04d814d15ba 0x42d280350de6 0x3fc11f409b8036)) (q (w 0x1b840c582bd02f2 0x1ed4315414d835a 0x12ec16280ff040a 0x62c15e81270a0e) (w 0xac2498cd30312 0x23ac47182a7035a 0x191c00188c310ba 0x1d6401a86f3039a)))) (q (q (q (w 0x61e0e58a7d01d2 0xa1c370805300fd 0x67a029c85911a6 0xa9c198814d10ea) (w 0x38414582c100a6 0x59c38682611c8a 0x29f401a86f3141e 0x49c102407f8396)) (q (w 0xaf40f0802b0032 0x3c64499872918ce 0x1fc43e804f11ae 0x246c0d983f3030e) (w 0x2a9413f801b013e 0x283c0e686470b4a 0x72c53e80350de6 0x6a00cc09b0002))) (q (q (w 0x9742a7818b0412 0x237c44582a7035a 0x239c47588e511de 0x1d8400188c310ba) (w 0x1cec01a86f302ce 0x15cc30d402b81d2 0xddc48441278af2 0x6c03f8575128e)) (q (w 0xac0e587750c8e 0x3c647b18c6680ff 0x1bcc015807f11ae 0x169400c8001006a) (w 0x25c3f640198136 0xe1c137804104e2 0x38417a80528057 0x235c01482611c8a)))))) (q (q (q (q (q (w 0x1c3400188cf1186 0x10601a8a0f02ce 0x9bc41b827107f9 0x1c3400188c30386) (w 0x230c46b838702ce 0x14e00c800311b6 0x1fe41c816d0fdd 0x23cc47181d91c0e)) (q (w 0x390204dc8e511de 0xf8c04d83f500b6 0x642d280030152 0x59c3e28761154a) (w 0x3a43ac80350d3e 0xa9c0e58a7d024e 0x6bc00d409b80a6 0x222c12e8083029b))) (q (q (w 0x61e47788f311be 0x1e743b088eb11ca 0x67e074873b02ce 0xfd41388097100d) (w 0x153c25a810b04de 0x25ac48a846704ba 0x67c02d894512c2 0x1a7c53e81270136)) (q (w 0xd40e587610f3a 0x642d2800302ce 0x62a029c053054e 0x98c0d68c670212) (w 0x42615388eb0137 0x59c38686ab1475 0x9fc08483b30217 0x10455280190006)))) (q (q (q (w 0x42601a86f30b4a 0x1e743b0818711d5 0x61e074873b02ce 0x23414b85270255) (w 0xbd435d85cd0196 0x84c149825704b6 0x1a9c0f0818b06a6 0x3c6448883351796)) (q (w 0x42c4b5887d12ba 0x29f40938109030e 0x1d843e28a0f0de6 0xd40e582a70e1a) (w 0x14c1b1804102ce 0x6600c85a50006 0x6a020c6e31029 0x16c416402b8056))) (q (q (w 0xfd453e82fb024e 0x14e05482a70396 0x216c12a803d014d 0x63c09d824107ae) (w 0xfec1ee81511592 0x1a7c10180030152 0x6400040a7806a 0x222c04188e28033)) (q (w 0x1d24069410991e6 0x13b472d40d381d2 0x68c31180830522 0x124c66988f304c6) (w 0x169406a801b045a 0xf7447188e70882 0x88413f809a830f 0x23ac47282a7030e))))) (q (q (q (q (w 0x1bcc00c80031186 0x2a940e58a7d006a 0x1104596822c8137 0x3cc5b9801a830f) (w 0xf6c10683b507e6 0x149c230811904a2 0x29c465826d0172 0x61c46d80e90eb2)) (q (w 0x13a411140a7954a 0xf5400d849304d2 0x232c1368527038a 0x233446d80a704fe) (w 0x61c22085a5119e 0x319a053c019154a 0x1bcc4b081ad1c82 0x3fc00d40b9806a))) (q (q (w 0x62c0658205031f 0xc4c0bc82350d1a 0x95c12d82f50526 0x2f2c353833506de) (w 0xa9c09380530172 0x2a9404d8187014e 0x59c38680190b4a 0x29f401a869f0de6)) (q (w 0x23ca029c0010396 0xbec1c0409b8172 0xcb43178d9a814f 0x3c1418880ab0756) (w 0x174c537819b03be 0x14c06940b98936 0x16c46f40d38036 0x72c53e8127122a)))) (q (q (q (w 0x3b74020419f854e 0x20b2020c01b11ca 0x16c4a283df0dc6 0x29f405c81270082) (w 0x3a40e5869f0e92 0x6c55285a5006a 0x6400180d3054e 0x85c00d404180a6)) (q (w 0x233c46680b99196 0x64552804100de 0xb5c03f40d380a6 0x238c479852703b2) (w 0x1a7c0b387c511ca 0x1fe0748759006a 0x319c19881a90d29 0x1c17d807303e2))) (q (q (w 0xd437981670e1a 0xa9c0e58a7d024e 0x6be49b882d000f 0x16c442894512c2) (w 0x67c53e812700fe 0x1bc06982a70396 0x14c2d280030082 0x1060008019154a)) (q (w 0x16e4a282e7103d 0xaf407f81d702b5 0x84c0c5801b06a6 0x237c47982a7035a) (w 0x217447388eb11ca 0x59c3b080031186 0x88402980350de6 0x1fe0208019154a)))))))) (q (q (q (q (q (q (q (w 0x137c13784e9021d 0x1194306877704aa 0x224043858f08c2 0xd141bb83530892) (w 0x234c46388db077a 0x1d842f58859119e 0x3a43a4873b02ce 0x782043c1cb0eea)) (q (w 0xd1463382bd026a 0x24544428961035a 0xaf41fc818a8113 0x5e40f38235168e) (w 0x1a9c1b78bcb05ea 0x1c3415381270112 0xd43798a0f02ce 0x2332044c1cb14fa))) (q (q (w 0x6cc1f98089010e 0x884029801b027e 0x1fc0208019154a 0x22646780b8810f) (w 0x62c065818f03a9 0x79c11a8293168e 0xcd45e582f502f2 0x26c09386a706de)) (q (w 0x1c340018089054e 0x29f401a86f302ce 0x16c46640898396 0x14c03f80870112) (w 0x10400c8aa50442 0x5dc01240198002 0x319c198832f037e 0xd437982bb04de)))) (q (q (q (w 0xa9c0e58a7d024e 0x1062078860804b 0x1bcc34f811d0705 0x31ba029c3350e2a) (w 0x4ec106405b88fa 0x21e08488e480ff 0x230a044cb2f0479 0xae46b80030056)) (q (w 0x144c4e385690759 0xa4c0778a5d0666 0xfa408c8133007a 0x62c079807f041a) (w 0xf7455f82ef0342 0xd4379800309fa 0xa9c00c81cb14fa 0x6da03fc0a90882))) (q (q (w 0x89408c820d0076 0x26e1f081df034e 0x1fe00c80a900fe 0x2a4411885210759) (w 0x72c53e88e51116 0x72c53e80368173 0x256c0a6821e806f 0x1d8449f8963121e)) (q (w 0x3a439d81670f3a 0xb145ce40cb89fa 0x1ee400d8cd509a6 0x57c21483d503b6) (w 0xdc25885210462 0xd4379861f0c36 0xa9c09381cd15fe 0x34e32381cb14fa))))) (q (q (q (q (w 0x34c2b4812d0049 0x4bc17a83a281a7 0xdc2a083790322 0x34c43689410ace) (w 0x1c3400180b90196 0x29f4153812702ce 0x1fc32380190396 0x29f41f740378056)) (q (w 0xcbc19040b98396 0x5dc0d880cf04ce 0x319c5ce826f0576 0xa9c09380350de6) (w 0x1c3407081cb14fa 0x1c41340cb82ce 0x21e4487895b1262 0x5b43454007927e))) (q (q (w 0x72c53e855a81a7 0x13b40ed87b881df 0x32c17a801b19aa 0x87c2a783190eba) (w 0x187c30d84b101de 0x2bfc0b387610ad2 0x29f41538127039a 0x148c0f740ef8396)) (q (w 0x153c62c82bf01f2 0x55c49782f508ce 0x21d4012838b121a 0x49c0b3876101de) (w 0x1c0e58a7d054e 0x21f41cf895c81df 0x49c0e68aff0eea 0x4260e58a7d054e)))) (q (q (q (w 0x187c18c8cc50195 0x3bc49e89070ace 0xdc05c80070212 0x29f4001864700fe) (w 0x640e68aff0396 0xda2003c02b054e 0xde00181190266 0x83417780f306c1)) (q (w 0x1fe00c80a9157e 0x187c1f985210de9 0x2a44590854f0173 0x23cc47788df11da) (w 0x29f40b3876111ca 0x32e0e68aff0396 0x59c3b08ddb0a9d 0x29f42b4861f090e))) (q (q (w 0x222077c2a70396 0xe6c2e082cd0c4a 0x15a430d80ef122a 0x49c0e68aff0f3a) (w 0x3840e58a7d054e 0xd42044c1670e1a 0x55c17a8bc104ce 0x941c5890d12c2)) (q (w 0x59c3ce817d0112 0xf541e04089874a 0x39a413a82050586 0x1a3434a84b101a2) (w 0xc6414982f505f2 0x8741a9861f0c36 0x24442b483350d4e 0x21f44ae896b0636)))))) (q (q (q (q (q (w 0x59c3b0870d0112 0x73457f80e90e76 0xe940e58a7d024e 0xd4379807f0196) (w 0x1c00182a7006e 0x232044c02b0032 0x25142b389810172 0x1fc06580891e22)) (q (w 0xd43798003006e 0x73457f81cb14fa 0x1c01582a70032 0x64054809a806f) (w 0x245203fc0370056 0x29b2044c961035e 0x133c1668e5102da 0x59c3ce817d0112))) (q (q (w 0xdc03f8087074a 0xac00c80070006 0x91c06980828113 0x2244b589111266) (w 0xdc03f8087074a 0xac00c80070006 0x1fc04383a506e6 0xc0158007006e)) (q (w 0x1e00c81cd15fe 0x64c36382a90795 0x8ac10a80210057 0x164c35982f50722) (w 0x230c46b8029035a 0x234c35283b711aa 0x1c340018859119e 0x1dd401a8a0f02ce)))) (q (q (q (w 0x1c00c81cb14fa 0x1f942f78da28053 0x23bc4768a910786 0x64413403791d6) (w 0x1c344b18b7900ff 0x1c014803702ce 0x72c3ba81cd15fe 0xc00c8035141e)) (q (w 0x1f941bf8c668113 0x2361538249035a 0x16fc1298e63151d 0x8ac090818d0356) (w 0x2974130828b01c2 0xcbc198808d12ba 0xfb41248399065a 0x49c01b808903d2))) (q (q (w 0x1c340018029054e 0x1bcc50781670f3a 0x72c53e8775006a 0x1c00c81cd15fe) (w 0xdc46140298c8e 0x1dd401a8a0f0006 0x640e68aff0396 0x11644634037800e)) (q (w 0xfcc223846100f6 0x2c842ff8391076a 0x235c46d81ad150a 0x1e7446986a511aa) (w 0x1dd401a8a0f02ce 0x640e68aff0396 0x2260148037000e 0x1c00c810b12c5))))) (q (q (q (q (w 0x26e0448029006e 0xa9c0f4808d074d 0xa4044809b0173 0x283c3798007006e) (w 0xc42003c001006a 0x832014c1e50672 0xfc201bc0a901d6 0xd2a044c1a104aa)) (q (w 0x6240de809b853e 0xfc408d81a10372 0xaec13782550432 0x216402686470032) (w 0x1c00188c3119e 0xbec00080350de6 0x52400188c31026 0x34e5f1859a8197))) (q (q (w 0xb8c05781bd07a6 0xfc408d81a10372 0x9bc1a0833d04aa 0x216402685eb0576) (w 0xc46188d5119e 0x40e5877511a6 0x230c1c380070032 0x2be06588370006)) (q (w 0x62410c825b0135 0xd437982bb04de 0x78c12b86e08137 0x26c19e843c8197) (w 0x1a941e282bb04de 0x216432380070bd6 0x29f43ba81ad119e 0xd450780cb0396)))) (q (q (q (w 0x235400188c311a6 0x26e05780010032 0x2be00183ff1739 0x141401180d10255) (w 0x1b1c0f28061044a 0x33543da87b70d76 0x205405782f705fa 0xd437986470292)) (q (w 0x187c476885d024e 0xa9c00c80031522 0x3352011c1cb14fa 0xc6415c82050f6a) (w 0xdc05588df1a46 0x6c407980cf07e2 0x191c6338b9d0342 0x2bfc01a86f3009a))) (q (q (w 0x64476885d039a 0x29f4153861f0006 0x1b1a030c0070396 0x70466a87b70052) (w 0x8c41c8061058a 0x23b404a88eb1522 0x191c00c800310ba 0x49c3ba80350d3e)) (q (w 0x26c0e58a7d054e 0xa61cb83c48047 0x64633808904dd 0x1c01a86f3009a) (w 0x18617d807e809b 0x1a7c2b4830b0051 0x73457f8775006a 0x72c53e82a7024e))))))) (q (q (q (q (q (q (w 0x17ac412802985f2 0x13417d80070c8e 0x13417d80611016 0x8e000809b0046) (w 0x2a440f481ad0165 0x1dd442e88ed11d6 0xa9c09381cd15fe 0x211a026c1cb14fa)) (q (w 0xb540d687ff02da 0x59c3868c67053a 0x8c02680350de6 0xc00c86470136) (w 0x283c046882680c3 0x1fe17d80350de6 0x13403082fb104a 0x26c32380190006))) (q (q (w 0xda011c0010046 0x319c5ce81a101e6 0xe1430540378032 0x77c16f85bf0ca2) (w 0x9bc12a8dbf0776 0x59c3b0870d02a6 0x233446988db070e 0x8c00188d51186)) (q (w 0x2582030c0070032 0xeea014c8850052 0xdbc12a81df1b7e 0xc82014c0291796) (w 0x6c40d480cf0632 0xdc6338b9d11be 0x23b4479839b10ba 0xde00c80230006)))) (q (q (q (w 0xba418980d103a9 0x226001885d054e 0x57c0a5842904d5 0x26340d880890c9e) (w 0x63436186950efe 0x187c01b81c10606 0x2a4447986250736 0x23b4472809511d6)) (q (w 0x59c3b085eb10ba 0x1dd401a869f0de6 0xa9c09381cd15fe 0x8c03081cb14fa) (w 0xde0018019000e 0x1a9c01288850601 0x73457f81670e1a 0x72c53e82a7024e))) (q (q (w 0xa9c01b83a50052 0x8c00385eb00c2 0xcfc21e40258032 0x59c386815304de) (w 0x34da014c1cb0eea 0x32c01482f505f2 0x1a9446988db035a 0x216446788d51186)) (q (w 0x283c00385eb0006 0x8c0e58775006a 0x19346d140078032 0x254548804d0492) (w 0xa9c0e68aff11da 0x256c03f80528053 0x1c01480b912ce 0xd450786f3004a))))) (q (q (q (q (w 0x400c80230006 0xd1c441817a800f 0x8e00380648033 0x7e2012c3f706cd) (w 0x3541164029865a 0x1c45340378882 0xc340928050809b 0x27c0d983f31896)) (q (w 0x1d641978331003e 0x22c413080e90482 0x22a445a88bd1172 0x9fc02680070006) (w 0x22c2028caa50046 0x20d40d283f319d2 0x984097824b0502 0x1cf41e88b931176))) (q (q (w 0x1c00188a9117a 0x402680510046 0x1467388268809b 0x16fc0b682971069) (w 0x95412f87eb06ca 0x23040b38bcb0f8a 0x3dc013800080a7 0x22cc02980070882)) (q (w 0x1c00188a9114e 0xdc2026c04d0046 0xb040e48331085a 0x1dc0b384e909da) (w 0x7c0a2828b1c8a 0x22d445e8dc304c2 0xc45488a710aa 0x22cc0268023000e)))) (q (q (q (w 0x95c17f401f800e 0x2092029cbcb0d4e 0x18640c87e11bd6 0x206440e80e31049) (w 0x108c07a824080ef 0x2e4c6d1830b0b62 0x2304110873d1176 0x204401881f100a6)) (q (w 0x744386876115c6 0x22a42f58aa502ce 0x22d442a88a70006 0x134456801f1166) (w 0xe0008023000e 0x2a941bd40078612 0x2a2200fc003081e 0x30c419581bb015a))) (q (q (w 0xabc00140238006 0x1361a680028063 0xa029c3570005 0x12c001407f83fa) (w 0x2260a080028097 0xa046c13d0005 0x4e400140958262 0x27e19380028137)) (q (w 0xa055c3290005 0xd6c00140af864a 0x2e619580028167 0xa02bc0570005) (w 0xc7400140cb83f6 0x3465178002819f 0xa075c1110005 0x303c00140ef97f6)))))) (q (q (q (q (q (w 0x4265e9800281eb 0xa085ca2b0005 0x6ec001410f9992 0x46e0ff80028223) (w 0xa08ec0071a81 0x80400141219a5a 0x4ae6c28002824b 0xa096c20b0005)) (q (w 0x1c0f9412f9a5e 0x4c63a28002800f 0xa099c2830005 0x3b3400141358bca) (w 0x4ee14480028273 0xa09ecb8f0005 0xd24001413f8676 0x51638780028283))) (q (q (w 0xa08fc11f0005 0xdb400141498e3e 0x5361ca80028297 0xa0abc2270005) (w 0x36c00141438286 0x56e1f2800281b7 0xa0bbcb8d0005 0x152c001417b878e)) (q (w 0x62e5f7800282fb 0xa0c6c4bf0005 0x104c001418f9c86 0x64e17280028323) (w 0xa0cfcba50005 0x35c00140a18142 0x686618800281af 0xa0d2c6850005)))) (q (q (q (w 0x8a400141a78466 0x17e02f80028353 0xa04ec09d0005 0x1f4001406780ce) (w 0x25ac040884a8007 0x21f44a788ef1282 0xe46ed823080fb 0x58c1e4803f1d4a)) (q (w 0x245201fc1f70812 0x25120d5c945060a 0xf41b341af8d02 0x22b201ec06307ce) (w 0x18e45c88b11dca 0x4920d8cac50249 0x20f2088c1b10222 0x442022c04504ba))) (q (q (w 0x15dc1684111954a 0x14a413441258af2 0xf6c06680048363 0x1cc2002c0a91b7a) (w 0xf46de800509ae 0x154a002c0a9004a 0x6c441e403d8a52 0x1e7c04540cd920a)) (q (w 0x74414a8ae31d4e 0x5fc0ef80010036 0x7dc1f980f3003e 0x5fe044820d0152) (w 0x14840bf82ed04b1 0x22410680390a32 0x27ec6c3810482ff 0x83c33181610a92))))) (q (q (q (q (w 0x2b408f814d0a32 0x684552875b012e 0x12c04e8141027e 0x2eb403041058112) (w 0x339c02a807b00ca 0x69c5448149090e 0x22400d80230352 0x41407487490e76)) (q (w 0x7d46d8405582fe 0x19600d81cf052a 0x2a24085848701e6 0x41402a800b00da) (w 0x207a02ac08902fe 0x4b4196810b80e6 0x934053881e823f 0x8341dc83dd023e))) (q (q (w 0x53a00fc089003e 0x77c0c28a89090e 0x22401185670352 0x241c1de893f1166) (w 0x3a43a4893d0036 0x22cc00f81050002 0xec012401f80aa 0x284106809d036a)) (q (w 0x13bc1ba40238152 0x1ec04b8060804b 0x94074873b02d6 0x15600d801f0046) (w 0x1d2402a80f300ed 0x7c011802501d2 0x1da02ac0010036 0x19c14c4061804a)))) (q (q (q (w 0x2a942db80ed0c06 0x3140bd81570096 0x2a40c9817b04a2 0x1604680048097) (w 0x24bc498824307b5 0x6c118826908c2 0x29b400083e103be 0x12c1f080cf000a)) (q (w 0x23404a8119003e 0x7c088404b80aa 0x21ac03c40678096 0x23404a811901a2) (w 0x3b3c40e40978136 0x25404ec1131012 0x24c2053c1670ec2 0x14842df8269003a))) (q (q (w 0x18200ec0f50256 0xefc00740ed81e6 0x77c02b801d014e 0x9404a8119019a) (w 0x3a43ac809700da 0x91409e400f8036 0x393c4d580f504e2 0x7634582310a42)) (q (w 0x15e0b387610139 0x3c02b836b02e9 0x25408c80cd01ae 0x1540258067004a) (w 0x2072007c01b003e 0x940078a6d04d2 0x25408c801f0036 0x3e000804b00aa))))))))) (q (q (q (q (q (q (q (w 0xe8412880c50531 0x64c0ab817b030e 0x12025c0d70152 0x28402583e1019e) (w 0x29b413440058046 0x24a400d8aa5000a 0x8c04a8119001e 0xba002c001003e)) (q (w 0x3ec07e83d50476 0x74c39d875901fe 0x3a42b381cf01f2 0x44424981eb127e) (w 0x24a443689391166 0x449e8907077a 0x6c00f800f000a 0x3e04b89d0800b))) (q (q (w 0x22ea00fc1a10029 0x684107402380c6 0x1a017c0b90322 0x622003c2150da6) (w 0x34a025c29f05ea 0xa1c15881c703c6 0xbe4003822a80ab 0x1e1308e451352)) (q (w 0x15e0e889f30245 0x15a031c2c709c9 0x2ce422e806780f6 0x132c12a8163068e) (w 0x242898433082e 0x77c067866b0cce 0x29bc2e980031392 0x152001caa5000a)))) (q (q (q (w 0xf4c0e58a7d189a 0x264c73b81ad0436 0x86a004c5eb03a2 0xe6442e406d866e) (w 0x724015409782f2 0x29f4010823704de 0x78c0e587751cee 0x1bcc0d6804b00da)) (q (w 0x98402a4021806a 0x283c0258021022a 0x39dc1e980350de6 0x6b410d81cb0eea) (w 0xae02984c68043 0x62a024c0cb0091 0x39c42a7404b8302 0x2392029c8df11ca))) (q (q (w 0x1c54022881f16f2 0xad408d4045806a 0x4d2036c00b001a 0x27608e80d105a6) (w 0x4cc047c08f1525 0x77c09e40a1800a 0x9847228057065a 0x32cc0b5807b00a6)) (q (w 0x4402781430236 0x3a44ed80050142 0x1b6002806d02da 0x36cc404803d103d) (w 0x1145bc891d04f2 0x11c02e81130516 0x5b403681190112 0x3a44ed8759000a))))) (q (q (q (q (w 0x392a01ec0350e2a 0x77c1968057056e 0x8bc15a818b015e 0x140518d56808b) (w 0x4408d800d008f 0x572022c005008a 0x2054035888b09de 0x37ea02ec8e51dba)) (q (w 0x1b63898ced1e26 0x77c0b282a30a42 0x37c0d2832d028a 0x141308cb301b6) (w 0x2bc0ef80288143 0x27746fd4029834a 0x77414782f319da 0x4f4017832d0b42))) (q (q (w 0x18e40ee402f84c2 0x1cfc1aa86670b42 0x1484017807f01e2 0x56c056814502ee) (w 0xa401882610052 0x5ac03d80bf0182 0x81c02e82610142 0x14021804b009e)) (q (w 0xa6582815b0036 0x984359806d0545 0xbec18f8152805f 0x250441488bd04e6) (w 0xcb40a28521005e 0xad41d480af094e 0x77c39f812b0336 0x62c43080f300ba)))) (q (q (q (w 0x2c14014800d0126 0x8aa014c01b000a 0x3b4089805d19da 0x62c02581df0126) (w 0x3a44ed8749000a 0x19a017c035141e 0xcb404f817d03be 0x14c13086b30063)) (q (w 0x276c38a802f009e 0x56c01480e9006a 0xa60b6801b000a 0xf600d802b0079) (w 0x3cc076845500ed 0x2022021c0e90e92 0x37ec54780250726 0x283c115805719da))) (q (q (w 0x17408b8261006a 0x22407489db0226 0xf40148119011a 0x2a9400d800502da) (w 0x11c0c681748053 0x62c0ef80bc807b 0x56c01e800d00a7 0xac022403d800a)) (q (w 0x14014822f007a 0x77c00e8e70807b 0x22404a80bd0462 0x8bc3458147007a) (w 0x7600d80050052 0x62c15a819901c9 0xf600680298276 0x11613080311c89)))))) (q (q (q (q (q (w 0x15e027801b00ba 0x1c144c782ab19d9 0x276c39d8e450456 0x1e7401a8a0f01d2) (w 0x3a2c0ca406782ce 0x3a44ed80671282 0x5b402e802f09fa 0x15c0c581df0036)) (q (w 0x7400285a502b6 0x19e047804a805f 0x24fa02bc00500ae 0x2ffc021406d851a) (w 0x6c0b6805d061e 0x15c005800d0126 0x1401780350e2a 0x44023402f803a))) (q (q (w 0x2f40ef818b0172 0x10e002802f045e 0x10c006822f00a5 0x6ba017c005005e) (w 0x276c72287050a9e 0x29b404380e900fa 0xbc08c8089012a 0x22c200ec01d000a)) (q (w 0x6c05b802f923a 0xc601882408087 0x20b4414867f1011 0x2aa023c30f05f6) (w 0xaca029c1810306 0x12c0c5815b0196 0xbaa02bc01d000a 0x20540b484ef052a)))) (q (q (q (w 0x1bcc074874900d6 0x6b445488e5006a 0x11402ec8eb1152 0x1402b804f0036) (w 0x16cc18a8e44808b 0x11ec1a1841b0226 0x191202bc00502da 0x63417983eb194e)) (q (w 0x5d41658a6b090a 0x117c0c5800500ae 0xab4459405782aa 0x11e01a8715008e) (w 0x92c676803f0085 0x5b411782cb14e2 0xcc2308057008e 0x276c0c5805d03be))) (q (q (w 0xb401d801b01d2 0x1eac77f80a50072 0x14022800b001a 0x2be413b402d803a) (w 0x11c4134815f091a 0x21ac132824f04c2 0x48409c809d0e16 0x46408e810901a2)) (q (w 0x22404d8095011a 0x239402888e28073 0x11ec1e7835c807f 0xba021c00508c2) (w 0x10c5a283f31896 0x44c722828b065a 0x3a44ed8759000a 0x6c01f81670f3a))))) (q (q (q (q (w 0x11d41698846805f 0x33b47858a8f035a 0xd45078715000e 0x10b409b8012800f) (w 0x52c10880d90d2a 0x1c2d2802b056a 0x1c5400d816701c2 0x72c53e891b006a)) (q (w 0xb2c15b82c1065a 0x1e07489db00ea 0x25044d582691265 0x7401780068027) (w 0x283c04b80390136 0xfc0098261006a 0x46404480950036 0x2102003c005005a))) (q (q (w 0x29b413489370cfe 0x1c5401f8013000e 0x22404a80350036 0x1e002802d0232) (w 0x2182009c1df0315 0x760c5804b00d2 0x1fcc3ff828d1001 0x8e01180bd04be)) (q (w 0x20643f0846905b9 0x4c011402b804a 0x12c0ad808f0122 0x7400d81cd15fe) (w 0x17400d4013800a 0x4ac24083aa803b 0x2ec2e98a6f06b2 0x22c03188988047)))) (q (q (q (w 0x19414a84d104f2 0x3a43a4801b01e6 0x72c3ba80350de6 0x167c39f801e805b) (w 0x304555860d0c16 0x63c011816d0186 0x5ac0028143154a 0x44002816b0146)) (q (w 0xcb408588b2803f 0x7400f80db005a 0x4c0a18aa50eb6 0x141a00ec005000e) (w 0x7ac2498527069e 0x207441680ff08ca 0x202c4088819104a 0x1d24012806105ba))) (q (q (w 0x8e07489db0eb2 0x207c49e80fb01c5 0x8c48388b31252 0x3a43a48aa500de) (w 0x20941468826805b 0x3ec1af402f9022 0x156c01780251166 0xe600d81cb14fa)) (q (w 0x241c459806d1279 0xa6c08d80230087 0x29f448d802d0072 0x32400d801d0396) (w 0x1c00280130022 0x760ad804a8027 0x22c27782c71021 0x6c032829504f2))))))) (q (q (q (q (q (q (w 0x72c3ba80350de6 0x24c18b8aca8073 0x77c002803901e6 0x21842d98aa50936) (w 0x4c006818b000e 0x37ec1508f0a8073 0x1ec0d58129151e 0x283c076816b0126)) (q (w 0x1bc07480350e92 0x14552801b0072 0x340c581df000e 0x2c00280290026) (w 0x18a01cc013001a 0x1bcc3ba816b01e6 0xd40e5807b0e92 0x24f41de834501d2))) (q (q (w 0x6c43083f3000a 0x3401c88b3120e 0x38c04540458026 0x1fe404980f302e6) (w 0x6c3a48a0f05e2 0x11449480e9006a 0x34002818b03be 0x22cc47289070026)) (q (w 0x26476c40138072 0x5442078e09025e 0x1c01b80128073 0xf3402d8e3e806f) (w 0x95412f83af0752 0x17419682bb02ca 0x1c009800501b6 0x11600d80350e2a)))) (q (q (q (w 0x13b4274846f1c31 0x20c24982690346 0x23cc13187ef1ea2 0x1fe2023c8e511c6) (w 0x11845a883f30346 0x1fdc0cb83a90926 0x95412f83af100e 0x5ac04c80470062)) (q (w 0x110400280d5008a 0x3a44ed80370b4a 0x6c0e58a7d1236 0x1c009801d0072) (w 0xe605980c6806f 0x11c4598101103d 0x246c01c82dd032e 0x72c4ed871514fa))) (q (q (w 0x11840ba80e9006a 0xec019801b00b6 0x1d940528eff02a2 0x110400285a5006e) (w 0x15201bc0070026 0x23cc1318c4d07b2 0x23ac4768a910786 0x1dd447388e51152)) (q (w 0x283c1c781cb14fa 0x32cc08d4039806a 0x1404c808f02d6 0x11e0988174808b) (w 0x2fc41d8819f02e9 0x110407b863b0c6e 0x1c0098045008e 0x32cc09d4045806e))))) (q (q (q (q (w 0x4ea023c005157e 0x14081801101ba 0x14ec0ba4011806e 0xa407581450032) (w 0x11401b8007000a 0x440b58099167a 0x97c12240198026 0x1400b805310be)) (q (w 0xa6c12f8996802f 0x72c53e813b0062 0x1c2f580050072 0x5c00c807b008a) (w 0x4459e816b0132 0x4600980370036 0xdc008800b0079 0x204420400b800a))) (q (q (w 0x9a44948869126e 0x246c001801194da 0x6c01f81cb14fa 0x22404a8119000e) (w 0x15a401040138016 0x208441388251016 0x334012802e802f 0x3a43ac801b071a)) (q (w 0x25408c80050026 0x3a009c00b0112 0x3e044809b011a 0x19a41968073002d) (w 0x3dc0138637033a 0x110400286470006 0x3c48d8011014a 0x3a40e5875914fa)))) (q (q (q (w 0x464003801b007e 0x4c0058089012a 0x5c405881468007 0xc00d80d702de) (w 0xc1c3224007800a 0x152426284cb0b3e 0x37c0268145002a 0x3bc24d801f01b6)) (q (w 0x49449c400b82de 0x2c0168a6d12ae 0x6c06b8aa5000e 0xc00e816f0192) (w 0x43c024804a800f 0xac021400b800a 0x1d8406b800b00ce 0x1c002801b02ce))) (q (q (w 0x3ac6e0400f8006 0x24a424981d302de 0x35c00d8159120e 0x8c00281430006) (w 0x3c06481431236 0x35c00d81cb14fa 0x1e0018005000e 0x33b450780850251)) (q (w 0x2c401a89070ff2 0x340b7818b03be 0x1c0b8801b01ae 0x2072003c003000a) (w 0x29b41348929004a 0x22404a80d70036 0x1e00180070232 0x103c5558aa50eb5)))))) (q (q (q (q (w 0xb84459400f81ae 0x4653680e901ce 0x1e413e84050345 0x11bc40e827b0926) (w 0x8c474684ef09d2 0x29f448d80e90eb2 0x1ec05a40138396 0x4343478071083e)) (q (w 0x1640b483f3187e 0x3ec27884eb0a0e 0x24a440f849300f2 0x4c459884319da) (w 0x1bcc53e82cf1236 0x72c00886ad0eb2 0x6c22080e9006a 0x140078a6d0b4a))) (q (q (w 0x5bc003817101ae 0xa94494400f8006 0xfcc07482310eb2 0xcc536845f08c2) (w 0x29477f80410076 0x1c0b7800f001a 0x36001801b01ae 0x27bc0af84ef1019)) (q (w 0x35c005816f14da 0x1c142801b001a 0x24027400b8006 0x22c40881070ad2) (w 0x57c74684ef059e 0xe3c0b3876101ae 0x6c0ac8035141e 0x159c0048980801f)))) (q (q (q (w 0x3c02f88b3127a 0x1ec09383f3071e 0x5ac14d81771b82 0x11c0b7813b01d6) (w 0x283c0b880d706fa 0x2bfc0e58a7d006a 0x340028159039a 0xc0058007050a)) (q (w 0x24f43a789288013 0x32cc0b5807b001e 0x5bc09d8a6d0536 0x1c142817101ae) (w 0x29f4004891b0016 0x3400281590396 0xa1401e80030036 0x160038005001a))) (q (q (w 0x210440e84ef0d45 0x9a43b08929126e 0x22404a8a6d02ce 0x35c00d80050232) (w 0x10006 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h55 h59 h61 h76 h79 h80 h91 h95 h97 h111 h112 h123 h124 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have good : Claims4 f s2526951 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3913,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1064,Z1872,Z2898⟩,⟨⟨Z306,(R Z4011 u121 121),Z306,Z306⟩,Z1216,Z2056,(R u63 Z3274 63)⟩,⟨⟨(R Z534 u15 15),Z4101,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1411,Z2283,Z3595⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1627 u16 16),(R u98 (R u82 Z2587 82) 98),Z3797⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3932 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1103 82),(R u34 Z1910 34),Z2965⟩,⟨⟨Z342,Z4030,Z342,Z342⟩,Z1242,Z2097,Z3341⟩,⟨⟨Z627,(R Z4119 u107 107),Z627,Z627⟩,(R Z1494 u95 95),Z2329,Z3641⟩,⟨Z917,(R u34 Z1720 34),(R u124 Z2693 124),Z3829⟩⟩,⟨⟨⟨Z146,Z3951,Z146,Z146⟩,(R Z1155 u55 55),Z1958,(R u124 Z3111 124)⟩,⟨⟨(R u80 Z387 80),(R Z4049 u91 91),(R u80 Z387 80),(R u80 Z387 80)⟩,(R u18 Z1299 18),(R u98 Z2151 98),Z3458⟩,⟨⟨(R u79 Z660 79),(R Z4137 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,Z1514,Z2365,Z3716⟩,⟨(R u18 Z972 18),Z1765,Z2755,Z3866⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3993,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1191,Z2011,Z3222⟩,⟨⟨(R u65 Z449 65),(R Z4068 u107 107),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1343,(R Z2193 u59 59),Z3542⟩,⟨⟨(R u80 Z713 80),(R Z4157 u115 115),(R u80 Z713 80),(R u80 Z713 80)⟩,Z1541,(R Z2459 u16 16),Z3758⟩,⟨Z1025,(R u98 Z1826 98),Z2795,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3918 u76 76),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1071,Z1880,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z319,(R Z4017 u91 91),Z319,Z319⟩,Z1223,Z2065,Z3320⟩,⟨⟨Z575,Z4106,Z575,Z575⟩,Z1447,(R Z2299 u61 61),Z3610⟩,⟨(R u18 Z890 18),(R Z1631 u16 16),(R (R Z2616 u55 55) u59 59),Z3803⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3936 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1113 82),(R u34 Z1917 34),(R Z2989 u60 60)⟩,⟨⟨(R u79 Z346 79),(R Z4035 u91 91),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1251,(R (R Z2115 u97 97) u121 121),Z3392⟩,⟨⟨(R Z639 u15 15),(R Z4124 u112 112),(R Z639 u15 15),(R Z639 u15 15)⟩,(R Z1498 u125 125),Z2333,Z3654⟩,⟨Z926,(R u98 Z1736 98),Z2719,Z3833⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z3956,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R Z1176 u95 95),(R Z1979 u55 55),Z3190⟩,⟨⟨Z406,(R Z4054 u107 107),Z406,Z406⟩,(R u18 Z1306 18),(R u98 Z2158 98),Z3493⟩,⟨⟨Z671,(R Z4142 u115 115),Z671,Z671⟩,Z1520,(R Z2381 u112 112),Z3722⟩,⟨(R u18 Z985 18),Z1779,Z2768,Z3875⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3997,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1198,Z2020,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z460,Z4072,Z460,Z460⟩,(R Z1363 u59 59),Z2224,Z3572⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4162 u121 121),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,Z1547,Z2499,Z3762⟩,⟨Z1038,(R u98 Z1836 98),Z2805,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3923 u76 76) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1076,Z1893,Z2920⟩,⟨⟨Z330,Z4022,Z330,Z330⟩,Z1227,Z2074,Z3325⟩,⟨⟨(R Z587 u16 16),Z4110,(R Z587 u16 16),(R Z587 u16 16)⟩,(R Z1469 u61 61),Z2309,Z3617⟩,⟨(R u82 Z903 82),(R u80 Z1646 80),Z2653,Z3809⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3942,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1126,(R u98 Z1932 98),(R u124 Z3007 124)⟩,⟨⟨Z359,(R Z4040 u91 91),Z359,Z359⟩,(R Z1282 u91 91),(R u34 Z2125 34),Z3427⟩,⟨⟨(R u79 Z647 79),Z4128,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1502,Z2343,Z3675⟩,⟨Z937,(R u98 Z1742 98),(R (R Z2726 u55 55) u61 61),Z3840⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3981,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1180 u95 95) u119 119),Z1988,Z3197⟩,⟨⟨(R u1 Z424 1),Z4058,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1322 82),Z2172,Z3500⟩,⟨⟨(R Z693 u16 16),Z4146,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1529,(R u63 Z2394 63),Z3733⟩,⟨(R u82 Z999 82),(R u34 Z1801 34),Z2779,Z3879⟩⟩,⟨⟨⟨Z262,Z4002,Z262,Z262⟩,Z1202,Z2028,(R u63 Z3236 63)⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R Z4076 u121 121),(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,(R Z1367 u59 59),Z2232,Z3578⟩,⟨(R u80 (R u79 Z811 79) 80),(R u63 Z1560 63),Z2541,Z3784⟩,⟨Z1046,Z1850,Z2875,Z3904⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3928 u76 76),Z88,Z88⟩,(R u18 Z1087 18),(R Z1901 u97 97),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u79 Z335 79),Z4026,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1234,Z2083,Z3333⟩,⟨⟨Z618,(R (R Z4115 u107 107) u112 112),Z618,Z618⟩,Z1478,(R (R Z2325 u111 111) u125 125),Z3632⟩,⟨(R u82 Z910 82),(R u34 (R u1 Z1666 1) 34),(R Z2671 u60 60),Z3817⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3946,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1135,(R u98 Z1942 98),(R u124 (R u123 Z3101 123) 124)⟩,⟨⟨(R Z378 u16 16),(R (R Z4044 u91 91) u115 115),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1288,(R u34 Z2132 34),Z3439⟩,⟨⟨(R u79 Z656 79),(R Z4133 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1508,Z2361,Z3684⟩,⟨(R (R Z967 u91 91) u115 115),Z1752,(R Z2749 u119 119),Z3848⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3985,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1185,(R Z2006 u111 111),(R Z3201 u61 61)⟩,⟨⟨(R u65 Z441 65),(R Z4062 u121 121),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1331 82),Z2183,Z3536⟩,⟨⟨(R u80 Z700 80),Z4152,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1535,Z2452,Z3739⟩,⟨(R u82 Z1009 82),(R u34 Z1813 34),Z2787,Z3883⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4007,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1212,Z2043,(R u63 Z3267 63)⟩,⟨⟨Z520,Z4088,Z520,Z520⟩,Z1399,(R Z2249 u60 60),Z3589⟩,⟨(R u18 (R u1 Z836 1) 18),(R u63 Z1571 63),(R u34 (R u18 Z2561 18) 34),Z3791⟩,⟨Z1053,Z1862,(R Z2882 u55 55),(R Z3909 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3914,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1065,Z1874,Z2901⟩,⟨⟨Z307,(R Z4012 u121 121),Z307,Z307⟩,Z1217,(R Z2059 u112 112),Z3317⟩,⟨⟨(R (R (R Z562 u76 76) u91 91) u107 107),(R Z4103 u107 107),(R (R (R Z562 u76 76) u91 91) u107 107),(R (R (R Z562 u76 76) u91 91) u107 107)⟩,(R Z1420 u60 60),Z2285,Z3596⟩,⟨(R u82 (R u65 Z864 65) 82),Z1628,Z2598,Z3799⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3933 u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1107 82),(R u34 Z1911 34),Z2971⟩,⟨⟨(R u79 Z343 79),(R Z4031 u121 121),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1245,(R (R (R Z2111 u97 97) u107 107) u121 121),Z3359⟩,⟨⟨Z628,(R Z4120 u107 107),Z628,Z628⟩,(R (R Z1495 u95 95) u125 125),Z2330,Z3642⟩,⟨Z922,(R u34 Z1724 34),(R Z2696 u115 115),Z3830⟩⟩,⟨⟨⟨Z158,(R Z3952 u112 112),Z158,Z158⟩,Z1156,Z1959,(R u124 Z3112 124)⟩,⟨⟨(R u80 Z388 80),Z4050,(R u80 Z388 80),(R u80 Z388 80)⟩,(R u18 Z1302 18),(R u98 Z2152 98),Z3488⟩,⟨⟨Z663,(R (R Z4138 u112 112) u121 121),Z663,Z663⟩,Z1515,Z2374,Z3718⟩,⟨(R u18 Z974 18),Z1766,Z2757,Z3868⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3994,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1192,Z2013,Z3223⟩,⟨⟨(R u65 Z450 65),Z4069,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1346,(R Z2195 u59 59),Z3543⟩,⟨⟨Z722,Z4158,Z722,Z722⟩,Z1542,(R Z2460 u16 16),Z3759⟩,⟨Z1027,(R u98 Z1827 98),Z2800,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3920 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1072,Z1881,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z321 u15 15),Z4018,(R Z321 u15 15),(R Z321 u15 15)⟩,Z1224,Z2067,Z3321⟩,⟨⟨Z581,Z4107,Z581,Z581⟩,Z1452,(R Z2300 u61 61),Z3613⟩,⟨(R u18 Z894 18),(R Z1632 u16 16),(R (R Z2619 u55 55) u59 59),Z3805⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3937 u76 76) u121 121),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1115 82),(R u34 Z1918 34),(R Z2991 u60 60)⟩,⟨⟨Z349,(R Z4036 u91 91),Z349,Z349⟩,Z1254,(R (R (R Z2116 u97 97) u107 107) u121 121),Z3395⟩,⟨⟨(R Z640 u15 15),Z4125,(R Z640 u15 15),(R Z640 u15 15)⟩,(R (R Z1499 u95 95) u125 125),Z2339,Z3656⟩,⟨Z934,(R u98 Z1737 98),(R (R Z2721 u55 55) u61 61),Z3835⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z3957,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,(R (R Z1177 u95 95) u119 119),(R Z1982 u55 55),Z3194⟩,⟨⟨(R u1 Z417 1),Z4055,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1308 18),(R u98 Z2160 98),Z3495⟩,⟨⟨Z677,Z4143,Z677,Z677⟩,Z1525,(R u63 Z2385 63),Z3724⟩,⟨(R u18 Z986 18),(R (R (R Z1793 u97 97) u107 107) u115 115),Z2773,Z3876⟩⟩,⟨⟨⟨Z244,Z3998,Z244,Z244⟩,Z1199,Z2021,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z471,(R Z4073 u115 115),Z471,Z471⟩,(R Z1364 u59 59),Z2227,Z3574⟩,⟨⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z4164,(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,Z1551,Z2511,Z3763⟩,⟨Z1039,(R u98 Z1837 98),Z2859,(R Z3901 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3924 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1077 18),Z1894,Z2921⟩,⟨⟨(R u79 Z331 79),(R Z4023 u107 107),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1228,Z2076,Z3327⟩,⟨⟨(R Z588 u16 16),(R Z4111 u121 121),(R Z588 u16 16),(R Z588 u16 16)⟩,(R Z1470 u61 61),Z2311,Z3618⟩,⟨(R u82 Z906 82),(R u80 Z1649 80),Z2654,Z3810⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3943,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1129,(R u98 Z1936 98),(R Z3016 u121 121)⟩,⟨⟨Z365,(R (R Z4041 u91 91) u112 112),Z365,Z365⟩,(R (R Z1283 u91 91) u121 121),(R u34 Z2126 34),Z3432⟩,⟨⟨(R u79 Z648 79),Z4129,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1503,Z2344,Z3680⟩,⟨Z938,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2736,Z3841⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3982,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1181 u95 95) u119 119),Z1991,(R Z3198 u61 61)⟩,⟨⟨(R u1 Z426 1),(R Z4059 u115 115),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1323 82),Z2174,Z3517⟩,⟨⟨(R Z694 u16 16),(R Z4147 u121 121),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1530,(R u63 Z2396 63),Z3735⟩,⟨(R u82 Z1000 82),(R u34 Z1802 34),Z2781,Z3880⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4003,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1203,Z2029,(R u63 Z3246 63)⟩,⟨⟨Z512,Z4078,Z512,Z512⟩,Z1394,Z2236,Z3579⟩,⟨(R u80 Z817 80),(R u63 Z1562 63),(R u34 (R u18 Z2551 18) 34),Z3786⟩,⟨Z1048,Z1852,Z2878,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R (R Z3929 u76 76) u107 107),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z1088 18),(R Z1903 u97 97),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z336,Z4027,Z336,Z336⟩,Z1235,Z2086,Z3335⟩,⟨⟨Z624,(R Z4116 u107 107),Z624,Z624⟩,Z1479,(R (R Z2326 u111 111) u125 125),Z3633⟩,⟨(R u82 Z912 82),(R u34 (R u1 Z1668 1) 34),(R Z2673 u60 60),Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3947,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1151 u55 55),(R u98 Z1943 98),(R u124 (R u123 Z3105 123) 124)⟩,⟨⟨(R Z379 u16 16),(R Z4045 u91 91),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u18 Z1290 18),(R u34 Z2134 34),Z3441⟩,⟨⟨(R u79 Z657 79),(R Z4134 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,Z1510,Z2362,Z3686⟩,⟨(R (R Z969 u91 91) u115 115),Z1754,(R (R Z2750 u119 119) u125 125),Z3849⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3986,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1187,(R (R Z2008 u111 111) u119 119),(R Z3202 u61 61)⟩,⟨⟨(R u65 Z443 65),Z4064,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1332 82),Z2185,Z3538⟩,⟨⟨(R u80 Z701 80),(R Z4153 u115 115),(R u80 Z701 80),(R u80 Z701 80)⟩,Z1536,Z2456,Z3741⟩,⟨(R u82 Z1011 82),(R u34 Z1814 34),Z2788,Z3884⟩⟩,⟨⟨⟨Z300,Z4008,Z300,Z300⟩,Z1213,Z2044,(R u63 Z3268 63)⟩,⟨⟨Z522,Z4093,Z522,Z522⟩,Z1400,(R (R (R Z2271 u76 76) u107 107) u112 112),Z3591⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1574 u15 15),(R u98 (R u82 Z2577 82) 98),Z3792⟩,⟨Z1057,Z1866,(R Z2883 u55 55),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3915 u121 121),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1069,Z1875,Z2904⟩,⟨⟨Z310,Z4015,Z310,Z310⟩,Z1218,(R Z2063 u112 112),Z3318⟩,⟨⟨Z567,Z4104,Z567,Z567⟩,(R u124 Z1433 124),Z2294,Z3602⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1629 u16 16),Z2604,Z3800⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3934 u76 76) u115 115),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1108 82),(R u34 Z1912 34),Z2972⟩,⟨⟨(R u79 Z344 79),Z4033,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1247,(R (R Z2112 u97 97) u107 107),Z3384⟩,⟨⟨Z637,(R (R Z4121 u107 107) u121 121),Z637,Z637⟩,(R (R Z1496 u95 95) u125 125),Z2331,Z3644⟩,⟨Z924,(R u34 (R Z1729 u2 2) 34),Z2700,Z3831⟩⟩,⟨⟨⟨Z159,Z3953,Z159,Z159⟩,Z1158,Z1962,(R (R u124 Z3123 124) u128 128)⟩,⟨⟨(R u80 Z399 80),Z4051,(R u80 Z399 80),(R u80 Z399 80)⟩,(R u18 Z1303 18),(R u98 Z2154 98),Z3489⟩,⟨⟨Z664,(R Z4140 u112 112),Z664,Z664⟩,Z1516,Z2375,Z3719⟩,⟨(R u18 Z981 18),Z1768,Z2762,Z3873⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3995 u107 107),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1196,Z2016,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z452 65),(R Z4070 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1352,(R Z2196 u59 59),Z3546⟩,⟨⟨(R u80 (R u79 Z751 79) 80),(R Z4159 u121 121),(R u80 (R u79 Z751 79) 80),(R u80 (R u79 Z751 79) 80)⟩,Z1545,(R Z2461 u16 16),Z3760⟩,⟨Z1032,(R u98 Z1828 98),Z2802,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3921 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1074,Z1886,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R Z322 u15 15),Z4019,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1225,Z2070,Z3323⟩,⟨⟨Z585,(R Z4108 u115 115),Z585,Z585⟩,Z1455,(R Z2302 u61 61),Z3614⟩,⟨(R u18 (R Z900 u2 2) 18),Z1643,(R (R Z2620 u55 55) u59 59),Z3806⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3939 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1120 82),(R u34 Z1922 34),(R u124 Z3003 124)⟩,⟨⟨Z353,(R Z4038 u91 91),Z353,Z353⟩,Z1260,Z2117,Z3397⟩,⟨⟨(R u79 Z645 79),Z4126,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1500,Z2341,Z3661⟩,⟨Z935,(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),Z3837⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R Z3958 u121 121),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R Z1178 u119 119),(R Z1983 u55 55),Z3195⟩,⟨⟨(R u1 Z420 1),(R Z4056 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1316 82),(R u98 Z2161 98),Z3496⟩,⟨⟨Z681,Z4144,Z681,Z681⟩,Z1527,(R u63 Z2388 63),Z3725⟩,⟨(R u82 Z997 82),(R (R (R Z1796 u97 97) u107 107) u115 115),Z2776,Z3877⟩⟩,⟨⟨⟨Z249,(R Z3999 u112 112),Z249,Z249⟩,Z1200,Z2025,(R Z3229 u128 128)⟩,⟨⟨Z472,Z4074,Z472,Z472⟩,(R Z1365 u59 59),Z2228,Z3575⟩,⟨⟨(R u80 (R u79 Z805 79) 80),(R Z4166 u121 121),(R u80 (R u79 Z805 79) 80),(R u80 (R u79 Z805 79) 80)⟩,Z1552,(R (R Z2537 u97 97) u115 115),Z3764⟩,⟨Z1043,(R u98 Z1839 98),Z2871,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3925 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1081 18),Z1898,Z2922⟩,⟨⟨Z333,Z4024,Z333,Z333⟩,Z1229,Z2077,Z3328⟩,⟨⟨(R Z590 u16 16),Z4113,(R Z590 u16 16),(R Z590 u16 16)⟩,(R Z1471 u61 61),Z2320,Z3619⟩,⟨(R u82 Z907 82),(R (R Z1654 u95 95) u128 128),Z2657,Z3813⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3944 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1130,(R u98 Z1937 98),(R u124 (R u123 Z3099 123) 124)⟩,⟨⟨(R Z375 u16 16),(R Z4042 u91 91),(R Z375 u16 16),(R Z375 u16 16)⟩,(R (R Z1285 u91 91) u121 121),(R u34 Z2128 34),Z3436⟩,⟨⟨Z653,(R Z4130 u121 121),Z653,Z653⟩,Z1504,Z2345,Z3682⟩,⟨Z940,Z1746,(R (R Z2747 u119 119) u125 125),Z3842⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3983 u91 91),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1182,Z1997,(R Z3199 u61 61)⟩,⟨⟨(R u65 Z434 65),Z4060,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1325 82),Z2179,Z3521⟩,⟨⟨(R Z695 u16 16),(R Z4148 u121 121),(R Z695 u16 16),(R Z695 u16 16)⟩,Z1532,(R u63 Z2399 63),Z3737⟩,⟨(R u82 Z1007 82),(R u34 Z1810 34),Z2782,Z3881⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4005 u115 115),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1205,Z2031,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z515,(R Z4081 u107 107),Z515,Z515⟩,Z1395,Z2241,Z3582⟩,⟨(R (R u80 (R Z829 u76 76) 80) u112 112),(R u63 Z1566 63),(R u34 (R u18 Z2557 18) 34),Z3787⟩,⟨Z1051,Z1854,(R Z2880 u55 55),(R Z3907 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z3930 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1089 18),Z1905,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u79 Z340 79),(R Z4028 u115 115),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1236,Z2088,Z3337⟩,⟨⟨Z625,(R Z4117 u107 107),Z625,Z625⟩,Z1481,(R Z2327 u125 125),Z3635⟩,⟨(R u82 Z914 82),(R u34 (R u1 Z1669 1) 34),(R u124 Z2690 124),Z3826⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3949,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1153 u55 55),(R u98 Z1948 98),(R u124 (R u123 Z3106 123) 124)⟩,⟨⟨(R u80 Z381 80),(R Z4046 u91 91),(R u80 Z381 80),(R u80 Z381 80)⟩,(R u18 Z1293 18),(R u98 Z2145 98),Z3445⟩,⟨⟨(R u79 Z658 79),(R (R Z4135 u112 112) u115 115),(R u79 Z658 79),(R u79 Z658 79)⟩,Z1512,Z2363,Z3697⟩,⟨Z970,Z1763,(R (R Z2752 u119 119) u125 125),Z3854⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3987,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1188,(R (R Z2009 u111 111) u119 119),Z3220⟩,⟨⟨(R u65 Z446 65),Z4065,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1337,Z2188,Z3539⟩,⟨⟨(R u80 Z709 80),(R Z4154 u115 115),(R u80 Z709 80),(R u80 Z709 80)⟩,Z1538,(R Z2457 u16 16),Z3745⟩,⟨Z1021,(R u34 Z1815 34),Z2793,Z3885⟩⟩,⟨⟨⟨Z303,Z4009,Z303,Z303⟩,Z1214,Z2047,(R u63 Z3272 63)⟩,⟨⟨Z528,Z4095,Z528,Z528⟩,Z1402,Z2276,Z3593⟩,⟨(R u18 (R u1 Z840 1) 18),Z1606,(R u98 (R u82 Z2583 82) 98),Z3793⟩,⟨Z1058,Z1867,(R Z2884 u55 55),Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3917,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1070,Z1877,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z316,Z4016,Z316,Z316⟩,Z1222,Z2064,Z3319⟩,⟨⟨Z574,(R Z4105 u112 112),Z574,Z574⟩,(R u124 Z1438 124),(R Z2297 u61 61),Z3606⟩,⟨(R u18 Z885 18),(R Z1630 u16 16),(R (R Z2615 u55 55) u59 59),Z3801⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3935 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1109 82),(R u34 Z1916 34),Z2984⟩,⟨⟨Z345,(R Z4034 u91 91),Z345,Z345⟩,Z1248,(R (R (R Z2114 u97 97) u107 107) u121 121),Z3385⟩,⟨⟨Z638,(R Z4123 u107 107),Z638,Z638⟩,(R (R Z1497 u95 95) u125 125),Z2332,Z3647⟩,⟨Z925,(R u98 Z1735 98),Z2710,Z3832⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3955 u115 115),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1167,Z1971,Z3177⟩,⟨⟨Z402,Z4053,Z402,Z402⟩,(R u18 Z1305 18),(R u98 Z2157 98),Z3491⟩,⟨⟨Z669,(R Z4141 u115 115),Z669,Z669⟩,Z1519,(R Z2377 u112 112),Z3721⟩,⟨(R u18 Z983 18),Z1770,Z2767,Z3874⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3996 u107 107),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1197,Z2019,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z455,Z4071,Z455,Z455⟩,Z1355,Z2223,Z3559⟩,⟨⟨(R u80 (R u79 Z752 79) 80),Z4161,(R u80 (R u79 Z752 79) 80),(R u80 (R u79 Z752 79) 80)⟩,Z1546,Z2488,Z3761⟩,⟨Z1037,(R u98 Z1829 98),Z2804,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3922 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1075,Z1892,(R Z2911 u128 128)⟩,⟨⟨(R u79 Z328 79),Z4020,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1226,Z2071,Z3324⟩,⟨⟨(R Z586 u16 16),Z4109,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1464,Z2307,Z3615⟩,⟨(R u82 Z901 82),(R u80 Z1644 80),Z2647,Z3808⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3941,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1121 82),Z1929,(R u124 Z3004 124)⟩,⟨⟨Z354,(R (R Z4039 u91 91) u107 107),Z354,Z354⟩,Z1267,(R u34 Z2119 34),Z3399⟩,⟨⟨(R u79 Z646 79),(R Z4127 u115 115),(R u79 Z646 79),(R u79 Z646 79)⟩,Z1501,Z2342,Z3670⟩,⟨Z936,(R u98 Z1740 98),(R (R Z2724 u55 55) u61 61),Z3839⟩⟩,⟨⟨⟨Z194,Z3960,Z194,Z194⟩,(R (R Z1179 u95 95) u119 119),(R Z1984 u55 55),Z3196⟩,⟨⟨(R u1 Z421 1),Z4057,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1319 82),Z2166,Z3498⟩,⟨⟨Z691,Z4145,Z691,Z691⟩,Z1528,(R u63 Z2390 63),Z3726⟩,⟨(R u82 Z998 82),Z1799,Z2778,Z3878⟩⟩,⟨⟨⟨Z261,(R Z4000 u112 112),Z261,Z261⟩,Z1201,Z2026,(R u63 Z3235 63)⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z4075,(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,(R Z1366 u59 59),Z2230,Z3577⟩,⟨(R u80 (R u79 Z806 79) 80),(R u63 Z1557 63),(R (R (R Z2538 u97 97) u115 115) u121 121),Z3765⟩,⟨Z1044,(R u98 Z1840 98),Z2872,Z3903⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3926 u76 76),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1083 18),(R Z1900 u97 97),Z2932⟩,⟨⟨(R u79 Z334 79),(R Z4025 u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1231,Z2080,Z3331⟩,⟨⟨(R Z591 u16 16),(R Z4114 u107 107),(R Z591 u16 16),(R Z591 u16 16)⟩,(R Z1473 u61 61),(R (R Z2323 u111 111) u125 125),Z3620⟩,⟨(R u82 Z909 82),(R u34 (R u1 Z1663 1) 34),Z2666,Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3945,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1132,(R u98 Z1938 98),(R u124 (R u123 Z3100 123) 124)⟩,⟨⟨(R Z377 u16 16),(R Z4043 u91 91),(R Z377 u16 16),(R Z377 u16 16)⟩,(R (R Z1287 u91 91) u121 121),(R u34 Z2131 34),Z3437⟩,⟨⟨Z654,Z4132,Z654,Z654⟩,Z1506,Z2354,Z3683⟩,⟨Z949,Z1751,(R (R Z2748 u119 119) u125 125),Z3847⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3984 u91 91),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1184,(R (R Z2005 u111 111) u119 119),(R Z3200 u61 61)⟩,⟨⟨(R u65 Z437 65),Z4061,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1329 82),Z2181,Z3524⟩,⟨⟨(R Z697 u16 16),Z4151,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1533,Z2446,Z3738⟩,⟨(R u82 Z1008 82),(R u34 Z1811 34),Z2783,Z3882⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4006 u115 115),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1210,Z2040,(R u63 Z3266 63)⟩,⟨⟨Z516,(R Z4085 u112 112),Z516,Z516⟩,Z1397,(R Z2247 u60 60),Z3585⟩,⟨(R u18 (R u1 Z833 1) 18),(R u63 Z1568 63),(R u34 (R u18 Z2560 18) 34),Z3789⟩,⟨Z1052,Z1855,(R Z2881 u55 55),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z3931 u76 76) u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1095 18),(R u34 Z1906 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u79 Z341 79),Z4029,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1239,Z2089,Z3339⟩,⟨⟨Z626,(R (R Z4118 u107 107) u115 115),Z626,Z626⟩,Z1490,(R (R Z2328 u111 111) u125 125),Z3639⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1719 34),(R u124 Z2691 124),Z3827⟩⟩,⟨⟨⟨Z139,(R Z3950 u107 107),Z139,Z139⟩,(R Z1154 u55 55),(R u98 Z1950 98),(R u124 (R u123 Z3107 123) 124)⟩,⟨⟨(R u80 Z384 80),(R (R Z4047 u91 91) u121 121),(R u80 Z384 80),(R u80 Z384 80)⟩,(R u18 Z1297 18),(R u98 Z2148 98),Z3456⟩,⟨⟨(R u79 Z659 79),(R Z4136 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,Z1513,Z2364,Z3706⟩,⟨(R u18 Z971 18),Z1764,Z2753,Z3861⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3988,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1190,(R (R Z2010 u111 111) u119 119),Z3221⟩,⟨⟨(R u65 Z447 65),Z4067,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1342,(R Z2191 u59 59),Z3540⟩,⟨⟨(R u80 Z712 80),(R (R Z4155 u115 115) u121 121),(R u80 Z712 80),(R u80 Z712 80)⟩,Z1539,(R Z2458 u16 16),Z3756⟩,⟨Z1023,Z1824,Z2794,Z3886⟩⟩,⟨⟨⟨Z304,Z4010,Z304,Z304⟩,Z1215,Z2053,(R u63 Z3273 63)⟩,⟨⟨Z532,(R Z4097 u121 121),Z532,Z532⟩,Z1406,Z2281,Z3594⟩,⟨(R u82 (R u65 Z859 65) 82),Z1617,(R u98 (R u82 Z2586 82) 98),Z3794⟩,⟨Z1063,Z1868,Z2897,(R Z3912 u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
