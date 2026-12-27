import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2576199 : Store4 := (node (node (node (node (node (lf 548871) (lf 132504104607889) (lf 1810593) (lf 3441021)) (node (lf 12013756563) (lf 66524816023607) (lf 139104396091565) (lf 131951865233436)) (node (lf 105563922071696) (lf 9298010295745849426076) (lf 139104597409980) (lf 102266795671606)) (node (lf 90068884478223274941366282) (lf 14832738445) (lf 3506491) (lf 983118))) (node (node (lf 319495) (lf 100617462112403) (lf 1892455) (lf 102264245534736)) (node (lf 10330428900450345598984) (lf 1531963) (lf 13577380161132188991568) (lf 15435874334)) (node (lf 1482925) (lf 106115489988768) (lf 3293443) (lf 13087752250)) (node (lf 4094042157) (lf 16174948497) (lf 3342663) (lf 16241279077))) (node (node (lf 11476885643) (lf 4094107701) (lf 66528037642281) (lf 1335320)) (node (lf 120409073868947) (lf 103366643761306) (lf 134156727894194) (lf 639011)) (node (lf 127004935774343) (lf 56630151028807) (lf 3490079) (lf 15369502784)) (node (lf 1360113478899417126) (lf 1630359) (lf 3309929) (lf 16107110512))) (node (node (lf 792721505079361672) (lf 1396146674501828630) (lf 1941613) (lf 16912449560)) (node (lf 10551960966121102983190) (lf 106115557187765) (lf 66528306077753) (lf 16912769148)) (node (lf 11342766217) (lf 1679437) (lf 3457327) (lf 15705071722)) (node (lf 62126769446953) (lf 68725718605853) (lf 3359091) (lf 62126769446953)))) (node (node (node (lf 1204359) (lf 32439284441139) (lf 106994141352965631956762658) (lf 3408255)) (node (lf 12080816274) (lf 66524279119897) (lf 8855504637150434525356) (lf 286750)) (node (lf 811043) (lf 35737953509409) (lf 1056863) (lf 12214452278)) (node (lf 102815948431499) (lf 52232104534087) (lf 3408193) (lf 126458467762266))) (node (node (lf 10134560903) (lf 102816619585683) (lf 1612345848116068390) (lf 119856431841296)) (node (lf 50029859676187) (lf 32439015923739) (lf 132507057660081) (lf 983070)) (node (lf 1368103) (lf 614467) (lf 3482023) (lf 15369453626)) (node (lf 11879686315) (lf 12470512450370236071954) (lf 3342675) (lf 16912449637))) (node (node (lf 918828891648401546) (lf 12416622771) (lf 128108541542568) (lf 12885426200)) (node (lf 51131384569883) (lf 35738222026805) (lf 2007157) (lf 1876131)) (node (lf 8486285992611741450374) (lf 126457193447558) (lf 3227941) (lf 133053792796736)) (node (lf 11745452199) (lf 12765570287955625000986) (lf 3441003) (lf 16912449656))) (node (node (lf 1204243) (lf 101717107957911) (lf 68726792478797) (lf 95667980976156)) (node (lf 35736342749213) (lf 103916399665309) (lf 1693423836756508728) (lf 11677491246)) (node (lf 12416524425) (lf 5167996941) (lf 3309873) (lf 16241942642)) (node (lf 106114751783085) (lf 16980353243) (lf 3342709) (lf 106114751783085)))) (node (node (node (lf 1335435) (lf 32439284424723) (lf 827491) (lf 3539327)) (node (lf 17044108140551) (lf 66524279021593) (lf 1974447) (lf 12482723870)) (node (lf 1859747) (lf 11806492703664302850080) (lf 8658067521) (lf 126456051843126)) (node (lf 129205167022219) (lf 62127843434573) (lf 3522881) (lf 14630715482))) (node (node (lf 92918464454791) (lf 6863008549520194945170) (lf 1044962122311188646) (lf 128652524994576)) (node (lf 32437673615371) (lf 1414162721943142426) (lf 1666395641519816786) (lf 12214255651)) (node (lf 56628003266567) (lf 1663171) (lf 3178773) (lf 133053390143546)) (node (lf 11879686285) (lf 133605361344659) (lf 3490139) (lf 133056342933606))) (node (node (lf 3154370577) (lf 12685090997) (lf 1630362445917470794) (lf 14630469656)) (node (lf 103914654638235) (lf 68723570860085) (lf 68727329415253) (lf 15704809578)) (node (lf 3825541159) (lf 1663051) (lf 3162407) (lf 1597518)) (node (lf 62125695688749) (lf 121510733373595) (lf 3244397) (lf 62125695688749))) (node (node (lf 5570224147) (lf 101167352135830) (lf 110016382146554406048989228) (lf 10469531676)) (node (lf 18143888220177) (lf 139100906021021) (lf 68727329366077) (lf 11677769774)) (node (lf 32438747504683) (lf 7315496973) (lf 3309875) (lf 16913031292)) (node (lf 106114751783057) (lf 16980353229) (lf 3449251) (lf 106114751783057)))) (node (node (node (lf 873787397950750854) (lf 92484965266054652776169490) (lf 1876195) (lf 9663963152)) (node (lf 12282159251) (lf 105565532897460) (lf 131957100691630) (lf 639006)) (node (lf 1417379) (lf 106115288670369) (lf 3162371) (lf 12214796342)) (node (lf 3288703019) (lf 12396576851988690042896) (lf 3227973) (lf 15704342629))) (node (node (lf 352267) (lf 1482805) (lf 62129454243881) (lf 138548129792016)) (node (lf 120407060603027) (lf 102816351084699) (lf 134706483716307) (lf 12885426211)) (node (lf 100617059377319) (lf 1679555) (lf 3522845) (lf 13087801408)) (node (lf 1433647) (lf 7852499029) (lf 3342691) (lf 133056611369066))) (node (node (lf 5301854219) (lf 1499191) (lf 15906726115) (lf 15704342552)) (node (lf 8117414157133615939732) (lf 68723839311925) (lf 112434676557187076642734132) (lf 16241680498)) (node (lf 7046832169) (lf 120410282221707) (lf 3162411) (lf 1876163)) (node (lf 62126769446959) (lf 990912328639266970) (lf 3375473) (lf 62126769446959))) (node (node (lf 12013707411) (lf 35737953558581) (lf 139104127639757) (lf 10469810204)) (node (lf 106113677893777) (lf 139101174472877) (lf 14020102025498287898684) (lf 131953073193006)) (node (lf 58827831894059) (lf 14832771277) (lf 3522871) (lf 15435874382)) (node (lf 132504104607917) (lf 6376087631) (lf 3219847) (lf 132504104607917))))) (node (node (node (node (lf 548883) (lf 8855301943827497320616) (lf 14765654176) (lf 3539325)) (node (lf 14161240211) (lf 66524279136281) (lf 132507057627309) (lf 133051376877596)) (node (lf 319523) (lf 9298023808193998979228) (lf 139104597278908) (lf 105565330604086)) (node (lf 90068884532266470469812234) (lf 15906480269) (lf 3522875) (lf 16912449614))) (node (node (lf 581639) (lf 133602945179827) (lf 57731273482279) (lf 105562780467216)) (node (lf 1269787) (lf 33539064487979) (lf 13577380161132188991536) (lf 15704342558)) (node (lf 1876141) (lf 106115221553312) (lf 3326211) (lf 12482887738)) (node (lf 7315267629) (lf 1728595) (lf 3342667) (lf 16242221170))) (node (node (lf 13624369291) (lf 7852204085) (lf 108807751456828358694338600) (lf 11677319192)) (node (lf 120409073868939) (lf 846779546229620890) (lf 134156727763122) (lf 1335374)) (node (lf 100617059360903) (lf 56630151012359) (lf 3522847) (lf 126456722931776)) (node (lf 97318524510375) (lf 14094483606) (lf 3342697) (lf 138554572243056))) (node (node (lf 936845489248239752) (lf 1396146674501730326) (lf 68727060930667) (lf 10469228572)) (node (lf 1318945) (lf 106115557187757) (lf 1693423836756607080) (lf 100067235512366)) (node (lf 15637749927) (lf 5436448843) (lf 3522863) (lf 16107044931)) (node (lf 62126769446929) (lf 68725718556701) (lf 3391859) (lf 62126769446929)))) (node (node (node (lf 1335431) (lf 63225610018867) (lf 8634112179769926238370) (lf 3441023)) (node (lf 1237015) (lf 35737953443865) (lf 9298226494919463764140) (lf 1335326)) (node (lf 1368227) (lf 11806492703664571351088) (lf 25636634718) (lf 119858981978166)) (node (lf 129205167038635) (lf 5302214727) (lf 3440961) (lf 128657491050586))) (node (node (lf 11208302727) (lf 133603213631667) (lf 1612345298024710182) (lf 9664503824)) (node (lf 50031738724379) (lf 1414163272303001642) (lf 1085497268139327664) (lf 16912449566)) (node (lf 56628003282983) (lf 680003) (lf 3514795) (lf 126456320278586)) (node (lf 12684992683) (lf 16309248211) (lf 3359067) (lf 16913309820))) (node (node (lf 918828892453707914) (lf 12685058227) (lf 131957033566376) (lf 548888)) (node (lf 85835946946058649289785356) (lf 35738222026797) (lf 68727597867123) (lf 15435874339)) (node (lf 8486322021408760414342) (lf 5436416071) (lf 3260709) (lf 12885884992)) (node (lf 96768768688294) (lf 12765570287955624935450) (lf 3457387) (lf 96768768688294))) (node (node (lf 1543675923) (lf 101717107859607) (lf 68726792478765) (lf 100066027552796)) (node (lf 18144022437905) (lf 139100906021045) (lf 13872528070710125199416) (lf 13087653934)) (node (lf 15637881001) (lf 6241787981) (lf 3162419) (lf 983107)) (node (lf 97318524526737) (lf 14832853149) (lf 3252619) (lf 97318524526737)))) (node (node (node (lf 1597579) (lf 63225878470707) (lf 860261) (lf 9663873040)) (node (lf 30238650343447) (lf 94298575369917379513745432) (lf 1925351) (lf 12885426206)) (node (lf 368681) (lf 106115557171377) (lf 8658034801) (lf 128655075131446)) (node (lf 8633859947400709554314) (lf 62127843434569) (lf 3547567) (lf 138553095848026))) (node (node (lf 11275411590) (lf 8929061901273753084066) (lf 1908841) (lf 131951059927056)) (node (lf 50029859659787) (lf 103916399648939) (lf 1666395641519816754) (lf 12215148598)) (node (lf 56628540137479) (lf 1728707) (lf 3375385) (lf 12483231802)) (node (lf 15906250925) (lf 1089990970752647314) (lf 3539291) (lf 15436021862))) (node (node (lf 5301854225) (lf 12416622741) (lf 1630362445917470762) (lf 827416)) (node (lf 121506840682651) (lf 68723570860077) (lf 68727329415221) (lf 16107044899)) (node (lf 7046766631) (lf 58829979639883) (lf 3211559) (lf 14630469699)) (node (lf 35737416622121) (lf 120960977617098) (lf 3309933) (lf 35737416622121))) (node (node (lf 3422773267) (lf 101167352037526) (lf 110016824868412175078228012) (lf 13087506460)) (node (lf 35736342732825) (lf 106115557138589) (lf 14020102025498824900700) (lf 15369355310)) (node (lf 58827026571307) (lf 14027432139) (lf 3408183) (lf 14630469710)) (node (lf 132504104607919) (lf 14832738461) (lf 3473785) (lf 132504104607919)))) (node (node (node (lf 1105927) (lf 92487031301390908245950482) (lf 1908965) (lf 10939924496)) (node (lf 12282159239) (lf 101717040857256) (lf 1974385) (lf 14630469662)) (node (lf 1417385) (lf 869298094524989600) (lf 3187075) (lf 138550679928886)) (node (lf 4094009387) (lf 16174948557) (lf 3293509) (lf 15705350250))) (node (node (lf 614411) (lf 3825639475) (lf 66527500755017) (lf 10469212184)) (node (lf 102814874558603) (lf 846779546229620890) (lf 134706483585203) (lf 12886237248)) (node (lf 96218610196615) (lf 1876173) (lf 3359007) (lf 12885540928)) (node (lf 3288719403) (lf 6241820693) (lf 3359079) (lf 15704457322))) (node (node (lf 3154370567) (lf 31339772796967) (lf 130307900137643) (lf 16107044888)) (node (lf 8117414155484147122316) (lf 68723839311917) (lf 139104664576181) (lf 983075)) (node (lf 7046897705) (lf 129207314768011) (lf 3244331) (lf 15435874371)) (node (lf 62125695688721) (lf 120410617757850) (lf 3441009) (lf 62125695688721))) (node (node (lf 10403111059) (lf 66524279136309) (lf 139104127639725) (lf 15369207836)) (node (lf 10805813393) (lf 139101174472861) (lf 139104664527037) (lf 133052584837166)) (node (lf 58827026554891) (lf 15906513101) (lf 3211577) (lf 15704342606)) (node (lf 132503030833297) (lf 6376087583) (lf 3375485) (lf 132503030833297))))) (node (node (node (node (lf 9518817198302440800262) (lf 8855234388183685070992) (lf 1859683) (lf 3359103)) (node (lf 14161436819) (lf 35737953542169) (lf 139104127393965) (lf 10469965852)) (node (lf 352291) (lf 1581121) (lf 139104060407996) (lf 12214362166)) (node (lf 102816082665643) (lf 44535523139655) (lf 3350935) (lf 14630559834))) (node (node (lf 4764917767) (lf 102816485367955) (lf 1612345848116297798) (lf 13087408144)) (node (lf 17044376608787) (lf 33539064487963) (lf 13577380161132188794928) (lf 16107044894)) (node (lf 1876149) (lf 1597507) (lf 3350935) (lf 119859250413626)) (node (lf 7315365933) (lf 63227623530515) (lf 3457359) (lf 983141))) (node (node (lf 13624500363) (lf 4094074901) (lf 108807751488355205353373736) (lf 12214255640)) (node (lf 837755303000948874) (lf 102816283967642) (lf 1099011914909499570) (lf 14630469667)) (node (lf 127005875364007) (lf 12027628456416746422278) (lf 3178789) (lf 128655746220096)) (node (lf 11879702699) (lf 1794139) (lf 3359083) (lf 16241328242))) (node (node (lf 936845490254913676) (lf 1396146124410372118) (lf 62129722712141) (lf 10469269532)) (node (lf 18144022470681) (lf 106115557187741) (lf 13872528070710125199416) (lf 102266258800686)) (node (lf 12416589993) (lf 6241755211) (lf 3211569) (lf 16107724912)) (node (lf 91880723694654925561987088) (lf 68725718491165) (lf 3424627) (lf 91880723694654925561987088)))) (node (node (node (lf 1597575) (lf 63225878454323) (lf 8929260084949279064226) (lf 3473791)) (node (lf 17044108140563) (lf 66524816023593) (lf 1974507) (lf 11677319198)) (node (lf 1400995) (lf 11806492703664571351072) (lf 8658067577) (lf 12214640694)) (node (lf 102816082649227) (lf 12322848423588720623686) (lf 3473729) (lf 131956025983066))) (node (node (lf 11208417415) (lf 133602945163411) (lf 15504007367) (lf 15369109520)) (node (lf 32437673615379) (lf 1414163272303001626) (lf 1990771) (lf 11677319203)) (node (lf 56628540153895) (lf 811075) (lf 3547567) (lf 128655343566906)) (node (lf 15906218155) (lf 14698569875) (lf 3391835) (lf 128658296356966))) (node (node (lf 2080514059) (lf 12148170901) (lf 1925227) (lf 1597464)) (node (lf 85837127663781805736280084) (lf 35738222026781) (lf 66528306159701) (lf 15436374118)) (node (lf 1384489) (lf 7047028807) (lf 3309861) (lf 138551351017536)) (node (lf 1450033) (lf 12765570287405265141786) (lf 3539307) (lf 1450033))) (node (node (lf 1812111379) (lf 100617327796375) (lf 68727060930637) (lf 102265050841116)) (node (lf 35736342749209) (lf 103916399599773) (lf 2072701) (lf 11677581358)) (node (lf 8560118009301034123400) (lf 7315529805) (lf 3195187) (lf 1597560)) (node (lf 106114751783081) (lf 139103053766861) (lf 3375481) (lf 106114751783081)))) (node (node (node (lf 1335443) (lf 63225610002451) (lf 893029) (lf 85771570872336)) (node (lf 30238650327059) (lf 106115288719541) (lf 1925295) (lf 548894)) (node (lf 10773348927599370633250) (lf 106115557171361) (lf 8658034753) (lf 131953610063926)) (node (lf 8633913990596238000266) (lf 62127843434513) (lf 3178821) (lf 15435874405))) (node (node (lf 1138699) (lf 8929043885775664726162) (lf 66528037642343) (lf 133050571571216)) (node (lf 50031738740763) (lf 103916399648923) (lf 1666395641519685682) (lf 12482723875)) (node (lf 88858040197222780681601030) (lf 1859779) (lf 3375389) (lf 138550948364346)) (node (lf 12684992653) (lf 6241820755) (lf 3318163) (lf 138553901154406))) (node (node (lf 5301985297) (lf 16443187381) (lf 1630362445917274154) (lf 1875992)) (node (lf 103914386186381) (lf 68723570860061) (lf 68727597867093) (lf 16107462768)) (node (lf 3825606697) (lf 99740291179273090748661770) (lf 3309863) (lf 14631329882)) (node (lf 62125695688745) (lf 120960977617050) (lf 3342701) (lf 62125695688745))) (node (node (lf 5570256915) (lf 100617260679318) (lf 110016824881924623227781164) (lf 10469621788)) (node (lf 35736342732817) (lf 139101174472885) (lf 14020102025498824900668) (lf 126455514972206)) (node (lf 58827831877675) (lf 14832738507) (lf 3424567) (lf 827470)) (node (lf 132503030849681) (lf 16980353181) (lf 3539321) (lf 132503030849681)))) (node (node (node (lf 73735) (lf 92487031319405306755432466) (lf 1941733) (lf 95667175669776)) (node (lf 100065692762246) (lf 105565532897448) (lf 62129722695761) (lf 827422)) (node (lf 1482921) (lf 106115490054320) (lf 3227907) (lf 105565599039546)) (node (lf 3020251149) (lf 14027432081) (lf 3342661) (lf 16107044965))) (node (node (lf 5033517067) (lf 4094074931) (lf 66527500754985) (lf 245784)) (node (lf 120407060603019) (lf 103366643826858) (lf 133605898215603) (lf 548899)) (node (lf 100616656707719) (lf 15302492354) (lf 3408159) (lf 119859653066816)) (node (lf 3288719399) (lf 1728711) (lf 3424615) (lf 138554169589866))) (node (node (lf 5301854215) (lf 31339772698647) (lf 15772442795) (lf 16241279000)) (node (lf 8117414157133615890572) (lf 68723839311901) (lf 134706416615604) (lf 1335416)) (node (lf 11879653543) (lf 981896882577490058) (lf 3309867) (lf 15436636262)) (node (lf 62126769446957) (lf 1810525) (lf 3457393) (lf 62126769446957))) (node (node (lf 12013723795) (lf 35737953558569) (lf 130307900154029) (lf 126454307012636)) (node (lf 12953329821) (lf 139100905906333) (lf 139104664395965) (lf 11677925422)) (node (lf 58827831861259) (lf 14027432077) (lf 3359035) (lf 16107044942)) (node (lf 106114751733905) (lf 6375989279) (lf 3391869) (lf 106114751733905))))) (node (node (node (node (lf 1138823) (lf 1466419) (lf 63229100089443) (lf 3383707)) (node (lf 10182981059645284720658) (lf 66524816023605) (lf 9298240007368016167116) (lf 138548935098396)) (node (lf 417827) (lf 35738222010417) (lf 1139544861982818492) (lf 13087719478)) (node (lf 96218878664843) (lf 5436465223) (lf 3375425) (lf 15369715802))) (node (node (lf 4765048839) (lf 133603213615283) (lf 1612345848116297766) (lf 9664315408)) (node (lf 32437673631771) (lf 33539064422427) (lf 13577380161131920359472) (lf 16241279006)) (node (lf 1026919682631073954) (lf 581699) (lf 3449251) (lf 12483076154)) (node (lf 7315234829) (lf 63228026183699) (lf 3342673) (lf 1876088))) (node (node (lf 112710479126669) (lf 7852236853) (lf 131957033582820) (lf 12482723864)) (node (lf 981870491076804746) (lf 1548349) (lf 133605831098546) (lf 14631067738)) (node (lf 127005875298439) (lf 15503777927) (lf 3195173) (lf 131954281152576)) (node (lf 11879702695) (lf 12765570287955625001034) (lf 3391851) (lf 138554706460786))) (node (node (lf 936845490254913672) (lf 101717107957927) (lf 62129722712109) (lf 10940022812)) (node (lf 18144022470673) (lf 139101174472891) (lf 1693423836756607032) (lf 105564793733166)) (node (lf 15637815465) (lf 7315497035) (lf 3244337) (lf 16241279043)) (node (lf 91882494582086001678942224) (lf 14832853197) (lf 3277173) (lf 91882494582086001678942224)))) (node (node (node (lf 1204363) (lf 63225475784723) (lf 8929278099347788546210) (lf 3506559)) (node (lf 30238247673875) (lf 66524816023577) (lf 1974503) (lf 12214255646)) (node (lf 1466531) (lf 11806492703664571285536) (lf 8658067569) (lf 15369420854)) (node (lf 129205167055019) (lf 1712209) (lf 3506497) (lf 133055537627226))) (node (node (lf 13356032135) (lf 133603213598867) (lf 15504007335) (lf 126453501706256)) (node (lf 50029859659795) (lf 1414163272302936090) (lf 64329148424243) (lf 11678277678)) (node (lf 56628540203047) (lf 1630403) (lf 3383707) (lf 131953878499386)) (node (lf 12685025453) (lf 16309182611) (lf 3473755) (lf 131956831289446))) (node (node (lf 2080514055) (lf 16443154611) (lf 59930564976683) (lf 639000)) (node (lf 85837127663781805736280076) (lf 68723839311931) (lf 66528306159669) (lf 15704342563)) (node (lf 3288670247) (lf 7047094345) (lf 3326245) (lf 639043)) (node (lf 35737416622125) (lf 121510733439131) (lf 3178861) (lf 35737416622125))) (node (node (lf 3422740499) (lf 101167352135846) (lf 68727060930605) (lf 105563585773596)) (node (lf 35736342749201) (lf 139100906021037) (lf 68727329366109) (lf 119858445107246)) (node (lf 1400875) (lf 7315628109) (lf 3277107) (lf 16912449603)) (node (lf 97318524493969) (lf 139103053766813) (lf 3424633) (lf 97318524493969)))) (node (node (node (lf 1597587) (lf 63225878437907) (lf 958565) (lf 9663922192)) (node (lf 30238650327047) (lf 106115288719529) (lf 1892527) (lf 1597470)) (node (lf 1384611) (lf 106115557105825) (lf 8657969217) (lf 133053121708086)) (node (lf 1417261) (lf 62127843385361) (lf 3195205) (lf 15436914790))) (node (node (lf 221195) (lf 8929061900174174208146) (lf 62129454243913) (lf 9664659472)) (node (lf 102814874558611) (lf 103916399583387) (lf 1666395090623021106) (lf 12483584058)) (node (lf 88859811120682653817520134) (lf 11953940565911115726914) (lf 3391773) (lf 12885450816)) (node (lf 15906349229) (lf 7852433491) (lf 3514795) (lf 131957099724906))) (node (node (lf 3154370571) (lf 16443220149) (lf 1630361895557480490) (lf 15435874328)) (node (lf 8117288054694580748428) (lf 35738221977629) (lf 68727597867061) (lf 16241279011)) (node (lf 3288670217) (lf 129207314784459) (lf 3326247) (lf 827459)) (node (lf 35737416622097) (lf 120960977551514) (lf 3285391) (lf 35737416622097))) (node (node (lf 5570453523) (lf 1515577) (lf 139104396091627) (lf 119857237147676)) (node (lf 35736342700049) (lf 106115557073053) (lf 14020102025498824769596) (lf 128654538260526)) (node (lf 32438747488267) (lf 15906480331) (lf 3506487) (lf 1876046)) (node (lf 106114751766673) (lf 1135028616763637916) (lf 3187075) (lf 106114751766673)))) (node (node (node (lf 188423) (lf 102816619602099) (lf 2007269) (lf 100065222246416)) (node (lf 10330428900450345598996) (lf 105565532881064) (lf 62129722695729) (lf 1875998)) (node (lf 1876137) (lf 106115490054304) (lf 3285391) (lf 12482797626)) (node (lf 7315234859) (lf 132505178579089) (lf 3211591) (lf 16108003440))) (node (node (lf 10403029131) (lf 7852171315) (lf 66528037642313) (lf 286744)) (node (lf 120409073885339) (lf 103366643826842) (lf 134156727894226) (lf 1597603)) (node (lf 127005875314855) (lf 1630279) (lf 3440927) (lf 12885729344)) (node (lf 3154468903) (lf 1728663) (lf 3457383) (lf 133057014022256))) (node (node (lf 5301985311) (lf 1396146674501828646) (lf 1062978719843958954) (lf 983064)) (node (lf 2080595991) (lf 68723570745373) (lf 138554908639412) (lf 16912449571)) (node (lf 12416524455) (lf 1053954476615417994) (lf 3359023) (lf 15704342595)) (node (lf 35737416572945) (lf 68725718605909) (lf 3482023) (lf 35737416572945))) (node (node (lf 14161207443) (lf 35737953558553) (lf 139104396091597) (lf 128653330300956)) (node (lf 12953329809) (lf 7084401006900703232156) (lf 139104597410012) (lf 138550143057966)) (node (lf 90067113590792198824411146) (lf 15906611405) (lf 3391803) (lf 16241279054)) (node (lf 132504104607913) (lf 1810641) (lf 3416479) (lf 132504104607913))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f2e0ed81e30dcd 0x1f2c30e81d90c45 0xc9c19684248f97 0x40c08484268f9b) (w 0x1f463e584a68f9f 0x16ea3e9c0510c5d 0x181c29d45bb8c0e 0x161a3eac5870a77)) (q (w 0x2d407047d78c0e 0x164629685908fb3 0x162c3edc5f10bdd 0x17bc2f885da8fbb) (w 0x157e303855e8bb7 0x10d427145ef8bda 0x14bc302850a8fbf 0x1f8e30386048fc3))) (q (q (w 0x15322bec6070af9 0xcdc08a859b0b6a 0x16fe29485be8fcb 0x1f4c35047e78856) (w 0x1f8e3f185ec8fa7 0x1fae3ef87e98a16 0xcf23f6c27704e1 0x181c2ec47ef86e6)) (q (w 0x1fc628584a70c0a 0x17423f9c52d0a85 0x45423985490bd6 0x1fd609781c088e7) (w 0x142a3fbc1d90621 0x14b4308460f8c1e 0x150e2a187f98a16 0x9c23fdc2cd0d01)))) (q (q (q (w 0x10d43e847fd8116 0x43c11780188fa3 0x15ae2fb856a8fff 0x86e08a821b0a8a) (w 0x137a400c28104bd 0xb4427a480384aa 0x128a168c50d09ae 0xca0eac1d50882)) (q (w 0x176c25148058056 0x924118480789d2 0x6ac0d685009013 0x1cf41f4874c9017) (w 0xf5c3f78402901b 0x1d341728734901f 0xbec178871c9023 0x14bc2fd48119022))) (q (q (w 0x1a4c17d86aa9027 0x16962ef85a4902b 0x15d240bc1ff0645 0x17fc2c445278a4e) (w 0x2f400c45758bfa 0x181c2d548198172 0x207629585809037 0x16c22bfc5ff0afd)) (q (w 0x2064392481d903a 0x6240cc7210d6e 0x2ec363c7550d8e 0x206640c80bf016e) (w 0x6240fc81b0bf5 0x62410c6e10ee2 0x6235dc7390d76 0x167235bc7210d6e))))) (q (q (q (q (w 0x182c28548238a4a 0x1fe63fc8578904b 0xc82413c3f10679 0x20a617c85050366) (w 0x14022b0c5290ac1 0x49420e841f05fe 0x5c062482b8246 0x1b2400c482d8026)) (q (w 0xcc419983d28d93 0x20c63ee84e6905f 0x15da419c2070559 0x15de2a082630a56) (w 0x20d620e841f09fd 0xfa420183d30fde 0x1c1c3598018906f 0x158e29685628d67))) (q (q (w 0xbe441cc1e90641 0xfb61f6833c9077 0x150241ec5ff0bf9 0x7a4093452b8a56) (w 0x1eac37086ff0a83 0x210641a880e907f 0x152c10e851f0add 0x20fc0f686fe8a3f)) (q (w 0x20fe2ca83368adf 0x210e20e841f0a01 0x1b863d586e1024d 0x149608a85250a9d) (w 0xaf22a0c1ed0a81 0x153e171831d0352 0xafa422c41f0981 0x10415e484785ce)))) (q (q (q (w 0xcbc19983c29093 0x15ce2bf85729097 0x16b2426c265055a 0x1434355484f8bfe) (w 0x1444286874a90a3 0x1a4c28a86a890a7 0x144c28b874a90ab 0x21660fc832090af)) (q (w 0x43c137485b85f2 0x92c137485d8216 0x150642e8541038e 0x217637683fd0d19) (w 0x217e16782cd0d0d 0x142c18787d70c09 0x19f2430c2dd0faf 0x1cc2431c72b059a))) (q (q (w 0x1ef2432c683059a 0x10a2433c67f05ba 0xff43c04869886a 0x1bac00c486b8d52) (w 0x1b0c00c46af8d5e 0x101c35146c38ea2 0x12fa437c6a710db 0x522438c419083e)) (q (w 0x29c33e41498216 0xaf2439c72b0d42 0x177243ac2e1043e 0x181c2e248778a52) (w 0xaba43cc5ed0b8b 0xa6243dc2d502f2 0xa6a14cc29d023a 0x179214ec11b0242)))))) (q (q (q (q (q (w 0x181c2f045e58be2 0x13dc2ba830c90fb 0x178640985e08aeb 0xafa409c2510601) (w 0x146243fc24904a2 0x142a288818bee 0x5cc0bd8883822a 0x5ee26684e682e7)) (q (w 0x178a442c4cb0d51 0x21f42f645e38bfe 0x1eec1408744910f 0x221644286aa9113) (w 0x146628d85190009 0x197a28dc4cb0969 0xc72445c27f0502 0x46c08e81ff0602))) (q (q (w 0x1ccc0bc86fc911b 0x224610982b0911f 0x13da296c52d0b05 0x4bc21548938996) (w 0x44420c840c912b 0x225e2be85fa881b 0xc4244cc46109e9 0x10d4274489b8502)) (q (w 0x1774294858c913b 0x140a294c4a50622 0x1a4a44fc4c9058e 0xa043b648a18502) (w 0xfb41e948a38e72 0x229e06083d4914b 0xab22e5c5df0b95 0x5e422a48a98426)))) (q (q (q (w 0x171e2ff85c69157 0x22b623084c90a01 0x1222457c2970639 0x101c22b44a98952) (w 0x22ce29682aa9163 0xf6a45ac12f04bd 0x139a45bc3310666 0x132c3c148b98992)) (q (w 0x22f617385029177 0x76437c81d70c65 0x142444e48bf8372 0x230e23184f89183) (w 0x1a4a462c2830e95 0xf6a463c73b07fa 0x118c25248c98756 0x23362f885bc9197))) (q (q (w 0xf4a467c3e70679 0x221c27348d187ce 0x235608d829e91a7 0x132c27388870969) (w 0x1d0c203874491af 0x236e2e5845491b3 0x9c446ec15f0291 0x62470c27511bf)) (q (w 0xc82320c64d0c82 0x814471c32304a2 0x13e2472c11d0242 0x1652297c52f0bf6) (w 0x165619b80051102 0x220624b84950815 0x82610482111105 0x84627e825709bd))))) (q (q (q (q (w 0xa6a08bc1170031 0xc8418f88e782ca 0x23ae20284c091d3 0x9ba476c22b04e9) (w 0x8ac16248ef84ee 0x23ce17182c091e3 0x23d619181af063d 0x102a47bc2c70a09)) (q (w 0x47c19e440b8832 0x23ee1f4850291f3 0x23f637180510c3d 0xf5228fc51f0229) (w 0x31247fc3db06ea 0x131a480c081056a 0xe7420149038456 0x1f8c273490581fe))) (q (q (w 0x242626589078a16 0xf1c485c84f0c11 0xd7a487c50b121b 0x24461ea83d30086) (w 0x244e28882dd0619 0x245612784bb09b9 0x20c628a88310619 0x12da245c37f0915)) (q (w 0x16aa154c4570552 0x11421e3c3c70a5e 0x1834285452f88c6 0xcf22efc5df0b57) (w 0x2a41e5460d8736 0x95c15e491786a6 0x29c0704919849e 0x184c073863a9237)))) (q (q (q (w 0x148c2c285a2923b 0x13021aac00506aa 0x1fe413045a38456 0x247e029861c8ff3) (w 0x1bfa490c54301c1 0x144c28686f908ee 0x24960c888f09247 0x17fc493c6090a15)) (q (w 0x24ae27a89298bfa 0x19a22a1c5430fb1 0x24a4279492d85e2 0x17f42ff8608925f) (w 0x16762ce83368bfb 0x13e2498c459097d 0x1a322fec50b0bfa 0x1842499c61d00a6))) (q (q (w 0x164448949358a5a 0x15e62c98578926f 0x17f249cc0a90d19 0xe84499493b85aa) (w 0x116622c84c6927b 0xc8a49fc2d50559 0x177c2ee494182d6 0x137a2efc4a10bbb)) (q (w 0x24c43798943849e 0x1bcc375833d08f2 0x251601681489263 0x11624a3c26f04e2) (w 0x4744a244599262 0x13a2498c26f04e2 0x252614189458fd2 0xa3c30e89050dcd))))))) (q (q (q (q (q (q (w 0x17b425084e9072a 0x142c30286070bb2 0xeac377864307f2 0x1bb44a5c6fd086a) (w 0x1bf4491845908c2 0xa3c321445986fe 0x1b9c2f684e91247 0x1bd422c86f8929b)) (q (w 0x123437586f3067a 0x253e21a842488b3 0x9ba4a8c16504e5 0x1fc1384953852e) (w 0x16662cc833692ab 0x190a22cc49308b1 0xac24abc6e30506 0xd5c4684959816a))) (q (q (w 0x24ca4adc6ef11a3 0x2d41e5495d873a 0x166e2cd833692bf 0x13a24b0c3fb0a15) (w 0x1f8e14189610fc6 0x13244b1c405097d 0x17b42de87df084a 0x181430586070be2)) (q (w 0x131a4b2c4350a26 0x142a4a1c4bf1286 0x1be437e851312ca 0x208c2ab49658dea) (w 0xa4409a8557866e 0x1f7c274842709aa 0x181c2f885ed0b7a 0x1f8c4b086050c16)))) (q (q (q (w 0x1bc435686e90d1a 0x101437e84350a26 0xd0c37984ed1286 0x1be41fc89650682) (w 0x1bb4321895b0dea 0x1bcc375833d06c2 0xfe43f484e28523 0x209c27f84c90dda)) (q (w 0x144c37986eb08b2 0x1bd437c86fd086a 0x22921a1c2910dfe 0xd0c37745bd86ae) (w 0xcf414886ff0b7a 0x1b92148c6f30dd6 0xd0e05a80a9125a 0xa422dec9330dd9))) (q (q (w 0xc3c3734291891a 0x16c62db85b08be3 0x1be22dbc9350a15 0xab2305c6f50fd6) (w 0xb1c18e47e38b6e 0x142c48583c88fd3 0x242e17282be9047 0xa42496c82709fd)) (q (w 0x24e41e442918926 0x142c30485ff0b5a 0x182609484268b5b 0x9dc14182710dc5) (w 0x181430385ed09d2 0xfe41df86430a16 0x143c25e86ed0dde 0xa4425c892d0dfe))))) (q (q (q (q (w 0x123437c843508b2 0xeac37986eb0dea 0x1bb225cc6fd0522 0x13bc48644bd92ba) (w 0xe8c4a5860b0a16 0x1bd437c86fd07f2 0x24b4264860a89df 0xdd437e84ef0dfe)) (q (w 0x123422c845f06a2 0x1bb437783f90972 0x1bcc3758291067a 0xf741d185ac89df) (w 0x1bac19e83f30cd2 0x1bb437783f90de6 0x13c425045ad8522 0x187437283950556))) (q (q (w 0x1b9c37189050456 0x160c274828f0506 0x181c2c985d90bda 0x142c30586050c22) (w 0x1bfc37e84350c86 0x1bd410384bb125a 0xcf437783f90df2 0x160e0b786f30dd6)) (q (w 0x1bf2302c27f0621 0x160c26084c90c16 0x1bbc1fc84ef0b5a 0x1bb4246829108b2) (w 0xa4614883ab0972 0xa4422cc5130df9 0x1032148c48d0df2 0x584402440d866a)))) (q (q (q (w 0x102e088840a8973 0x137211bc10f046d 0x44420744dd883e 0x8d60878234881f) (w 0x6521d9c3330765 0x4340c94195821a 0xd76198835c8327 0xd220a5c10b0295)) (q (w 0x43c119432f865e 0x8c608782308467 0x137a1a4c41f1005 0x107424444df883e) (w 0xd7e198835e8913 0x111a198c3310fdd 0x106c22544478836 0x121e20e84868897))) (q (q (w 0x2022224c41b0891 0x44444044ef821e 0x16b620f89148b07 0x1f7a0c0c1050301) (w 0x4140c146078a26 0x110e20984428307 0x1362222c4130889 0x41c10e44d9882e)) (q (w 0x8660838218843b 0x11d209ac1030269 0x10542384475882a 0xea619583a888e3) (w 0x4da0bfc10502fd 0xc9c1a241378206 0x4260848408868b 0x1f62204c41d0951)))))) (q (q (q (q (q (w 0x144c0ea44a987f6 0x86e083821a83ab 0x5ca1aac32906a9 0x14444304173820a) (w 0x1f6607584a88deb 0x12290c5210009 0x147400245238a46 0x14762a28114800b)) (q (w 0x4522a2c5470229 0x152c08a45478a92 0x4562a681148a93 0x142a19bc597066d) (w 0x17fc29b450b8c22 0x14e62c985388a6f 0x15622a5c5f70aa1 0x17e42b6454d8bee))) (q (q (w 0x15162fc85448aa3 0x1219bc5f9066d 0x17ac2a340058bd6 0x15662f585988a8f) (w 0x14822a4c5d70a91 0x16d42cd45218b6a 0x148e2c285228adb 0x62085c10b0031)) (q (w 0x43400c41118222 0x43e0878018821b 0x6208cc1190031 0x1b3400c45858d16) (w 0x165e36c80188b27 0x622ccc6d50031 0x1b7400c459b8cce 0x175e36880188b6b)))) (q (q (q (w 0x49a00cc61b0031 0x44093400b8016 0x5600a81268023 0x422093c6bf024d) (w 0x1b22084c411065a 0xcd420545eb8eb2 0x103e20c840e8bef 0x8422c1c4190b05)) (q (w 0xcd40884211883e 0x49e3ac81268223 0x1612204c37b0811 0x1d742c945858d2e) (w 0x165e3b485968b27 0x166a2ccc7650b31 0x1db42da459b8ce6 0x175e3b085d68b6b))) (q (q (w 0x150200cc6250031 0x144c3e843138626 0xa422a0c38f073a 0x1bcc19e42918926) (w 0x2ac49f45f98dd6 0x13be13484ee8bff 0xa44375840b097d 0x186e1fd868c8c23)) (q (w 0x43a333c30709c9 0x1a32345c0110016 0x1b8c14187f90126 0x1b261bd84028d7f) (w 0xf34366c3530dd9 0xb3418646d1816a 0x1b94368868c8dab 0x183c2d886bf0456))))) (q (q (q (q (w 0x1304321861b040e 0xa4437b86eb0816 0x1bf430883a30dde 0x1afe42789268c23) (w 0x24b2368c353121d 0x144c37f86f908fe 0x1b6637986eb0a1a 0x1bf236ec0ff0b79)) (q (w 0x18462fc86110db2 0xe6c305c61b0c15 0x182e30586ee8c37 0x12ac0e683170be1) (w 0x16442f684e30866 0x1bb41fc850b0fc2 0x182c23f8505058e 0xfc430d840301c6))) (q (q (w 0x1bac20586f31286 0x1bf426482910bf2 0x1f922f8c6ef0c22 0x64a305c43b087a) (w 0x1fc470461b8082 0x10406346d98012 0x1f842c34759857e 0x1f7e2ee84a48fa3)) (q (w 0x139c13b827112ad 0xfe41df87e10bda 0x17c425d86ef0dda 0x17c630884c90dfa) (w 0xfc42dec9050b79 0x145437f86e70c23 0x24ca3f7c6fd0a1a 0x3fc4994803920a)))) (q (q (q (w 0x20262908570900b 0x17c62fc87ef0be1 0x141415a80d10189 0x131c04086f31286) (w 0xd641bb83730806 0x1bac20588ff07a6 0x17c414883ab07ce 0x123c37c440b8bf2)) (q (w 0x14bc2e585aa8be3 0x12223f7c6f70df2 0x1492430c503036e 0x207c1e5488185b6) (w 0xb541f080ab09f2 0x243e17b8320921b 0x245a35fc6bf122d 0xe8c4b1491587c2))) (q (q (w 0x24d61e684511267 0x1f2c14783950a51 0x1b9c07d86430c3a 0x1014263452981c6) (w 0x42429185b88f97 0x14bc02e8059011a 0x16bc3f985cb01c2 0x2a448b80e50b66)) (q (w 0x100a49cc35307c2 0xfcc1ce893f81f6 0x24e4334891f1297 0x12b435686e90c86) (w 0x108434686f70df2 0x247e14885f90816 0x1bb249cc7d10621 0x1f74274491f923e)))))))) (q (q (q (q (q (q (q (w 0xe8c26147dd8622 0x247a4adc20712af 0x186a48fc40b091e 0x141415f82bd090a) (w 0xa0c483495d87e2 0x12f625e85f892c3 0x2341da843f0b29 0xf342758059003e)) (q (w 0x206c3ed80e10796 0xc342c3858b0a76 0x141426482c70686 0x1bc437986eb125a) (w 0xfc41b086ad0dd2 0xa3c2fc891f0dfe 0x206c2e289348687 0xb1c27d830d0b0e))) (q (q (w 0x8ac4ae44eb88c2 0x81c1d187ca8b2b 0x171415683cd08a2 0xc342c3857d1036) (w 0x1b8c2ca86e5059a 0x13ac28184c912c2 0x118429486690152 0x38c36686ed0686)) (q (w 0x1844373828f0806 0x12f432186fd0dee 0x247c37f85f907e2 0x123c34682910df2) (w 0x81c47543438816 0x14a623185fc89d7 0x14122cac2070fd9 0x9dc3f445fd85ce)))) (q (q (q (w 0x19a623187de8c23 0x1fba2dec3e70b79 0x1bfc4a18405091e 0xb1c418468d8de6) (w 0x1a3449685050992 0xf4c147835106ee 0x16f437383ab0c86 0x1bcc375840301c6)) (q (w 0x1bbc1f3840b0522 0x12f437e85f90686 0xd0e0ae826e8523 0xf0a1b9c37307a5) (w 0x217414845bd868e 0x102c22c85f08523 0xb1c19042918522 0xd4c1e3440b839a))) (q (q (w 0x1f4418643c788c6 0x17c6045892088b3 0x1ff2346c2f10a05 0x21e429746cd840e) (w 0x1b8e26584070c0e 0x100a372c4631255 0xd9c1aa46f7900a 0x11bc23687e48f97)) (q (w 0xc7c0d7820488db 0xb1c18f446f8646 0x7e417183208fbf 0x1fb643084fe8fd3) (w 0xf223f7c2cf0fad 0x1b623fec0a907c2 0x95c26e46d9810a 0x28c10382be90c3))))) (q (q (q (q (w 0x23ae19f83c290f3 0xa3c27b87df0dcd 0x249c484883d04ee 0x1f7e1ee86430996) (w 0x1bec3ef84bd0805 0x141225ec6fd0522 0x1b223efc4ff10c2 0x1b263ef85f907e2)) (q (w 0x1bfc2fc83f10522 0x14942ea44bd897a 0x13ce23184f290c3 0xc8248fc5d108e1) (w 0x136c260492d8402 0x25761bb835e926b 0xc8a4b0c0f90641 0x26c2de49638402))) (q (q (w 0xdbc1b2845092cb 0x259e29285c286cb 0xf5a4b4c4cb09e5 0xb024b5c0c306b6) (w 0xd24498496d85ce 0x95c26f493189be 0x25c6125823492df 0x14124b9c2c50582)) (q (w 0x2ec1604975856a 0xc424bcc19112ef 0x1834201497b8b0e 0x130c051883292fb) (w 0x248c484483387aa 0xafc0d4861a9247 0x26060ee811492ff 0x1bfc37d89230dcd)))) (q (q (q (w 0x100425e49238dfa 0x248e1488922897b 0x12f449188030bf1 0x200e1bd87de897b) (w 0x1bcc37588270d91 0x133c4c046c9897a 0x5ec48383110ada 0x25341478441087e)) (q (w 0x1ab437486f10dce 0x20943ed87e101c6 0x190c402850b0b22 0x12f43ef847f0df2) (w 0xd8436486fd0df6 0x1bcc37588270bf2 0x9ba0bdc291097a 0x227c18644bd8456))) (q (q (w 0x156c0c045f9920e 0x6d403241818a8e 0x1b2623f84fe8d5b 0x9d41398249046d) (w 0x20161bc833c8de3 0x8d244fc2cf0619 0x248e15e82c10102 0x5fa206c4930819)) (q (w 0x12c24a6c51d0a9a 0x24824c0c8250bca 0xbf428249838146 0x62c15e42fd88f6) (w 0xec426349858456 0x120c0fd84aa8763 0x261e0db850283f7 0xf4a4c4c09301c1)))))) (q (q (q (q (q (w 0xf0a4c5c37f06ee 0x8ac15f498d8116 0x12062408500931f 0x15924c8c2e30639) (w 0x14022b2c1e70a8a 0x11e43ef499388f6 0x20641ea4995867a 0x265e1d183c29033)) (q (w 0x149219bc3370b3d 0x109a2cfc1dd03c2 0x86a096c43d025a 0x92c11849998476) (w 0x267611782c49337 0x20c24cfc47f0fbd 0x207415749a18996 0x26564138994903b))) (q (q (w 0x1bb24d1c20704dd 0x143437e417b82f6 0x1bdc37349a582f6 0x209c0bd86fd0a2a) (w 0x269437f86f30dd6 0x24f437c46f78dda 0x24f629682ae8dff 0x1bdc37e85130dfd)) (q (w 0x14020bdc17b0dda 0x135423646ed8366 0x2ac1e446f789ae 0x26960c682c08dff) (w 0x1c6a4d3c28f0e31 0xb5427c49a985ba 0x10fc220846c9357 0x26b602f870888db)))) (q (q (q (w 0x148a4d7c05f0d1d 0xc324d8c0ad0162 0x13da4d9c28705b2 0x26d616c830d0486) (w 0x26de0e781d30a39 0x26e605780b30a41 0xc324ddc3f30679 0x4524dec2c9050a)) (q (w 0xb124dfc1cf03a6 0x187a4e0c2c10496 0x4435949c380a6 0x19aa4e2c70f002a) (w 0x26a61f983f11352 0x1c224e2c00b1389 0x92c28149c780a6 0xf5c04183d29393))) (q (q (w 0x271638789c49397 0xafa487c1f7121d 0xbcc18f49cd845e 0xbdc17989c4939f) (w 0x76421a87dc93a3 0x24ce499852e8fbb 0x274e16080810579 0xb5443d88971185)) (q (w 0x275610984b2912f 0x12c24ebc24f0469 0xb12443c607110e 0x1f408749d984da) (w 0x12fc127823093b7 0x11ac27a49dd898e 0xcbe19783c293bf 0x7340e549e1875a))))) (q (q (q (q (w 0x27961d584c693c7 0xeac25f824f098d 0x27a60cd888293cf 0xeac4f38231098d) (w 0x27b60c6897293d7 0x4740af823704e1 0x220a4f7c6f10292 0x12c2095c1310256)) (q (w 0x76c3104131880e 0x15362a6851c93e3 0xcde19383370689 0x70225ac5e30969) (w 0x84c12f49f38ac6 0x18160ec860493eb 0x268a0fcc1f91321 0x14b40e082ab0252))) (q (q (w 0x121428249a38ac6 0x27e623184f493ef 0x1a924fdc4070965 0x1df44fec63300a6) (w 0x1884029869093ff 0x1543194a018e46 0x17c30b4a038efa 0x1443134a0580aa)) (q (w 0x5ea503ca050d32 0xe542534a0990ba 0xd5c1f383d69417 0x283e1d584be941b) (w 0x5ea508c05f0d3d 0x29c33a48b5916a 0x1a02509c7230d32 0x285639786a5014e)))) (q (q (q (w 0x282250bc50f0941 0x76439d4a19940e 0x22ce459850a9437 0x17c3494a1d859e) (w 0x1572510c73b143f 0x1d220bfc17f0a42 0x165a2aec63503e2 0x288e3d180110016)) (q (w 0x28960f681e90015 0x289e0f681e90d15 0x1ada514c69f0029 0x28ae39480110016) (w 0x1a7c008800b0b09 0x125c0a54a299452 0x54515414b8396 0x28b61e783b29457))) (q (q (w 0x1aea517c4dd0a01 0x1d040058011002a 0x28ce1a484c09463 0x130a51ac2510579) (w 0x1f6c45c4a378106 0x28e617789229173 0x64c1bf84910911 0x202e40585030a02)) (q (w 0x28d24c3c98709fd 0x57c0e54a358492 0x160c2604a3b82ca 0x24361a9890c947b) (w 0xcba51fc0550e45 0x16e40844a41892e 0xdf406e41098a4a 0xcba2dcc3f30806))))))) (q (q (q (q (q (q (w 0x28ec0a54a43875e 0xf6c47f835e8297 0x291e0a18274948b 0x292643f8235057d) (w 0x18d2525c8bb0efd 0x184a526c6390996 0x123c2fb4a4f80aa 0x101c3884a51891a)) (q (w 0x19c1be804a94a7 0xb8418f404b80c2 0x29560e28a3486fb 0xc7a52bc37f0911) (w 0x13244ab4a59946a 0x28de51b89cc92af 0x140a52dc4630d45 0x28ea52bc50114ae))) (q (q (w 0x4ec0e54a5d8566 0xe7419e4a5f83de 0x298621a84a2873b 0xb9c18e4a6383b2) (w 0x299e413850494cb 0x1122534c0430189 0x1402535c4ab091e 0xd4c34d4a6d88ee)) (q (w 0x29c61a983ca94df 0x177a539c0bf07a9 0x112a2efc50f08c6 0x5e4229444b82d6) (w 0x29de2b5851c94eb 0x16aa53cca0b0d31 0xc7a3f3c4070fce 0xa5c19143138626)))) (q (q (q (w 0x8da53ec1ed14f7 0xd4c3de4a7f810a 0x17862f084f49503 0x2a0e0f482f90639) (w 0x9cc137807d046d 0x2a1e0b781ca950b 0x2a2617b82f31451 0x2622545c3a1140d)) (q (w 0x6344ed498981ca 0x281a546c2bf0582 0x7f44e24a8f920a 0xfac40749c583ee) (w 0x2a4e47e868e9523 0x103a4e3c9c70c3d 0xcd42c1440f866a 0x10260d984088b07))) (q (q (w 0x122a516c0831459 0xe7c0fd448b883a 0xe7e1fd895e83f7 0x1a2a465c50f1195) (w 0x1434449468b802a 0x230e28788c29127 0x245a4afc09b148d 0xfec3fe491787f2)) (q (w 0x24561fc89148ffb 0x298a4d9c50d1365 0x20bc4884a478a26 0x250e438894294c7) (w 0x5fa44bc50f112d 0x144c3f5417f820a 0x242628689088fd7 0x11b22bac5110ae9))))) (q (q (q (q (w 0x14444da446d8826 0x1bde20a86f6936b 0x182a095c1030255 0x49c345460b8826) (w 0x28de1178a368d17 0x27b24b4c51312d1 0x145c30249ed801e 0x1b461fc86d08c0b)) (q (w 0x28723f7c5110fdd 0x145c3ee4a1d8a22 0x2a560d684888fbb 0x28aa54bc29d1321) (w 0x137c2604a2b8e52 0x2a6e0a186f09533 0x31600380090189 0x109a2bac2dd0ae9))) (q (q (w 0xbd418e4a9d880e 0xa5418e4a9f852a 0x4c00b86ba9543 0x2a8e12582708d77) (w 0x2a9611b80090291 0x462553c083098d 0x88c1168a31030e 0x3fc30b41878d76)) (q (w 0x15142bd82928d77 0x1ed421a87c88527 0x2aa62a981348af7 0x13024b3c9670885) (w 0x10d43e24aab885e 0x10d43dd4aad8f62 0x542c94aaf8f5a 0x7b40f48a250022)))) (q (q (q (w 0x4400a85b49563 0xa54559c7a70016 0x2ade0b281e9156b 0x115a55cc3530799) (w 0x207c27b4abb86a6 0x1ec15f4abd8ffa 0x2b0630d82be957f 0x2b0e170812110ea)) (q (w 0x22ba562c3e90bf9 0x8ac51948af83fe 0x2a6409f85f6958f 0x2b2e11584bd1593) (w 0x452240c4dd0901 0x132c3d54acd85be 0x288a567c7a70f46 0x542da88210996))) (q (q (w 0x2086567800b0022 0x2b3e0e582670579 0x7a41718ad1830a 0x4400a811095a7) (w 0x1a2a56ac4190016 0x540854ad7843e 0x2b6e093801115b3 0x1dfa56ec1e91321)) (q (w 0x1efa56fc635072a 0x1e42570c7c30996 0x1c62571c68507c2 0x10c0634ae58996) (w 0x1392573c9d30582 0x12543894ae9886a 0x2fc1eb4aeb88c6 0x2bbe2648a0e95db)))))) (q (q (q (q (q (w 0xb8c17081fd1451 0x117a578c31f0646 0x7f456b440d881a 0x8ac15e4af383ee) (w 0x2bde03d82c495eb 0x8ac25e802d04e1 0x4f456b827095f3 0x28b4281402d805a)) (q (w 0x212c19e45ad8b5a 0x2bee26e8a56945b 0x12ca1e8c3d115cd 0x6cc5174ae78bc6) (w 0x76c30b4afd95f6 0x2c062a28aa895ff 0x9c21edc35107b5 0x4fc56b4b038132))) (q (q (w 0x224a582c27104e6 0x13da449c50d1252 0x17ec4abc3c912ae 0x2c1e30787e10b62) (w 0x2c264378435084d 0x982585c4930d45 0x17842594b0d8426 0x2c3e17582be8bc3)) (q (w 0x2c4602080451191 0x2c4e32783fd0c79 0x195400880150c81 0x175a320c6550016) (w 0x1e6c00a80110016 0x54005810c962b 0xa5c56a8a98962f 0x4400586c29633)))) (q (q (q (w 0x1c2258dc777002a 0x19da58ec779025e 0x281c0bd4b1f814e 0x2c8e2f2853e9643) (w 0x1e2251fca3f0c41 0x1543104b25880e 0x2c7e05a8b1e964f 0x122594c2e70579)) (q (w 0xfe06e80d9007e 0x12605580b50cc5 0x3761fc83fb0d31 0x195a1fdc0a90cd9) (w 0x62595c12f0126 0x2c2c94b2d8022 0x1e5c597c011002a 0x2cce17a831e9663))) (q (q (w 0x1a8a511c0151445 0x142a59ac63100a2 0x4bc3d949f393e6 0x1443544b378e32) (w 0x23fc5164b398c6e 0x143c2d54b3b8756 0x70401c89e8967b 0x2cfe053898893d3)) (q (w 0x200421384c909d5 0x1f6c29388cd09ca 0x2d06113893489d7 0xc325a1c1d9061d) (w 0x9ca5a2c27f01da 0x14543e04b47805a 0x118c53a4b498a2e 0x24e614089389697))))) (q (q (q (q (w 0x3fc5a6c1f10641 0xcd41998942969f 0xb8c0c48af496a3 0xf842888abc8313) (w 0x11740c94abd85ba 0x7dc1904b538b06 0x235609088d496ab 0x2d5e28783950cd1)) (q (w 0x11c240ec81d0795 0xb6444044718ba6 0x70401c818285b3 0x70401081368307) (w 0x174e1a8839e826f 0x152e28e854b026d 0x220621a812f084d 0x14625acc5cb08a5))) (q (q (w 0x151c48f4b5b8162 0x118c5ac8b3c923f 0x24f649e850a96bb 0x282a5afc60b084d) (w 0x113c1e54b6183c6 0x213c4ab4b6389f2 0x3f41904957907a 0x2d9e07e831e96cb)) (q (w 0x14625b4c8771679 0x7c44b04b6b812e 0x139445684a292c3 0xede1db84d8915b) (w 0x2ba2043c3bb010d 0x7643f743bb8a26 0x10ac1a6844496db 0x2b45ad4445884e)))) (q (q (q (w 0x2dbe519831e96b7 0x22ca5b5c09516d5 0x76c46548b382f2 0x12cc1db84b696e3) (w 0x16c02b8520876f 0x128c1a7844296e7 0x110e0d081a5094a 0x251a49fc3a1127d)) (q (w 0x1cc4cc4b758446 0x2d724ccc2af0556 0x1b341564b5d880e 0x95412885008d9b) (w 0x2de6111893496ef 0x11d2430c86108e9 0x7643eb4b7b86ce 0xd9c2ea847496fb))) (q (q (w 0x2dfe53a84570a4a 0x9ba3f8c4350fe1 0x26fa5c0c24b04a2 0x199c5304b8396e6) (w 0x22aa333c515086a 0x4e454248ab86a6 0x2e1e0458272970b 0x226a404c8090439)) (q (w 0x6344bb489b83ae 0xb140d5830292ef 0x17c3c14b89857e 0x1e025c6c6ab1717) (w 0x2e463548b8f80be 0x20225c9c05f0ce9 0x260a404c10700e6 0x15c410e498381c6))))))))) (q (q (q (q (q (q (q (q (w 0x17c3bd45718ada 0x2e5e0288632972b 0x18d25ccc0510c71 0x2e763bf8b9b80a6) (w 0x18da5cfc05b1371 0x17c31e4ba180a2 0x2e964d6868e9747 0x19125d3c05f0ef9)) (q (w 0x19224d3c88b134e 0x1a9a445c88b118a 0x2c5a462c77f00be 0x140258bc1270022) (w 0x440634ba9883a 0x2b0415e4bab802a 0x288e3d18a229583 0x1a925d6c05f1635))) (q (q (w 0xa0422c4baf80be 0x2ece02f86a89763 0x116022845b12b9 0x28a222dc10b04dd) (w 0xb743e1495d80be 0x2a43c64bb58d02 0x14642e74bb78d02 0x1a3c5d886a89773)) (q (w 0x2eee02886289763 0x2ef6391805f0d21 0x2efe02f8a131241 0x1c8a5e0c0510c41) (w 0x28fc0bd4bc380be 0x2f165de817a947f 0x19d25e3c2070fc5 0x24f25e4c7730156)))) (q (q (q (w 0x2d416787ef0376 0x105c20984e29797 0x2f3e56b8946979b 0x2f460038009018d) (w 0x2f4e06180c10d85 0x2cb600580151659 0x2f5634282dd0f91 0x35a5ebc0b50e01)) (q (w 0x43c22d4047808e 0x116e44787ba81af 0x223e28a81d91271 0x2df25e5c5111795) (w 0x4a44f94b7d8a2e 0x2f6e11382be97b3 0x28a25eec0390a41 0x1df25efc2ed05d2))) (q (q (w 0x18e25f0c77b08c6 0x1e025f1c78300aa 0x166a5f2c7090502 0x2f9e008800b002a) (w 0x4400580150b31 0x1b143a987e497d3 0x204433747538f0a 0x1b9e51086e69023)) (q (w 0xf661a883dd07b1 0x2c5a4acc17912b1 0x2eb45144beb8352 0x2fbe0978a9c97db) (w 0x281a5f8cbaf0ef9 0xbe42404bf38402 0x2fde02f86a297eb 0x17c3504bf98ef6))))) (q (q (q (q (w 0x1a6a5fec77917f7 0x1543174bff80be 0x300e02886309803 0x1eb43db8ae90f75) (w 0x1cbc5748732980b 0xbd452b4c078e56 0x2bfc3524c098242 0x302e12b84c095ff)) (q (w 0x1aa4606c0a710f5 0x303e39987c90d0a 0x304608e81210409 0x1aaa4f8c9f10e5d) (w 0x1852609c63900a6 0x2d5260ac621014e 0x28c2f84c1785c6 0x4400586c69833))) (q (q (w 0x1e7c5f44c1b802a 0x306e3c38c1a97d3 0x2b5c60ecb171651 0x18b45964c1f9086) (w 0x7dc1008be88c5b 0x308602f8776965b 0x205a611c0a90ce9 0x2f843c14817852e)) (q (w 0x309e4848a22984b 0x1b8456a8ab3158e 0x2e045424c2984ee 0x1e0c5f084f89857) (w 0x30b602f873a97c3 0x1de2617c7a70d15 0x4845fa4c3180be 0x30ce171898497eb)))) (q (q (q (w 0xcba579caf3128d 0xbe13983c3005e 0x30d61d583490985 0x2c6614a868b1631) (w 0x30de39a80b50f25 0x1882487c0f9121d 0x3840288629016a 0x47456489529873)) (q (w 0x2b1c21785f69593 0x30ee115827111da 0x30f604c809b0221 0x309e3708c271565) (w 0x27ca607cc0f0f75 0x24243df4c3f82f2 0x5e43de4c418f86 0x2d743e04c438e6a))) (q (q (w 0x1f143d987bb08b6 0x87c5614b5d8f92 0x310662087c09587 0x3116345800b11c1) (w 0x34e06983cf17a1 0x44093800b15b1 0x1bb63768a56879f 0x25124c9c2f91325)) (q (w 0x13742814ad9886a 0x312626e8992988f 0x1b6414b8af90219 0x2de44818b170666) (w 0x210c24c8c3308ba 0x2bd411582bf0082 0x34c0864c3385ce 0x2bca069c5fd0642)))))) (q (q (q (q (q (w 0x88c5144af383fa 0x20c0694c4b928e 0x240c15f81a9035a 0xb9c115818915ea) (w 0x34e0bc8bd88107 0x34a0d4c1b30409 0x34e5158b15039a 0xc6a2dbc5b7181d)) (q (w 0x92c4a3431b839a 0x7f45ba830097b3 0x2dd618f832311ea 0x2a964a38aa51509) (w 0x18c4319846314c1 0x2982626c639181f 0x22cc2ec82c70636 0x1b843cb84630fc2))) (q (q (w 0x1a2c5f48b151456 0x251c1038223185e 0x2b844fd431b8372 0x27e2617c7bf0f6e) (w 0x1ed43d887ad0996 0x14c31b4c4f8f5e 0x24ba629c78118a3 0x10bc54c4c5588c6)) (q (w 0x124c11584bd1586 0x2f9e33d8be698af 0x2f3a62cc9fb0f2d 0x2f3e173884303f2) (w 0x2dc262dc8c30f19 0x22ac33a4b7190ee 0x28ca62ec6770cfe 0x2c6262fc275085e)))) (q (q (q (w 0x17ac14b8b510232 0xce01980608233 0x2cb22f5c2f710b1 0x1e5c558485983fa) (w 0x2c6628b8b609563 0x2afa596c1211891 0x145c3fb4abf80fa 0x29862898a608fef)) (q (w 0x259a551c2511545 0x48424049678826 0x2536082894c8903 0x218248fc415123d) (w 0x44c2214861882a 0x82608382088227 0x2b2a1e8c3d10581 0xfe45384443823a))) (q (q (w 0x226e28a889a87f3 0x19a249cc5151271 0x208462c46698a1e 0x81c3458b151446) (w 0x1f0461787ae94e3 0x2d860d68b169597 0x29ea60ec68b1839 0xa545994a7b83fa)) (q (w 0x9c453f802e9667 0xc545d48c4494ff 0x29fe26e8a7f052e 0x281a5d4c0510d49) (w 0x8b45344c2f81fe 0x29a626383d507a6 0x29e630b8aff14f1 0x30fe3518c3f0d21))))) (q (q (q (q (w 0x2982624c333097d 0xdf22eec4630bba 0xb5449e437d852a 0xd761ae840c98b3) (w 0x19b2630c0ab0d0d 0x15ea631c72507c2 0x1852632c9451212 0x247431e4c6781d6)) (q (w 0x1aac0728686923b 0x1a94072868098d3 0xb8c1708ab298d7 0x1a1c634891a98db) (w 0x31be072891a98d3 0x319a638c2f31565 0x2ca2633c91d01ca 0x2bf423d8b6115ae))) (q (q (w 0x2102639c843145e 0xcb42ab484187d2 0x2d2c22a813706c6 0x155e23181791196) (w 0x110421a843f09aa 0x25144838bcd0af6 0x171c3f085ed0bb2 0x31d62d58561124e)) (q (w 0x42263bc46314c1 0x2d2c0ea82d10822 0x2aac5c0410988c6 0x86a63cc22304ae) (w 0x2d2c16880730822 0x118c4598179055e 0x225e055889685a3 0x26ac08a83e50ad9)))) (q (q (q (w 0x31f60dc849898f7 0x31fe13782b30395 0x181a640c49702f5 0x43a2edca610bb6) (w 0x101c44346078452 0x18bc0298778910f 0x25146328aac9907 0x1ed416a8c4e98cb)) (q (w 0x320e64186a0990b 0x3102643c295063d 0x12440bd4c4198ca 0x322e3ec86a49913) (w 0xc7c0f681e918e1 0xbcc5f44c718646 0xc8c18f81ed03d2 0x20e617b8838991b))) (q (q (w 0x251a635cc6b0cb5 0x8ac56384911592 0x1a8a647c48d0bee 0x313402886ab0bba) (w 0x176459c8a030fa6 0x9ba2eec0ff0fc2 0x17740bd46098c12 0x21645014c4d839a)) (q (w 0x29344fc86309407 0x2bfc5cb81db0c72 0x1f842fd85dd01fe 0x3fc0ed8636949b) (w 0xc741638a4d0f82 0x3fc59c45dd8bba 0x2c5441086e4949b 0x29ec5d68af08dcb))))))) (q (q (q (q (q (q (w 0x23d4503831f05c2 0x10d453c4af1985e 0x29e635286a90d42 0xa5450381f717d9) (w 0x30a259ccaf1052e 0x2ce4617832105c6 0x5ec5788295052e 0x17dc5618a9895e3)) (q (w 0x14c3184b398456 0x132c20385e09853 0x31b45688ab28bc3 0x2c5463b8be895a3) (w 0x31de0f681cd1562 0x2c263528b090d41 0xb8415d8983063d 0x22c09481c31612))) (q (q (w 0x31dc10f827104de 0x209446687e10bb2 0x6340e541c395ba 0x2fa441089f89307) (w 0xb8463f8139162a 0x17ec0e1831d058e 0x43a0e1cadd0fc2 0x87c513809b1306)) (q (w 0x4a413782730452 0x1ed42bd8407084e 0x1eac3b887c30f7a 0x43e41288cd0f8e) (w 0x9c415d80eb1831 0x7c456b8c6d0c6e 0xf5a15dc7a703da 0xf74571826f056a)))) (q (q (q (w 0xb9463688c30272 0x5bc15d831d058e 0x118c297845306a2 0x197c3dd86a9080e) (w 0x70c3e287c10f66 0x17ec5788add021e 0x43e49385c70fc2 0x2cc20e1c1e918ed)) (q (w 0x2fa441084e5086a 0x1f842f68af115a6 0x43c14b829504ee 0xaec55b8ad08577) (w 0x2bc40878295052e 0x72443a8a98821f 0x43c563822b097a 0x43e57884950bee))) (q (q (w 0xaee19185dd02f5 0x1776542815d1549 0xc7c2ee811d17b1 0x70a15dc2bb189a) (w 0x6e42b78be916d2 0x19f20e1c1e903da 0x1a8a2b7c72b190a 0x118c396867f1236)) (q (w 0x1fcc07e856f14c2 0x1f842fd85d90a16 0x133419b456f81c6 0x11941cb80211307) (w 0x129c259894f084e 0x18e42038a611416 0x1ea43de87b50af6 0x1764045856f0f8e))))) (q (q (q (q (w 0x2b2c41288cd0fc2 0x2a724fcc9270bc6 0x1f1c3de87b50af6 0x27e40e386f09417) (w 0x7c40e682070442 0xd12110c10f0386 0x26c4213834d0b42 0x101c3f38053009e)) (q (w 0x1edc3d786330e5e 0x209446687bf0ec6 0x15bc50543459242 0x4a45848107068a) (w 0x9c4137808b13f2 0xaec0f880e30442 0x43c0e68825119a 0x88620387bc820f))) (q (q (w 0x70c09281070625 0x1e02083c10f0576 0x1f043dd863716ae 0x7340f881070f92) (w 0x10a2083c10f0576 0x4a4136808511d6 0x8de1258a85046e 0x2c5448d82f70cfd)) (q (w 0x135419b43138e5a 0x13d41b583870696 0x8c23188c30bbe 0x246c179867e868b) (w 0x10441a2872d0626 0x4e458484270852 0x9c4137808b0252 0x142c3f98435046e)))) (q (q (q (w 0x209446687e10bf6 0x4a45af4313858e 0x8344c0826f076a 0x11a42358407040e) (w 0x2b2c397889309ea 0x1b4c3b18ae10f6e 0x233462783130f7e 0x249c41285fb0bc6)) (q (w 0x1822189c2c70fc2 0x101c41288cd046e 0x1f0c3de87b50af6 0x10dc3f243458f8e) (w 0x30ac09484270872 0x134c268836502ea 0x172c27a84f908a6 0x118c20385fb0b7e))) (q (q (w 0x1ccc3dd87e1167a 0x1dac3d287c10f66 0xd1418987c50db6 0xc8c18e80e3058e) (w 0x41e083810f0576 0x41c15dc2771881 0xc4c55b8b5c8627 0x1f921a2c107021e)) (q (w 0x13d41b283b909a6 0x2d921c3c2d51356 0x10dc1c3868505ee 0x1e943b586db0872) (w 0x17ec0cb840708c6 0xe1e59e85cb0fc2 0x177c21283850f01 0x16fc2e58451070e)))))) (q (q (q (q (q (w 0x2acc59e8463080e 0x1f043d987330f76 0xd1418987c50f92 0x43c0838295052e) (w 0x13245078c62820f 0x27c2189c4f509f2 0xb1c168831301f2 0x7340e88323063a)) (q (w 0x12b42318a6103aa 0x198463486aa83a3 0xc7c13980fd0116 0x268c0e082c70252) (w 0x18e2168c7f30ac6 0x7340ed832301fe 0x76e39a8c4305a2 0xc02168c0ff1669))) (q (q (w 0x100c0d7833d07e6 0x129c1c782d1063e 0xc4e3b0879b039a 0x6bc189811d0635) (w 0x744168831f0646 0x10d42fb825903b6 0x17ec2ec850b0a5a 0x74649385c70fc2)) (q (w 0x159c2b6839703c9 0x2b640aa8547022a 0x177c1b58301032e 0x105c46183b9086a) (w 0x118c16384f509ae 0x13120edc30501fa 0x76c1118271077e 0xc7416384f50992)))) (q (q (q (w 0x118c53081cd0646 0x22c3ec86aa83b7 0x18e413887930cc2 0x70c0f8822313ce) (w 0x1b320f2c7350bee 0x1aac168cc6f014e 0x142c29687f30cc2 0xc4c07e86868627)) (q (w 0x794191831d058e 0x79628587f30e6a 0x196404587d90d45 0x279c60782710f16) (w 0x7340e181f10446 0x1a8a189c72d0bee 0x142c29687f305a2 0x3f433f42d18cb2))) (q (q (w 0xc8c18e82c705a2 0x7940ed872d0626 0x1f343e781d102f6 0x1fcc2ec85fb119a) (w 0x10d428587e1104a 0x746083810f0bee 0x5e408482d31345 0x22c3ec86a08213)) (q (w 0x18bc13887890cae 0x2ac40f8822313ce 0x12b40e6810902f6 0x19f2084c7f30d96) (w 0x283c3c483e101fa 0xb1c46184f50992 0x17ec0848323063a 0x142c3f088770b96))))) (q (q (q (q (w 0x1cac3d68b3d08c6 0x43c2fb81d10f6a 0x2bbc3c44109820e 0xb544d583e109ea) (w 0x76e0bc89a283a3 0x1b3463741e582f6 0x195c350887305a3 0x322a189c67d0e56)) (q (w 0x9c43c6865b0116 0x7c411189e70c66 0x88e39785f70386 0xb5418f80fd0d01) (w 0x88c0bd81db058e 0x1fcc3db87c3039a 0xb42111c72f0a16 0x1a0432d86a5142a))) (q (q (w 0x1cbc285852d0fe6 0xc8c18e82c701fa 0x41c08781090446 0x1cac63a87ac8213) (w 0x9640e1817b15b2 0x73414a8277021e 0x9dc56c41c38212 0xbdc59742238212)) (q (w 0x74433e80fd0642 0x1eb423187e10bf6 0x88c3da87970e56 0xa54083810f0bee) (w 0x70e0e18109052e 0x24f20e8c349141d 0x1e341f080ab16c6 0x1edc3e182d503a2)))) (q (q (q (w 0x249c42787e10bf6 0x7a45d4817a83a3 0x243c31980fd0642 0x744340822385ee) (w 0xa5c0e1872f17d2 0x43c2fb8109052a 0x2bbc5714109820e 0x1a1416a89ab09ea)) (q (w 0xb1c0e681e48387 0x3f418f832318e2 0x27ca0e8c7330a16 0x5ec22d8b4b0846) (w 0xc840e681e90946 0xa5c55982f701fa 0x17ec0e181d1052a 0x2cf43f088770b96))) (q (q (w 0x1f043dd84630e66 0x41c08487b30f92 0x28fa083c10f0bee 0x43c08380ff092a) (w 0x92c24a89468213 0x30ac0d7815d0602 0x4240e1c31f0646 0x1772084c10f020e)) (q (w 0x46c18041d19822 0xc7411b8947023a 0x16fc21a849503a2 0xb5418941e5967a) (w 0x14b407f81e50cfa 0x43c083850b0fe6 0x70c08341098212 0x3fc4ff41c3821e)))))))) (q (q (q (q (q (q (q (w 0x4260e1810903cb 0x2dd447a88e50601 0x5ec6178495063e 0x41c0878109092a) (w 0x12545c6817a8213 0x224a084c1070212 0xaec08441c387ba 0x9dc56c872a846f)) (q (w 0x135c37b8c7a8577 0x241c220843f09aa 0x65c3f085fb128a 0x1d6c3ca867d1662) (w 0x1bfa168cad90d96 0x15f440d82ad12b6 0xc6e468833c8627 0xb4415d43458756))) (q (q (w 0x42414b829504ee 0x3fc4fe42bb821e 0x2c1c10385fe85a3 0xd143c683e10156) (w 0x1a0416a850b0a5a 0x2d4415d879f0e5e 0x8de0878107046e 0x8dc3e18ad90f69)) (q (w 0x2e12084c10904ee 0x1fac5984237823a 0xbcc2ee81ed1042 0x3f418f832305ee) (w 0x319215dc10f0212 0x177215dc2bb04ee 0xc8c646836b85e6 0xe1e08780fd063e)))) (q (q (q (w 0xa5414b822317d1 0x88e08482bb070e 0x1a7c3c385d308bd 0xfac1f9833d0832) (w 0xe3c230840307ba 0x213c2538a6102de 0x142c49388771346 0xc7c1638435167a)) (q (w 0x2ef45fe8323039a 0xc8c1798a0302f6 0xaee0bd80fd063e 0x1de4598890f1801) (w 0xa5413b817b15b2 0x29e21c3c495052e 0x243c3f085d900be 0xa5c1c3877d17d2))) (q (q (w 0x2d4408482bb052a 0x41c111849502f6 0x12540bd8b8d021e 0xdac1914109820e) (w 0x5ea087cc71063e 0x42408384951722 0x42661786dc820f 0x462111c0530d4d)) (q (w 0x26454c8ad50312 0x2b245618c570136 0x124c11584971876 0x6261d583d28233) (w 0xaee16a80a70559 0x198c34d83e1112d 0x5ea1b5c6910d46 0x10b41e14387985e))))) (q (q (q (q (w 0x30d41a48269097e 0x41c24b83868693 0x2c141e08430872f 0x11bc08f813f02ce) (w 0x59e18f8323035e 0xb1c0b38a7b0dc9 0xc7c1708323035e 0x41c249840f072e)) (q (w 0x108e0fe81668783 0xb84191885902cd 0x108c3704167863e 0xb8420781670782) (w 0xc8c0d781070926 0x2e520b3c397063e 0x39434141db83b6 0x76c28543c18cba))) (q (q (w 0x124c0bd8c3f177a 0x7340b38c2b0252 0x41c18f8323058e 0x305c6134167872e) (w 0xa5413b83971642 0x24aa0edc167052e 0x198c231888505aa 0x1aac34886a30d4e)) (q (w 0x7dc5d644238d4a 0x10e6425839c8853 0x19421c809b0065 0xc8440981b50246) (w 0xa5c14a80338852 0xe5c503842302f6 0x124c0ed817b02ce 0xdac3524167820e)))) (q (q (q (w 0x6bc63c830083b7 0xd22180c31f0646 0xcc0ed43498756 0x2e340bd8297052a) (w 0x5ec1808349140e 0x41c0b384930232 0xce0838497072e 0x4665448c871451)) (q (w 0xc8c17980d31855 0xbcc5d640d3863e 0x2eb20b3c90f063e 0x243c08c8167052a) (w 0x5ec1cb8b2114f6 0xce08384970066 0xc7c4a382e114e1 0x9dc14a8c26820f))) (q (q (w 0x249c2f1810702cf 0x123408488170fd2 0x101c60141078066 0x178c26584b310de) (w 0xaec35341db924e 0x1f4c0ed86830e62 0x14b44468947040e 0x273a0edc17b0a16)) (q (w 0x70c4be42bb852a 0x1a5c35386ab05aa 0xc0634886630d3e 0x76e0ed82771211) (w 0x1a0c3988c0d0f71 0x76e0bd81db0693 0xe8416381c30805 0x5ec1a481db125a)))))) (q (q (q (q (q (w 0x1234180850b0a5a 0x2e2c08381090066 0x41c0bd80330602 0x59c06941c38212) (w 0x123401985eb102e 0x4240e1810702f6 0x321c55940d38066 0x41e40b87e918da)) (q (w 0x43a0b3c48d0b6d 0x41c0b385eb156a 0x34c37e8a4d102e 0x34e019848f0066) (w 0xb540bc80491279 0x198c35586a30d36 0xeac4a141078d22 0x37c43d8614821f))) (q (q (w 0x2cd461c8bc100a2 0x142c295852d17c6 0x41e0838c670c1e 0xc8c53581b71025) (w 0x41c49682010742 0xe1c40b810f02f6 0xcc647848d0bee 0x81c54c410781a6)) (q (w 0x59e285852d12b2 0xeac4f288710d15 0x2c5408c81671836 0x41c2f582bb1456) (w 0x17dc0bd8387102e 0xcc069848d191e 0xcc2488033091e 0x34e14b82368067)))) (q (q (q (w 0x2d8459482691459 0x2bf408d8991090a 0x210c5618afb145e 0x2bcc50c410785ce) (w 0xcc17388430632 0x2a8414b8c1e8233 0x41c596811914ca 0x31ca083c03305ce)) (q (w 0xc841be831f052e 0x41e01982e7020e 0x41a041c3330105 0x2f3a083c0331866) (w 0x22bc2408c1f052a 0x20c0c9411985ce 0x17dc15f84c70082 0x464246822b15ea))) (q (q (w 0x20e01982e7020e 0xb9c57e81c510e9 0x28bc5b08ace820f 0x41c5328aa1052e) (w 0x20c24a82e71086 0x254c60f41078066 0x17dc49a81c9030a 0x41c24a822b15ea)) (q (w 0xcc17380830922 0xc6407f81d08107 0x3f45df8a28820f 0x2a8414b8a7f0116) (w 0x2cb40718107063a 0xcc041817b0932 0x17642f688ac820f 0x2cc455987e1086a))))) (q (q (q (q (w 0x73413b829717d2 0x41c1908b33063e 0x41e0198499165a 0x2fb208cc5dd0645) (w 0xbd41c38119052e 0xcc24c8b2d020e 0x29a2083c08302f6 0xd0c4a3411987d2)) (q (w 0x4661d5811882cf 0x2b5420e868b0981 0x312a0e1c9930a02 0x281c0fe8b1b00be) (w 0x2ccc083832311ea 0x7460bd80330212 0x247433180f10c2d 0x29c2f841db98ce))) (q (q (w 0x28ac5f38a29188a 0x8de0bd8a0703ee 0xbf40d481270739 0x6a61fa85050806) (w 0x19045f380e51451 0x6a411b81db03ee 0x2ccc19081c3083e 0x4240e882970932)) (q (w 0x41e0198083020e 0xa5c08382f917d9 0x5ec0848b3303a2 0x14c31041078066) (w 0x18f402986128353 0x288c0948a9c8387 0x141a0e8ca85162a 0x73453084610802)))) (q (q (q (w 0x2a0c0e882f5153e 0x233443b82770992 0x20942d58ad90fd6 0xcc24a80d3086a) (w 0x20c08380ff1906 0xaee62986a8846f 0x1a6a11bc0ff046e 0x1f8c17ec049163e)) (q (w 0x130452b8207058e 0x1fac13b84c91506 0x320c15d8a0115b2 0x17dc04182370232) (w 0x3f40198107092a 0x9dc4a2423781fe 0x2094466843503a2 0x81c58f87e283a3))) (q (q (w 0x283c51482c705f6 0x9dc264831f0982 0x7445998ad90fd6 0x29f45988a2b1566) (w 0x20c11b8b331076 0xcc08384950bee 0x2ccc41d8be883a3 0x2fa2069c0d303ca)) (q (w 0x1df4168883b14fa 0x17dc0e880d316f2 0x20c0198107092a 0x2ccc42d8bec8107) (w 0xcc0bd8109102e 0x20e04184910106 0xf4a069cc290d45 0x30f41e1410787d2))))))) (q (q (q (q (q (q (w 0xf541e9842d0086 0x7461d583e90232 0x14120f2c2f916a9 0xbec20183210812) (w 0x7945f6423787ea 0x2ccc0bd8b2114f6 0x20c24b80330212 0xc061148b0285a3)) (q (w 0x1f721a1c22d1605 0x72448c4349851e 0x28f45638a99097a 0xdae5a8822b0b06) (w 0xdf611588df11d9 0x2d440888ac701ad 0x9d404286f081af 0x4e451d84bc870f))) (q (q (w 0xbac17780c31756 0x8ac0c68af5058a 0x108e4ed82c4872f 0xb0415f82290219) (w 0x1c8c2a187728853 0x11be1f783d488d3 0x1d1439e8ab90e75 0x45400f8bdc898b)) (q (w 0x141e1f7868489a7 0x2482116c22d0761 0xcba1d8c05f1846 0x1b4435145478766) (w 0x161c2fc45678d32 0x2694214456f8fc2 0x310c45887bc8853 0x25522d0c7b50f8e)))) (q (q (q (w 0x1b644f745b7810a 0x177612789c88ba7 0x2aea2f5c081154d 0x17e639d85f1880e) (w 0xab22ffc0991675 0x163c2c0830d0b2a 0x1a6c1fe87728b1f 0x3f411b40dd81ba)) (q (w 0x16565638af8846f 0x141441b80d10189 0x233c26f8a451316 0x283c4818871067a) (w 0x3400383ab13ce 0x1906006833c8c13 0x257c366ca0710b9 0x31407d80d10b5a))) (q (q (w 0xdec1bb840307ae 0x20d432087df1316 0x1b662fb860907d2 0x1b7634f83fd0eed) (w 0xd2635283490c79 0x1e0c23181d90bb5 0xff43bd877d1496 0xff43bc43498692)) (q (w 0x10e450345db8d42 0x1b741a480e30806 0xd2454788c68693 0x1b961ce8a068693) (w 0x176c435809b0691 0x3b4327434990ba 0xf9c54d83488dfb 0x2436c86dd0c82))))) (q (q (q (q (w 0xd262fb86090136 0x12644af82b50b59 0x1f7c4c5837707ae 0x18241f488350c82) (w 0x2b2a1a4c3490bee 0x1b662848ae111a6 0x1a9c351888513f5 0x1dfc52589fa8dff)) (q (w 0x21f437f83fd0ef6 0x9dc36c88c10bda 0x50c4af8273040e 0x176c435809b0932) (w 0x1a941fe877c8db3 0x18241a486d88dff 0xf9c54743498bee 0x1ee236cc6dd0c82))) (q (q (w 0x139c5de84cb02f2 0x17143ed81c10b42 0xc442c3858b0abe 0xd441bb84ab039a) (w 0x281a2d0c39b0a12 0x16841eb80c501f6 0x341f3897d01c6 0x1b64463828f0dba)) (q (w 0xf9c589899f10d6 0x4a41a486dd0c82 0x1824378813d0892 0x217404d80090bee) (w 0x29ac2418c448b43 0x2d1a18cc319052e 0x26c561831903f2 0x198c16e89a083f3)))) (q (q (q (w 0x178218cc6a70d56 0x1dfc3c1867505ba 0x2fc18c83fd0ef6 0x12ac230837707ae) (w 0x87c14f816b02ca 0x142413a8273040e 0xa3c1f3899f0736 0xc664358b13118e)) (q (w 0x6bc0d880bf01b5 0x7ec04484ab0202 0x9c4016821f0906 0x28d20d7c09b0012) (w 0x6bc46a829f0326 0x7e418c813d0892 0x17dc30480070b42 0x25f4071839b0bb6))) (q (q (w 0x26c320800d07ce 0xd2424883490dba 0x123c2258272835f 0xd1c1d5840f0862) (w 0x26c0d7814712ca 0x23444388640835f 0x252c36641b18756 0x1b743208a0d018a)) (q (w 0x1b7432040c5835e 0x7ee23e840c83f3 0xa5414b82b9188a 0xc6619d827304ea) (w 0x9c401682b903f5 0x7ea016c33b0136 0xa5462241fb8316 0xcec18c813d005a)))))) (q (q (q (q (q (w 0x6c41ab81fb141a 0x201a18cc1af0136 0xae413b840d08c2 0xd26284827504e6) (w 0x5bc27485ef0381 0xb46228277146a 0x7641a48129027a 0x10d40fd8319118e)) (q (w 0x176c37f886b10ba 0x7e419d8a0d06ae 0x6bc0d88509018a 0x12340d784950136) (w 0x3740d78493035e 0x16141fe86c2805b 0x21c447f833c818b 0x46408741af8756))) (q (q (w 0x31400981af017a 0xeac016822d1206 0x1aac1fe8782821f 0x6be24a8a088233) (w 0x43c19a831b0bed 0x1bba0d8c3ab10e2 0x6c406e41f99776 0x7ee01680c48363)) (q (w 0x7ec18cc09913c1 0x138a0fdc0dd005a 0x10d428486010fb6 0xcf44c587de8677) (w 0xd261f48835077e 0x122409081b7188d 0xd221cdc3e90fbe 0x11260d881fb0026)))) (q (q (q (w 0x440318a9f0201 0xe1c09c81c70972 0xfa4201802d0ba6 0xdec1eb80c3017a) (w 0x1f7c1ac84850706 0xcbc1f488350736 0x6c40fd802d0892 0x71e19d8968817b)) (q (w 0xefc19e835907a5 0xff43bf433b8026 0x14bc43784070737 0x118c25085d90b8a) (w 0xff43bd44498a12 0xe6c353444b8d46 0x21f41d181308737 0x12841a885d907a6))) (q (q (w 0x142421a84cb0892 0x11261cd844b08c6 0x11f636e833b03f5 0x120e43584cb110d) (w 0xb423e832f0746 0xe6c05e81190dfe 0x11f62ed844b0362 0x21ac0e3c4cb038d)) (q (w 0x6c41cd847d07ba 0x1bfc05e81190896 0xcec2e940bd8bb6 0xb44b583d3092a) (w 0x2f40d886dd06b6 0x80c03140bd83f6 0x1b7446780bc80c7 0x2f606e81fb0026))))) (q (q (q (q (w 0x4840db84dd11f5 0xf5a0d8c3e90fbe 0x27bc0dbc3590186 0x4c36e833b067a) (w 0x12440168319018a 0x37405e8a51021e 0x43e61788c6817b 0x4c36e88cf0179)) (q (w 0xb406e8319018a 0xd0c0e88c5e817b 0x31404c80c10102 0xeac1ea83d30086) (w 0x229a0e8c0bd005a 0x7ee0db80c5075a 0x2f424b8c2f10b9 0x4fc00842038806))) (q (q (w 0xeac1c380c51546 0x262c24289cb077e 0x2f427f88fb06ee 0x1b74417833d03f6) (w 0x20640e84011805a 0x13541cd85570756 0x10fc00881190996 0x13a45e684c90882)) (q (w 0x17143ed887709ce 0x161c2c5858d0abe 0x231c0ec828f0622 0x100c0718b130406) (w 0x108401682590a12 0x217443586ff078a 0x2f4249844b092e 0x4c00b80c48023)))) (q (q (q (w 0x1c8c1fe869083a3 0xb40e888ce8407 0x4606e80110dba 0x46008848f0179) (w 0xc6631383fd0c2d 0x2f424b86e510b9 0xb40e886dd0022 0xb6401833c8023)) (q (w 0x4434783fd0e11 0x2f600681d08023 0x2174087c605021d 0x139c2fa8591092e) (w 0x38c28481190996 0x444358b130506 0x161c08741d18dfe 0x440bc88910afa))) (q (q (w 0x2ca2087c6ff01c6 0x18a19dc2e70b5a 0x10cc21881410056 0x231c08081d9100e) (w 0x7ec05f81930676 0x21740878203036e 0xf5c1de80a3092e 0x11841bb898b0706)) (q (w 0x1bfc0e881b10fbe 0x1424225840f091e 0x2f419e84030736 0x21ac58982830dba) (w 0x2172031c4930022 0x115c248841502e6 0x7ec1a8801b08a2 0xe8c195820307a6)))))))))) (q (q (q (q (w 0x4c41058213042a 0x171443e812d13f6 0x132c27385ed0b76 0xcf4284899f0232) (w 0x2c4c14186dd017a 0x112c203801110d6 0xcda087c5db0736 0xd2c1c283b50eea)) (q (w 0x11240e384830dc6 0x1b7405e833d06c2 0x16ec213894f004e 0x2c4c14188c10bda) (w 0x112c20384350022 0x105c4c141418736 0x128409883890696 0xf0c23083a308a2))) (q (q (w 0x50408c83490fbe 0x253c213833f004e 0x16ec2e2887d10ee 0x10d446085ed0be6) (w 0x112c203810f0dfe 0xcf41b0839b0a12 0x2c4c14186dd017a 0x18c2ed801110d6)) (q (w 0x3fc0498a78821f 0x1f7409788c704c6 0x15e443b849510ba 0x1bfc46085f50be6) (w 0x18c2ed810f091a 0x100c0718b130506 0x18e43580110a12 0x1f7c1d188d70231)))) (w 0xcc41bd828307a6 0x142419e886b1626 0x2f4008839b0dba 0x21f)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(8,778294),(10,1026919682631073939),(12,657604719695413264),(22,9335142497765948006594),(23,1035943375365660822),(25,1135013221251416158),(31,544755279439118145865691332752),(34,15906463915),(35,66498483964537087903039633),(36,85768014356507),(37,53199082463666751790989448),(49,1089992070801260639),(65,1035934029449265246),(67,10183021592041931055122),(94,1597535),(98,80273610948703),(105,128652524994639),(107,76171292595615206279823494),(110,1785951),(131,139102919475402),(132,12953436321),(133,873790146729820294),(134,873792345753075846),(135,8929215044003994263602),(136,124804368777350),(137,911232676960712175905661231149),(138,14905419600110310195234),(139,873791246241448070),(140,16912449631),(147,107214464712872),(149,2089335797133173826439968242941962),(150,13208413748962376736809),(154,10846928735012546469894),(155,747804643539490373091471999016),(164,1035923583082487942),(165,6826115059173484216454),(179,8486331036855090684078),(185,2170465435547780508135207559380998),(189,11677712430),(191,163425616307353245215308726278),(192,2150183021712667094620374800023562),(193,747805852612901954708832616486),(195,4929100957977402469016370397888576),(196,133605428519114),(201,1053937981860438154),(202,1053944578930204810),(212,837748700830187551),(215,1925166),(225,9664323608),(234,13577348635934796931113),(237,10470162465),(242,1139516820207960209),(252,981880385942798367),(257,12483027002),(260,2028404386284037923462673126735878),(264,16443482301),(268,11289668611578937106450),(269,282280554095039643588122443794),(270,11289920815357093109778),(272,9298212923639857995875),(273,133048558018577),(278,1094498968963309715),(280,837769598330101906),(281,1089973376620331187),(282,1089971177462849682),(283,139103925969053),(328,16308879406),(329,2028399433919380983149711151349784),(332,12886417590),(334,12416630957),(340,7505387856700126030729720984199195),(349,1179768),(360,106115154051166),(364,123617277192009961460531234),(382,119857236893723),(384,102816686727315),(393,68626344792006845190309010120823250970),(396,9664454672),(397,1058471271456194754),(407,126457931284614),(408,15302533323),(418,1094503917369909442),(426,262466865186225991416331452422),(430,73148720008353628869181578),(431,128656552321162),(434,1630361895557636173),(437,1135040709310996655),(441,990912328639324365),(446,73450729886136376067539078),(459,626471110534501579180253347979),(461,16241279071),(462,125358352908433),(463,12765561280205473407007),(468,1522279351851835410),(472,386275981351664053166274764822),(473,133055538421906),(475,921139219441970303187357696050),(477,13872496542763753201720),(480,1089956879381307423),(483,21270183513565901537836806884918157372),(487,1026919682631073959),(488,8154375214670621786268),(492,986403777450582091),(493,120410617364555),(502,1139536064883155138),(508,12765628834750780792858),(509,6862891406993494630427),(516,130307833077937),(517,106113609998385),(518,1090000867967975594),(529,58639802099289691528446086),(532,58639839069354977142194310),(540,125358352547985),(545,76171292807286590339997865),(546,891425031574052344718489354278),(547,16108036326),(549,15704342623),(556,4722789856972772933664),(557,1053944579064004651),(564,539798076901827744230361260054),(566,2535600816102142132265419658395682),(567,1139531116342124698),(568,14905473674646081077292),(569,2515288693821595256373964144181282),(570,13429788193594314162220),(576,1139543762806472877),(577,37783175123059703584383058),(579,1135039063399416012),(580,1080994218401956012),(581,1135037413930541228),(596,10551947470165694996502),(602,1878064824006098994),(606,1094477526137757862),(610,856725237389575764985283870746),(617,2028404384168011874736454016098322),(620,13724936103172250435636),(622,16443654324),(623,16913440948),(629,69955552220664109067963232467118645286),(631,837771247530205330),(633,114852675792886373922201692),(643,1139532216457429020),(645,28992077918),(652,14351864145614343323654),(653,13651153631026661179442),(654,14315123789751604543522),(655,2312442300355490579888528234397714),(656,14942159955973048975366),(657,15089733908562725388294),(658,15089887040847405711394),(659,3449143),(660,38690238422652149052440636),(661,3514655),(662,3547451),(663,13356005721448725102666),(667,3416349),(668,3547421),(669,3383583),(672,911187042852144603715137839207),(673,38689094625413994817773590),(674,14499591230488700059682),(675,8929260079446553149574),(676,14794739135668052885538),(677,411078048925814595148352666896638757109794),(678,11031603344631304355874),(679,869297544769192109),(680,3219763),(684,14647165200672710262850),(686,8929021365024385925136),(687,3383599),(688,3481903),(689,3547439),(690,2271877479334687806636249575604240),(691,8633652737832016035870),(693,3186995),(694,14942313105852063088706),(695,626464155521392693809531781152),(696,18943527388892315203066625550404968466),(697,2580791),(698,37783211921949165929889821),(699,1292563883072208918),(700,3547447),(701,1135033558256984169),(702,3383611),(703,3416379),(705,1859759),(706,80273610948638),(711,8681324441756734285428465414176794),(712,3547457),(713,1035908187906162790),(714,9298253512116429840519),(715,1089951383434608754),(716,1080944184179867760),(717,702641815480746012),(718,15052993570294320398402),(719,123616834470152191827386402),(721,1099011914909311159),(722,3481935),(725,28455207006),(726,9335142488417951441051),(728,3514715),(730,80273610948728),(731,116010826260627),(732,923341288442667156),(733,3383655),(734,127007687098503),(735,3481959),(738,3383659),(739,3416427),(741,3481963),(747,1053922586415644778),(749,15435874399),(750,139102986346675),(751,4612194984016132948048),(753,3416435),(754,3449203),(757,133605830647955),(760,109412029908202684592807978),(763,15705358563),(764,896326621125189899971633610794),(766,1139540462862344379),(767,8966144560946687983763),(770,96718234826095207838384153),(771,7158178974346951868550),(773,2454431560583041301546289728946210),(774,132506453680322),(775,28723642462),(776,106114683740217),(781,1053937981860438171),(790,810742502202146832),(819,7627097171416228316220263823319101),(820,4612194984015461744688),(837,1026919683100868776),(838,1139544860908806301),(854,7674696811761380884625),(855,783706608773414958),(857,819735405792378934),(859,837749804301860922),(861,106113676853264),(863,316944992291134308760793899037),(865,80273610948686),(867,981864992377716826),(868,1139544862318362829),(870,11678122079),(872,4722848418613416312911),(874,96718788228419618752167965),(878,1876063),(880,1135006073687965820),(883,12886327360),(886,9335151511563211866289),(890,4612109392529710120989),(891,2535600817311215543840439949131810),(894,42885315829791),(895,16107044959),(937,539769061058762446553242501160),(940,65893393987040003142942866),(997,269902967976462551764787347462),(998,196819561537603),(1000,21542994014),(1002,2629919),(1003,4722789856972772868128),(1005,3449209),(1006,36574175471409690399072288),(1007,139104463192284),(1008,27717009502),(1009,4722789854223926706202),(1011,38689869460746878073749542),(1012,1085473625619144864),(1013,544999334170386526),(1014,9335151511563212128460),(1015,4612109392530448449568),(1016,38690090848697360352673840),(1017,3547423),(1018,11142297321521979711530),(1019,11806425149669892284448),(1020,4722789852024635015190),(1021,8855139778499468304443),(1022,12765709898993713274909),(1023,8965991420966902775942),(1024,11437526296992653131814),(1026,125359158337730),(1028,282270278373146871828672757766),(1029,9335151508261589835914),(1030,995401079087382592),(1031,8412706209939120717978),(1032,7084400972808057208860),(1033,9298010295746184970396),(1034,851266649557827614),(1035,1085473625350676640),(1037,3383643),(1038,232760536037143348928926007322),(1039,3121499),(1041,4722789871818260496410),(1042,28186771550),(1043,139103523545282),(1044,1139531664957218976),(1045,1139536612692541596),(1046,107214867234971),(1047,14765744323),(1048,4464634519132641361952),(1049,777500098112323837167787278395),(1050,16980418780),(1052,869290946961080477),(1053,1139516820342284448),(1054,3416445),(1055,14315123807345938333762),(1056,1139531115268407450),(1057,16980418748),(1058,133606032556210),(1059,1139516821147631770),(1060,846779546229497995),(1061,1597590),(1062,18136064257745605194104854),(1063,3416411),(1064,138547123134494),(1065,12885958781),(1066,12885958686),(1067,12885958769),(1069,1139543209829310624),(1070,11677720622),(1071,1134992872366907451),(1072,307042983687456028022492430370),(1073,8486340029205837258813),(1074,8929061886975671803965),(1075,9298212941231439749181),(1076,13208413754460270542886),(1077,983135),(1078,1053905541636317214),(1079,1089999759597133854),(1080,16309330130),(1083,3481969),(1084,103366642786331),(1087,102816753819802),(1088,108203325476538538166509615),(1089,2028404384168011861222355525255174),(1090,138546317778974),(1092,1053947873034969143),(1093,12885368887),(1095,36574175430877293685628960),(1097,4612231017210527318076),(1098,13208332681418425950255),(1100,14020592919508079771708),(1101,96718529974000387191210001),(1102,13872528070709923864632),(1103,96718788498638895130804256),(1104,864757652734271518),(1105,107215269077047),(1106,9335079442422691348674),(1108,11585073225236054728730),(1109,109411771653779054783848495),(1113,38689574254271261716135983),(1114,93698170950993854387904562),(1115,14698438810),(1116,1896150141888307256),(1117,1134973634403524686),(1118,1139544860908855483),(1119,1080943079768596527),(1121,14020088508102268911676),(1122,16241279023),(1123,12885680192),(1124,133605361270938),(1125,13577366650333239574576),(1126,3449191),(1127,125359158419650),(1130,12886417581),(1132,8634112159971199967296),(1133,1914089222441615402),(1134,1035929630799093894),(1136,8486326530506415587462),(1137,106115020226720),(1139,101717040857265),(1140,869298094390804640),(1142,1094477526070509718),(1143,100617260679225),(1144,1094477526070542490),(1145,869297544030929050),(1146,106115221528736),(1147,139104060407869),(1148,13691797673),(1149,139104597270716),(1150,819750799357165599),(1151,120410617782426),(1152,851278746333962378),(1153,1094498968359362743),(1154,120960037953681),(1155,576527280542302264),(1156,563016481593081912),(1157,869297544366366874),(1158,2596457946922180315549132560752669),(1160,8634067138824709439682),(1161,11806479192865420607517),(1162,104576695564619044209549341),(1163,104576031414278396255133725),(1164,134702725243050),(1167,277331515939561726010775109666),(1168,4722789838828884672534),(1169,8929070911221921120426),(1170,8966176068551893532811),(1171,27918336094),(1172,25569525854),(1174,1085473625686147217),(1175,4722929496601989464156),(1176,9298262521514439360686),(1177,896342341883292443312474710090),(1179,15975443353523779272733),(1180,4464535439940503601184),(1181,38690238400127003955519517),(1182,4722789854223926640666),(1183,132505916383377),(1184,1049444827861950624),(1185,138554774405330),(1186,576527279736995896),(1187,8486331036855090659496),(1188,4722911475605470371865),(1189,13758603409),(1190,247605539200129040543652315146),(1191,13208413754460270772294),(1192,824256049930616982),(1195,69290938346567771454956415572857290778),(1198,810742502201614383),(1199,100617260753031),(1200,869298093920854161),(1201,1085473625417711761),(1203,297137347494716228791800496162),(1206,1139516821147566234),(1207,16913440957),(1208,1089975025887764626),(1209,8929066404872709161106),(1210,9335115471767922434203),(1211,846779546028187787),(1212,1058449279075721355),(1213,15200693613226860347424),(1214,1085492869287395488),(1215,70729097265498520244568235),(1216,4722888963654916227154),(1218,8966176069101918019757),(1219,139104597278893),(1220,86441664338046867269173273),(1221,130306826453197),(1222,14094483479),(1223,1094478076094898330),(1226,1139543762404147394),(1227,13288783955),(1228,52174511276858908223245567086349860904),(1229,851282596369686674),(1230,1094477525197996179),(1231,1139543762806735053),(1235,12214345785),(1236,8154384218563153469494),(1237,114852675792881974466011165),(1238,100059182391327),(1239,100060860170287),(1241,11806479223652350337056),(1242,114859759342597481028821024),(1243,117269494144196338226946082),(1244,122407096840658888262115334),(1245,125359158214813),(1246,96718788228419618550841369),(1247,122105197422654854925770786),(1248,102816485294234),(1249,819734302320672799),(1250,7121262966551994310710),(1251,100065222246431),(1254,1094478076094660755),(1256,7121294492848293650486),(1257,103366643761299),(1258,13651113095330338922551),(1259,1103514961828012178),(1260,6899906535768877908119),(1261,873796744135131270),(1262,8966135548799832473746),(1263,114852675792886373519163437),(1265,96218677297201),(1266,133605831172274),(1268,3367548648892260790728930442054176270729756678),(1269,8966135553747634798738),(1270,8929066404873044705419),(1273,4722789847626051567654),(1274,11437499272096421175334),(1275,1139531665762648237),(1277,13651113095330943262770),(1279,16107307120),(1282,9664323631),(1283,1179695),(1284,1425454),(1287,134156727894235),(1288,15368577071),(1289,102265051004955),(1290,1080966175620202523),(1291,13577366650333306880080),(1292,1425552),(1293,864753256096997423),(1294,4612109392530448465962),(1295,105558418391087),(1296,12885426223),(1297,1089970077414260850),(1298,8412584591307564245127),(1299,564559297937638673671957897362),(1300,98967590600734),(1303,1139543762470928564),(1304,864790096045736000),(1305,1135040711928258738),(1306,102816753819818),(1307,1099011912359174291),(1308,76473487157030168680571050),(1309,101716571013289),(1310,1099011912761753775),(1312,115460466196614),(1313,1094501163355758726),(1314,1053962723422060682),(1315,111225640025577860217970735),(1316,73146948904731627220058258),(1317,1135040155125456974),(1319,79170139185176),(1320,1974499),(1321,8486321992267675230262),(1322,842274847292006575),(1323,9335151511563211866284),(1324,7121289991998317871264),(1325,1053911039865626654),(1326,6973711534709368283305),(1327,788223404620783751),(1328,13577348635934797389872),(1329,1053963273782313164),(1330,1139516821147680944),(1331,1139540463399223484),(1333,1085497266528452776),(1334,1139544862318485692),(1335,981843547941068830),(1337,990912328639144093),(1338,13355929156955920621615),(1339,11326751249810657181730),(1341,869295344739156113),(1342,869295345141883040),(1344,9298212923638247186507),(1345,1139516820946280621),(1347,96768768655403),(1348,869298643206905886),(1349,16174948399),(1350,58639839069350577686372486),(1351,120960037953583),(1352,8412701692593316274330),(1353,100067236249654),(1354,1080994218401956011),(1355,869297544634957997),(1356,1135040711928217778),(1357,73146875099735434166681735),(1358,13208386729564038815782),(1364,14462490573459618586630),(1365,1099011915244781735),(1366,1089997561312190569),(1367,1053968764226060393),(1369,98967590600824),(1373,13355924648408021327914),(1374,37783211917454912755327005),(1375,103366643605651),(1376,8633923006042299809964),(1378,1139540462795235515),(1379,9298253512116429856951),(1381,916151800327122249307646722098),(1382,1000293334364073782189368819741),(1383,56826413437437686773571754),(1386,124806650757288),(1387,8412557571359201657000),(1388,4722911480553876996152),(1389,8412526040113757872262),(1391,1089950282312196177),(1392,9298249016208954138736),(1394,819723859510845494),(1395,1878064824006230066),(1396,113643749955257346237980728),(1397,6715403041492127555638),(1398,990912328102273181),(1402,1094478076094898346),(1403,842270998262898835),(1404,1094477526137757831),(1405,76473487395749536770457772),(1406,76473487395749536770457777),(1407,1080943078694838302),(1408,2028374673607142817089751238328326),(1411,4929066279031579845472555744329754),(1413,15503015966),(1414,11437499272096421175318),(1415,1139513522210095258),(1416,133605361016971),(1417,778264),(1418,1053941280395296874),(1419,1026919682631098536),(1420,13577312602188029632529),(1421,98967590600782),(1422,1035927975088218151),(1423,981870484633411611),(1425,3039519),(1426,8486484121854260568154),(1427,837748700830187567),(1428,1139516821147631786),(1429,8485749997727039873047),(1432,1035926881885814886),(1433,1139516820879220896),(1435,1035927977906790439),(1436,623995230677485407797310316718),(1437,1094500068474699926),(1438,233104854622302),(1439,86441664356074460052430873),(1440,1139544311555645621),(1441,96718788444595699669393440),(1442,96718788228420168440864793),(1444,16107184193),(1446,869298093920878737),(1447,106115489980561),(1448,16913424579),(1449,124806113878154),(1451,37783101309054662545375249),(1452,1914089222441812010),(1453,117570471193471488694116358),(1457,517286689427102108695301729244003095109658),(1459,106115490054301),(1461,117570471175457090184601610),(1462,37783101250491923128770592),(1463,76171292771261092124311712),(1464,128452980529038364334481425),(1465,14942159963120948469778),(1467,139104060121269),(1468,1139544311555612853),(1469,13429788193594314154028),(1470,4169387534761486311456),(1471,33067857343278268256500813882572209388418291269666),(1472,103916131229862),(1473,2028404388097315963414624241704978),(1475,101167352037399),(1476,76169411027718040785748122),(1477,138546786983967),(1478,16912449583),(1479,8053448735),(1481,85765061337116),(1483,1080943082922696735),(1484,1134986279256449055),(1485,1089950282311917599),(1486,133050571571231),(1487,122407096840666035289055259),(1488,79172890648607),(1489,5301985304),(1490,12214255663),(1491,131948911910943),(1493,68916815309192502525001883),(1495,131948912173103),(1496,55010847582322600221868062),(1497,8053710895),(1498,9298239962829606625341),(1499,8855419025868774957083),(1500,13466420430076284846086),(1502,12482723887),(1503,460560847443916279875576782870),(1505,102258474082335),(1506,102266259095610),(1507,6604510890821396422682),(1508,981870485908709403),(1509,309513422935706200340051525663),(1510,206716776947813),(1512,119857237680263),(1513,986391133134307406),(1514,1134992876057927741),(1515,6863008500583537827867),(1517,1094478076094881946),(1519,851283145185796126),(1520,940910601039015798629649203260),(1522,100060793151545),(1524,1080962878159519856),(1525,1026919682966642856),(1527,108203104088588605979025455),(1528,16107044911),(1529,132504104607791),(1530,1139543762806513837),(1531,128649974636591),(1532,15704342575),(1533,126450682945583),(1535,119852807872559),(1538,931003453725894969261518831672),(1539,931003453578122858288237723704),(1540,9335151511563211907253),(1541,1094498966950027442),(1544,1080963428250927248),(1545,138548129792079),(1546,6862891436128740794384),(1547,869297544030847121),(1549,981883686357368922),(1550,76472970675220451356410024),(1552,15368314911),(1554,1135039063197065294),(1558,105557411618847),(1559,12953329711),(1560,126450682683423),(1563,9298140900131283918875),(1568,623994928667391397285973442616),(1569,9298212957725321977899),(1572,134156727894211),(1576,79172890910751),(1577,9664659487),(1578,38690238436166247341867100),(1580,38690238337057364363157530),(1581,940906973449409311594649436220),(1582,896339318646545811890508259356),(1584,9297861642867312123931),(1589,131951865233441),(1590,869298644482064504),(1591,86441664356061265778647062),(1598,131957100691503),(1600,15502917678),(1604,16174006318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576199,get4 s2576199 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576199 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2822098c3731221 0x2dc42f94141892e 0xa0c24b84e710ba 0x21ac58985db0996) (w 0xe8c00885090906 0x112c1c7839b0dfe 0x4c41ce83190c1a 0x6c605e80630dba)) (q (w 0x1b740d8802d0231 0x1b320d8c0bd00c6 0x84c2068203031e 0x43c198839d06f6) (w 0x441cd86dd067a 0x18e0d88063017a 0x43e00882831625 0x16f2031c06301b9))) (q (q (w 0x20413080c50116 0x139c26484c3040e 0x17342e485790fb6 0x4458982830a12) (w 0x14bc24786fe8023 0xf4c02183510022 0x17dc03183ab07aa 0x21ac08c8943080a)) (q (w 0x4603183ab0896 0x80c42e817908ad 0x17142fe8583080a 0x24042f688c713ca) (w 0xb1c06884e71062 0x1414071810f0992 0x4c44c5840309fe 0x1424225886b14c6)))) (q (q (q (w 0x10c1a88011105e 0x18c1d583d507a6 0xeac438831a8023 0x3740088063105e) (w 0x2f436e833c8023 0x4606e801107ce 0x1cd4031c2dd1185 0x2f6336872d0e5e)) (q (w 0xc8c190829d1025 0x1e7c3b2833c818b 0xccc00b89dc81bb 0x15cc454410f866a) (w 0x3cc3364119961a 0x443f041318c8e 0x6de44587028363 0x71e289850d0f85))) (q (q (w 0x1ef43c183f90f25 0x7ee630879283a3 0x161c0e885110619 0xabc2c0857d0b62) (w 0xa7662d878a8407 0x243218cc0111761 0x1cec3a684630a1e 0x1d1c337873d0e8a)) (q (w 0x143c3e0431b8022 0x3a430a43318a1a 0x14c314433781de 0x1a6a19dc0110a86) (w 0xcec23443438ace 0x2d41e4433b8022 0xe8c36843498022 0xdce008860e86b3))))) (q (q (q (q (w 0x2d8a1c2c40b1185 0x161c2c4881b107a 0xa3c5e48203113e 0x14443c0864f1376) (w 0x1ddc3b9873b059e 0x441ee877b0f06 0xe1e00887ee8407 0x19d21c4c7d1113d)) (q (w 0x1cec4dd864f01e6 0x12440e439b8eee 0x1a4a1dec01106a6 0xf4e337864901ca) (w 0x31621fec0ed0c75 0x19d45e481790a1a 0x443bd87830f02 0x2ac16a881c8817))) (q (q (w 0x2524335440f8022 0x105600886850c76 0x24ea207c353081d 0xcc43c6867708c6) (w 0xa9c46144318022 0x16c42fd845507f2 0x2cf430787e10b96 0xd4c00884630a1e)) (q (w 0x1cf4167829c8893 0xe161c288ca8897 0x2c1a22ac0ed0e71 0xef2234c011178e) (w 0xef61678bf702f2 0x112634084490cfd 0x32021e3c011078d 0x2ac23443bd877a)))) (q (q (q (w 0x124234447d85aa 0x106454c4469859e 0x1f42774483824a 0x230c40f83f88973) (w 0x142652d86a489df 0x80a2abc1c70f91 0xef418d42038736 0x124c10183dd091e)) (q (w 0x123c22542038022 0x3cc4898589107a 0x194439e8677051e 0xf7424982030f22) (w 0xf1c247879e8407 0x124c1d182cf0f36 0x1e1c3bb88710e82 0x214c1ee82031376))) (q (q (w 0x214c23e866e8407 0xe6e07483fc8637 0xc6e42984690635 0x19dc14780f30711) (w 0xc6c3c886510e7a 0xc6e008885307ba 0x2b643cd848d0f3d 0x19541d1828f0da2)) (q (w 0x21c43d387410f2e 0xc6c4dd87870eee 0x441ee88530406 0xcc423e84488407) (w 0x123c218431b891e 0x124c205831b0f16 0x4424b817b07ba 0x8c616882308637)))))) (q (q (q (q (q (w 0x1e9c24183af0a1a 0xe26008812510e2 0x1e0433a850d08f9 0x11ac62e43bd8ee6) (w 0x1234305817b0cfe 0x1a0426b84d50922 0x17b4141843509ce 0x18ec33584150b8e)) (q (w 0x1a1433e86650ce2 0xb4423e89270fc2 0x103c3dd43fd8022 0x1244246845b0d0a) (w 0xa841fe83310a1a 0x11ac3c543bd877a 0x10ec3c68753091a 0x2b6426b84d5087a))) (q (q (w 0xa0c4d584f709d2 0x1f84385883d0bda 0x143416a82d1124e 0x1e4432886770f12) (w 0xcf418d8361077a 0xf7410183891376 0x2db2101c0110542 0x118c455431b8022)) (q (w 0xef61a9852e8713 0x161c2c588b90625 0x145414780f3061a 0x1a1c3c983dd10be) (w 0x2dba189c01103f6 0xac420282c7040e 0x5ec6218457055e 0x1ef40fd82a10922)))) (q (q (q (w 0x71c49342b18022 0x213c29685cb0562 0x7441a985b30b5e 0x1f243c987830f7a) (w 0x1c6a0fdc01103f6 0x1f0c1688ad90506 0x124c24687b5038e 0x1984189874d03f6)) (q (w 0xf7420089bb0f92 0x7ee00882030f56 0x80e2fb83591285 0xac639d85150f01) (w 0xc4e42b8b490e8d 0x440db87f90e05 0x442bb80e087fb 0x5e4163881c8817))) (q (q (w 0x1e6c28080ab06a6 0x10743c387770cf6 0xebc11844158022 0x21c43d385130982) (w 0x209c06e81250832 0x1df206ec01107e2 0x1eda118c7810a26 0x1e32218c7bb0a26)) (q (w 0x1a92224c7910a26 0xcf2225c6a90a26 0x3761f880dd083e 0x11a63d985130f5d) (w 0x209a23ec0930815 0x159e0fd82a11056 0x1ddc43883590f35 0x7ec1fa856686b3))))) (q (q (q (q (w 0x15ce3fd87468acf 0x5ec413841f0829 0x440fd83dd0922 0xa8406e81fb07ea) (w 0x37220ac1fb0ace 0x159c1508415091a 0xb3415640dd83f6 0xc7c29e87390afe)) (q (w 0x22c134864d18de 0x166c27e884b0802 0x34009833907ee 0x1a5c05a8207002e) (w 0x2d420fdc0110eaa 0x131c25f81fb07ea 0x37419a8333021e 0x443eb40dd8542))) (q (q (w 0x1f2428a874c83f7 0x8ac498441590a6 0x1b443d645678b46 0x26a412f8b1d025e) (w 0x1d122bbc3dd134e 0x81c2bb873b0da2 0x15e41e480a3057e 0xf74493850b109e)) (q (w 0x1a4a2bbc011058e 0x1cec3a2866f0d7e 0x123c101457d8022 0xf74391872d0407) (w 0xe6c1864581882a 0x16442be8343134e 0xa442b385770a16 0x17dc4a184910746)))) (q (q (q (w 0xf741fb8581091e 0x15de008841501ba 0x250c2c0c4050779 0xf1c2fd83a30b8a) (w 0x1c7439782dd017a 0x1c8c39687350cda 0x269c22c40bd882a 0x14a43a243c78022)) (q (w 0x10541e3874d0e8e 0x223c5ea43c78022 0x11660088bb51352 0x10541ee83c70afa) (w 0x244c4ab8588878f 0x196c3528bb7051e 0x14a600887c10d02 0x2f8427c805f0a11))) (q (q (w 0x7641878589107a 0x2a427745298a52 0x1d1c3a2866f0d26 0x2e3420a85290e76) (w 0x64c46a830089df 0xafc5e88041021a 0x8ac27782c715ea 0x125c14883f7078e)) (q (w 0x15dc1ee80dd017a 0x18f40798662817b 0x2f41cdc3d30736 0x19d4368867e817b) (w 0x213c1e480a9078f 0xf260088343124e 0xf221b5c36b0acd 0xf262fb89430746))))))) (q (q (q (q (q (q (w 0x2f61ee8415017a 0x1b442e384c91265 0xf4e1a9892718aa 0x13be2858281126d) (w 0x14c0e680650c41 0xb7439186910fae 0x4c4008871d0cda 0x1cd41fb83790702)) (q (w 0x105420080dd0e3a 0x11644d3830c8263 0x1d0c0db8ad88703 0x16441c0874b0e8e) (w 0xe0600884150a16 0x23c41df8bd111c1 0x159c498845d0986 0xa4424683810456))) (q (q (w 0x124c1fb8131092a 0x1c2a05ec39b017a 0x123c2fb836b09de 0x3743928793082a) (w 0x2f439e86770f22 0x3cc32841318022 0x1cf433b813106d7 0x24a414e4131817a)) (q (w 0xb7420a83dd0262 0x2f439e87930cee 0xdac5be41318022 0x12343c684950522) (w 0x19dc39e82dd0262 0x2f600880bd0f26 0x4c61d18581097d 0xf1a1b5c01107a5)))) (q (q (q (w 0xd0c493884f0ffa 0x250425543818022 0x30bc5f983c794d6 0xa441fb837906fe) (w 0x155a1bcc0bd0922 0xdac34c43318662 0x193a1b5c6a30d4a 0x19fa1e9c67501ca)) (q (w 0xf4c1de865901ca 0x171c1b583b118d6 0x1aaa1b5c011124e 0x1e0c34387bd122e) (w 0x10b44c6836a8763 0xe041d18943080a 0xcc4493884f0762 0xf7424b82910022))) (q (q (w 0xf741bc83310792 0x10fc1c985de86d7 0x75414e82df0ea6 0x17642fd84d709aa) (w 0x118c3f08c5506c2 0x125c3c6829107ee 0x1e2c33b83dd091e 0x443c987910a1a)) (q (w 0x18a41638b4e83ab 0x177c2fd8395053a 0x1e3424c84350fc2 0x14340ea878906f2) (w 0x1dcc3c987910f16 0x4405e83dd06d6 0x1fcc4c4864683ab 0x1c0434880a90a16))))) (q (q (q (q (w 0x4419880330cda 0x1bc26a8570853b 0x241c131843b047e 0xa0c0978945116a) (w 0x1d8c32d87af0e2a 0x142c2bc87c10f3a 0xa0c56c42df8022 0x1e0432787790e12)) (q (w 0x2b3427c436b8022 0x135c26a86f70ada 0x1b2c33e843f0882 0x2b644a289070eb6) (w 0x1f842f68bcd0bf6 0x220432b43798022 0xe543f843818506 0xe040fe87110c3e))) (q (q (w 0x2094466840515aa 0x13021c0c011039a 0xb841c0845f0566 0xc8c18f88f50422) (w 0xdac1ee837904ee 0xb7e24a84ad05be 0x1c641b5c0a91311 0x4432f86850d52)) (q (w 0x1aac1b5871a86f3 0xde416f86870cc2 0x37428587f3185e 0xdfc24a829106c2) (w 0xcc401983f706ea 0x123406e829d0022 0xce0ea8493017a 0x1dcc24a8bff0521)))) (q (q (q (w 0x1cf2019c1d50066 0x26ea05ec7930a22 0x105401981d586b2 0x3745e2429d87ba) (w 0x10f40d28a7685bf 0x139449784f7043a 0x130454c84c90472 0x2004131820700de)) (q (w 0x4bc41e85ed0a4e 0x249c3f088250502 0x124437785670e16 0x1e1425683dd0f22) (w 0x1cf439287930d8a 0xa7400880bd0f12 0x2f606e848f0bee 0x1cd4399850d0405))) (q (q (w 0x3741ee87230e5a 0x28cc124829a8407 0x3f4190831f03fe 0x123c2fb821d9672) (w 0x2f4248820305ca 0x124410e42038066 0x1c94172848f0bee 0xcc05e80dd0406)) (q (w 0x2ec05b86c2817b 0x8763c389ba8407 0xcc19883dd03a9 0x2f6019821d017a) (w 0x2f20eac18d0219 0x4416f821d892a 0xb7e24680bc853b 0xca1b5c28109d5)))))) (q (q (q (q (q (w 0xb945b343759376 0xdac12f874104ee 0x4bc10388250a4e 0x1bcc3d38483086a) (w 0xdd43cf87970e1e 0x87414e80bd0926 0x4416f83310066 0x8ac24189ba817b)) (q (w 0xce14e8033017a 0x2f60978b2b0d41 0x1c5210ec4951789 0xca14ec7af025e) (w 0xb7e06e8729104e 0xd621bac777104d 0x1e1c3d387410a2a 0xe06008882486b3))) (q (q (w 0x209a1d8c207098d 0xd6601983dd06b2 0x24e21e4c05f10a9 0x10d41b543d38022) (w 0x445d7817a86d7 0x2fec097836a87ef 0x2ecc14087f70b16 0x440bd831307ee)) (q (w 0x124c246849506ea 0xdd450f803306b2 0xcc1ac849502f6 0x5ec1ba89af0022) (w 0x440198359092a 0x19ec074869e82f7 0x198c07a861686d7 0xdac41340f5866e)))) (q (q (q (w 0x1d04413436b8066 0xfd4019817b06d6 0x1bb454b417b8066 0x209a1b5c2e714ae) (w 0x5ec1bac2e71086 0x2ca20bdc03305be 0x208a202c2e70eb2 0x270c34744158022)) (q (w 0x10ee53786a2885b 0x11062d1841f104d 0xcc2208419104d 0x263c0208af48833) (w 0x37410e83588083 0x1f545a1421d8022 0x1cec34c877d01c2 0x106410e43598022))) (q (q (w 0xdd416f417b82f6 0x241a019c03302f6 0x228c28a817b8022 0x5c48186b30e72) (w 0x12fc264800d0026 0x8763b683350666 0x13f410e840111d1 0x2d445a08903097e)) (q (w 0xcc19a83330e42 0x292c3c0403381ba 0x257c04c810c81bb 0x44070409984ea) (w 0x87600883ca81c3 0xe3216fc0110799 0x4437a43758022 0xf2e0088908871b))))) (q (q (q (q (w 0x142a1e6c0110ff1 0x4449344198022 0x116600885aa8883 0x22d2241c0111241) (w 0x4450e44c38022 0x13be00885de89d7 0x2602285c0110fcd 0x443f545298022)) (q (w 0x159e00889888aaf 0x224a2b8c011125d 0x443f145778022 0x1606008881c8afb) (w 0x2d5a2c5c011167d 0x4459e458d8022 0x16860088b628b37 0x19a22d5c0111165))) (q (q (w 0x444ab45bd8022 0x172600889f28b8b 0x2f2a2e6c0111279 0x4444745d38022) (w 0x177e0088b7c8bb7 0x2b622f0c0111881 0x4462a45ef8022 0x18060088c888beb)) (q (w 0x2efa304c0111289 0x44168460f8022 0x131600884c485a3 0x150a041c0110105) (w 0x442b745438022 0x1dfc07f8b9a8023 0xf04353456f8d4e 0x185646286fa8783)))) (q (q (q (w 0xcd462446278922 0x19a661784028c83 0x12aa338c0ab0b01 0x122e08d81650916) (w 0x1d4433bc05f0d2d 0x1b1641688b68d7f 0xfee07084a907f5 0x1a9a254cc2f0c01)) (q (w 0x2d0c0a046cd973a 0x30c4ec81ca8da3 0x78c31a46d9831a 0x1b8e0a881c08dbb) (w 0x152a372c15b12cd 0x1b4070454b8dc6 0xcf2036c08d013e 0x1da43d186e39296))) (q (q (w 0x18d407586a68ddf 0xf061e0865d0dde 0x161a377c1b10bf5 0x145400846f18362) (w 0xf461e8840c8023 0x2912206c22915ed 0x42a28ac0c100fe 0x9cc13881430452)) (q (w 0x1bd6265874c8de7 0x204237bc0551411 0x1eea37dc0b50152 0x2ee423a46ff880e) (w 0x1d4e51a89228e83 0x5f60be81750e81 0x6da158c3c90561 0xac450441b7934e)))))))) (q (q (q (q (q (q (q (w 0x17c0d742b18922 0xac615883128793 0x62189ca8b0c01 0x25ea00cc013002e) (w 0x1bc418647418362 0x12cc2f283808eb3 0x129c0d885d88f0b 0x1e5e5f2873a8f0f)) (q (w 0x120a3cdc50f0f05 0xf842e247ab81da 0x1eb62bc84188b8b 0x27da377c6ef09e9) (w 0x3a433a47cf85de 0x1f4616382ed061a 0x11023e9c1d90e81 0x2a42b344b5896a))) (q (q (w 0x1f5e17289608fab 0x11623ecc2c70aed 0xfcc02347e191b6 0x1f8e17282c0808f) (w 0x1bba3f2c5cb08b1 0x8d2377c4630a1e 0x145c3e947e7810a 0x4bc3d6825e8fa7)) (q (w 0x8f4037851e8f5b 0x15e4186825f04c6 0x10640f081dd0b22 0x8f428f47eb8e82) (w 0x1fbe482833c8a3f 0x199e26484610ccd 0x1fc617589190a01 0x11123fcc1b10bd9)))) (q (q (q (w 0xa0c0bd425b84b6 0x21fc23b861a888b 0x1f8223bcb77146a 0x1bc4489461b86a6) (w 0x29446058ac08de3 0x1f861138121091a 0xb7a3fdc8510d51 0x3fc216480386a6)) (q (w 0x201e07181fa885b 0x220a408c94f0e85 0xabc01c801f02ea 0x204e220857f0906) (w 0x1c64289889d0e21 0xe4c1c8859c9033 0xeb41d582348723 0xc7c0b28bea903b))) (q (q (w 0xb342e6481f8642 0x91444148218156 0x27c0ab801d0342 0x76050831100da) (w 0x1b52036c4cb0ae1 0xe8c520409f81d2 0xe0420385e5096e 0x2a0c24a82b10f6e)) (q (w 0x81c1338ad70f7e 0x4e43cf82bd15ea 0x2860a181450f5e 0x295c2cc82550601) (w 0x63c0c28b17031a 0x50c09c879f0142 0xbac1778be88143 0x9c2050c1390142))))) (q (q (q (q (w 0x1e7c56b8be904a2 0x9dc37841578272 0xad435280e904e2 0x1d1c15880a10f86) (w 0x55c176868105c6 0x9c41038aca8343 0x17942c8830d04ee 0x91616383810832)) (q (w 0x99e34080e90d49 0x6844788495048a 0x6ac17682b10e8e 0x2840a2815705c6) (w 0x50c3b2842882af 0xcfc4cb41a182ae 0xf84198850b082a 0x1e3424a86810f6e))) (q (q (w 0x2042cc80c30176 0x28c3e187af0252 0x5143df81430342 0x516050815715ea) (w 0x91605b80bb0b31 0x7ac3a383370719 0x1a0456781cd03d2 0x6140a242e3830a)) (q (w 0x2843e182e304e2 0x68412286a502ae 0x2b842ba41458286 0x31ac3a38a370f82) (w 0x1f0c13b829504aa 0x1e341f086f30d02 0x2fa442485990182 0x1e7c3b2814515ae)))) (q (q (q (w 0x55c05087c30272 0x50c0d082450d02 0xc2a0a2c2730143 0xb443a382b113c6) (w 0xb1c13b81b10b0e 0x686173833082af 0x2840abc1570562 0x151a14ac145031a)) (q (w 0x1d9424b84290186 0x284007800711da 0x16b40834295852a 0x6b4479835f17a2) (w 0x12545f480fd090a 0xb9c14b8321145e 0x23b4168833114ca 0x8a451382950b32))) (q (q (w 0x1d943cf80a1043e 0xe042f28aca820f 0xd9c430429595fa 0x2b5c52e8afa852f) (w 0x2b2c0a2821f0f3e 0x41c15883810bca 0x2844768495092e 0xa540e54145840e)) (q (w 0x2b2c0a2818505de 0x125c24a83810bca 0x87c10380a111da 0x1a92083c1070562) (w 0x41c13a414581da 0x7418640a18142 0x72c0c68098803b 0x284134826b0eca)))))) (q (q (q (q (q (w 0x28d2083cbe902ca 0x26451a42e3831a 0x9ac3b2810705c6 0xaf2083c0a104d2) (w 0x9a4083818502ae 0x9bc083c0a104d6 0x1d1c074848282af 0x2fa2134c6a50562)) (q (w 0x1a0413482e10a9e 0x55c09c8143048a 0x41c04582c50146 0x68404141578142) (w 0x29140e686d88107 0x9a40748bb703f6 0x2b2c1d182f10d02 0x1a941c085e5096e))) (q (q (w 0x101c16380a10116 0x1efc24a87b70f5e 0x125c04187470562 0x55c11582b5040e) (w 0x72c51382688107 0x1e7c3b289770d02 0x55e16080a3057a 0x72c51282b10529)) (q (w 0x125c24a815713b6 0x2bd4103821f04da 0x1d942068083057a 0x20e050808b0f3e) (w 0x724137809b13b5 0x2843b28083031a 0xac42204083820e 0x41e3f284568143)))) (q (q (q (w 0x55e15887410d25 0x6863c680b50e5d 0x702134c21107a9 0xa0c31b41c183b2) (w 0x11443af426b8c26 0x1f1214ac329065a 0x88c3bf42e38a1a 0xcde04985428447)) (q (w 0x1aba19fc4070f09 0xe36361849700be 0x1a9435585090945 0x20c5d386f8882b) (w 0x12161f887ce8853 0x1a922a7c6fb0e79 0x6441e844298852 0x1d1c5da830e87a3))) (q (q (w 0x16b650d877c8ae3 0x1a844378ae70141 0x81c2be46af8d4e 0x1b9236cc08b04e2) (w 0x21fc58b434f869e 0x7c419146e582be 0xd3425046f181fe 0x144c55946f98696)) (q (w 0x2ccc0f2878597d2 0x1f3e19880ff14f6 0xb423cdc79b0ef9 0x14345d047e58462) (w 0x20963fd8b991047 0x2e643fd80ff1045 0x1b82411c0ff0ff6 0x20c6559882b8a1a))))) (q (q (q (q (w 0x2c6a171c2e30f8d 0x42440b885b1666 0x14343c041098fca 0x4243c182d1106f) (w 0x1b6636c84828213 0x4263f284910211 0x1f960f982011431 0x2e5a424c3e9018d)) (q (w 0x31b2428cba10a26 0x251a415c2e11056 0x214e115811b11aa 0x5ac54c84fb0955) (w 0x110a42ac4c102ca 0x59c0b184ab09f6 0x2b0458d8855097a 0x1f84246810910a6))) (q (q (w 0x18342608491091e 0x1d443bb822b14a2 0x10340d58abe82c7 0x110e37e869882cf) (w 0x38458889b90ee5 0x22c360874f0d32 0x1b9456a88448dfb 0x57c11588f10356)) (q (w 0xccc481425184a2 0x240a372c10d0222 0x103403f816716a6 0x9444c7407f801e) (w 0x59e115827104ea 0x17ac2c1842f06f9 0x2403f827502ce 0x234327407f8456)))) (q (q (q (w 0x1434c80e901c2 0x7040c180390ab6 0x161c33a853b0abe 0x2b54185819705da) (w 0x2bd451a81d9058e 0x1d3c360877d0e76 0x17dc00d844d08ba 0x160c2178a0911ba)) (q (w 0x58c15081090562 0x9c40af82770252 0x59c051822b04ea 0x65e22f8498800b) (w 0x107c00582ef0b29 0x9c40af84c104aa 0x1262128c22b04ea 0x51c0058251130a))) (q (q (w 0x95420f827502be 0x51e11582710982 0x19d4128cabd0d31 0xbbc3b9873b0f06) (w 0x2b6c02080bb0186 0x58c08481470216 0x9d40af816700fe 0x132448183a30666)) (q (w 0x142608255083e 0x1e0a0a3c22b04e2 0x19d4177877304a2 0x2bd456d820317a6) (w 0x51c0e481430e76 0xe8c264841f04aa 0x57c00289030982 0x42413a827102ce))))))) (q (q (q (q (q (q (w 0x9dc57c40058456 0x161c3b987d117a6 0x38429e853b0b8a 0x19d43c1869901d2) (w 0x28c16382b10e76 0xbbc11582ed1712 0x51e04581090242 0x190451e8aab0291)) (q (w 0x52608e82571702 0xac42c183591411 0x13ec1cb819682bf 0xe6c0af84c1083e) (w 0x42405d80430606 0x58c0a382c70116 0xadc051822b0292 0x57e03f86c3000a))) (q (q (w 0x1b94492818d0931 0x58c03f815f11e2 0x1bf42aa813682bf 0x16c05188f102de) (w 0x3b429d855f01c2 0x9dc185864f0b0e 0x7640a6813f097a 0x1cec58d86990d86)) (q (w 0x108424b8a090efa 0xac412c814902be 0x22c03f822b0212 0x58c0028147058e) (w 0x193a09bc0050136 0xac439d86990f56 0x263c051808b0212 0x1d22002c005026e)))) (q (q (q (w 0xac43a28743067e 0x4fe0908a38826f 0x188a0a3ca950912 0x3d4337869301ce) (w 0x3d625482b081cf 0xac20a4c4910fc1 0x144444f415f8f9e 0x11e07d804682c7)) (q (w 0x14520b3c3e1081d 0xb9c4154197801e 0x9464218a668407 0x6020b5c16b0915) (w 0x48423b4181820a 0x51e0a3848684af 0x1b4213ac50f0be9 0xac42b843038a2e))) (q (q (w 0xcfe15883fc8617 0xf420bec10502f9 0x71c2f0435992f2 0x80e10182b0838f) (w 0x1b21cbc5130bdd 0x10c4602406d8a1a 0xb61ff802c87a3 0x20221fec8a10d1d)) (q (w 0x277a1ffc0370042 0x144c31942d385a6 0x20d44be440d8c6e 0x124437b440f905e) (w 0x10be35d8109083f 0x10be217844b05a1 0x117631c850d0c6d 0x187416884910819))))) (q (q (q (q (w 0x3fc217805f00a6 0x1804206442f8212 0x117c248815e88bf 0x42402f80531412) (w 0x238c0da8a2888bf 0xe84100892d00ca 0x196217815f14f6 0x15422e8b330c59)) (q (w 0x117c03281090c02 0x11720afc42f102e 0x4240af885b083e 0x57e22f8065085e) (w 0x282453e883b0f09 0x103419880551666 0x42422f806502be 0x14c5144065885e))) (q (q (w 0x19416841098c5a 0x1ccc286873480cb 0xb9c4218c1c82bf 0x1a142898680836b) (w 0x1cbc289873285a3 0x10be09c8a08883f 0x74222ec0ff12c5 0x1cca0e8c6ab186e)) (q (w 0x1c8a22fc647051e 0x11de34c8773016a 0x131a243c0b51005 0x2542117c3af045e) (w 0x174c3c1415d82ba 0x122e02f8bbd0ee6 0x1e4a19bc3370c9d 0xff435444a99502)))) (q (q (q (w 0x1a8457486a889f7 0x191228ac7f90a23 0x1c8a2aac6570f5a 0xa040b14337866e) (w 0x1dcc19b87088ab7 0x78c30b43378d32 0x15c6349855f8d4a 0x165641a86c90679)) (q (w 0x722e2c2411599 0x6640c0401d806e 0x18f414786a88ba7 0x17be57c837c8bc3) (w 0x7be0f581ef1451 0x17d617382f10735 0xcf230ec0bf1521 0x1a7c15f8079008e))) (q (q (w 0x38c5a6839b016e 0xf743f740478d2e 0x1a8c220883d1186 0x1fec35586970d3e) (w 0xb1c24884950d4a 0x22c21c80668c83 0x9fc1c0852704c6 0x4a409c81610d1e)) (q (w 0x2f7c17481ef0d3e 0x18f432082b10d26 0x1a8c543861a8273 0x187428486990d36) (w 0x58634b869f0922 0x58221cc61b0d35 0xba40f784950272 0x1aac32082b10736)))))) (q (q (q (q (q (w 0x1a9209cc0e30bea 0xe841418161872e 0xac0a180670d1e 0x10e434c402b81c6) (w 0x12440b7861d0a12 0x1aa43fd802b0396 0x1a7c07180470b0a 0x1a84351863d0d2e)) (q (w 0xae355813912ee 0x5ea023c3970d51 0x1a3426486a9051e 0x2d34158869307ea) (w 0x4e431e80e30056 0x11c350402b892e 0x87c347827f092e 0x1a4c0fa86a50c7a))) (q (q (w 0x11e01581ef03e2 0xac02381c50579 0xe6a015c4950272 0x38c09c802b169a) (w 0x1a4c16e85768057 0x4c41a1404780ca 0x110426485c70d32 0x123c352850f04ea)) (q (w 0x1a6c1ee8b0b0926 0x1a5c41386ab119e 0x221413a40678d3e 0x19c35383dd0d46) (w 0x1a5c41386ab0d4a 0x19e24784930d3e 0x1f9435487d90641 0x209c35583dd0802)))) (q (q (q (w 0x4c634f86970d4e 0x198c349839b0ae9 0x4c428a86a48273 0xf7431e82830272) (w 0x1aa403386ab1376 0x1a5c41388850ff6 0x11c34786a70d3e 0x209c35583dd0d52)) (q (w 0x1a7c34b89bb0cc6 0x233c01940478d4e 0x11e023869f0d2e 0xac2033c8510895) (w 0x118c50b4131985e 0x2a4024866c8273 0x19ec33988268093 0x216c20641ef87ea))) (q (q (w 0x12439241e583ca 0xb3439d4049963e 0x5e42e641f58cea 0xd0e264855684eb) (w 0x15fc58686111151 0x10e629f85270a7a 0x145603282fb11d1 0x1c2a030c0611431)) (q (w 0x3fc102453f97ae 0x11642e58450840b 0xac439e874506a6 0x145607e85148aeb) (w 0x18464c3812109b9 0x11ec0c5835906b9 0x18441f482ef090a 0xbbc0908a2e86b3))))) (q (q (q (q (w 0x2b3c136802e86bb 0xecc15e84990396 0xd740d981ad13a6 0xbbc30883e906b2) (w 0xd663a888268367 0x19dc375435d8246 0x6cc24b835d104e 0xbbc24086110246)) (q (w 0x14141fa88488367 0x1044c7807f035a 0x10617781b315ea 0xa3c33580650cdd) (w 0x110c39d41ad8506 0xbbe0048a428367 0x207a0d6c1ad0c75 0xd7615f82c1044e))) (q (q (w 0xd8e1b1836d08a1 0x5460ad8151084d 0xece39684070e55 0x1fd2221ca530e25) (w 0xb845ed447b82f2 0x187607786128c23 0x19f2320c4630f69 0x1442336c7b505ba)) (q (w 0x3b43544677910a 0x2454d467b8cbe 0x140c4c382fe8d1b 0x144c0d684e685ff) (w 0x1a1428987f90996 0x1aac27786a489cf 0xebe1d7899a8d3f 0x13e070804f16b5)))) (q (q (q (w 0x3142364c2f115e9 0x72c51d868b03d6 0x7ae12486a90f4e 0x1e040f588d50329) (w 0x26c4af827311da 0x7ae03280070286 0x1e04139c4870f21 0x55410d89e500ee)) (q (w 0xc340ba82070476 0x161c15782ad061e 0x14f429d857f109e 0xac412c87c50f4a) (w 0x19435485f70e96 0xeac139421b8f76 0x163c19785b10746 0x1e0402f8a0903d6))) (q (q (w 0x194354874b0562 0x86c070808b0f76 0x204a0f5c6a9095a 0x1d64106821702aa) (w 0x7ac3e2857d03f6 0xac43d2876b0db6 0x1eec03286a90e96 0x1e043718c5083d7)) (q (w 0x1e9c3b682cd0d0a 0x250a10dc0650e96 0x1a143c883ab08de 0x9ce05180a7016a) (w 0x9cc0f5821b0d51 0x100a0f5c6a90bee 0x1d2210dc3f5073a 0x9ce07e80fb0dba))))))))) (q (q (q (q (q (q (q (q (w 0x11be19181690095 0x2bb2104c05b0411 0xa2c3a0458f87de 0x1c416f428b83a6) (w 0xdcc2d880af0906 0x1b4624a8614815f 0x14121b6c36d08e5 0x144c3e24473808a)) (q (w 0x1a9c24884830f7e 0x185404583c10146 0x1d244f181fa8dbb 0x19413682c70562) (w 0x6344f682c50582 0x9b61e086dd0c2a 0x165c03d87690845 0x211c171442384da))) (q (q (w 0x5340f346dd8562 0x288c231846b03f6 0x242c17487c70e92 0x2a42b4868305e2) (w 0x14c070805d1372 0x18540dc87670dae 0x1a9c1b9852b058e 0x1dfc0cb878f0c36)) (q (w 0x1b443dc808b0782 0x2a34211818502de 0x165c03d86dd0c2a 0x65e3b4826d13b6) (w 0x79e3b383ff01c1 0x3fc3eb8c170095 0xc1430a86350aba 0x65c00380290446)))) (q (q (q (w 0x202c1278afa8053 0x124415f82c1030a 0x1d6414787c48447 0x185432e8223058e) (w 0x22c24180a3000e 0xa415887490d4e 0x65e1e086d1032e 0x1f140e3828f0cb9)) (q (w 0x65c24884970447 0xa630a80290e92 0x24620cbc4970c29 0x9cc10d426d831e) (w 0x4fa1ffc7690f46 0x2bea09fc1850082 0x1bca211ca571232 0x2bea2aec6150ed2))) (q (q (w 0x108c0c6855d04aa 0x108e24d8a570c2a 0x1fac04981e704c1 0x1a9c09f84230e2e) (w 0x219416682d70052 0x18d41ff865d0d06 0xdcc0f185270a56 0x1b5c36887410702)) (q (w 0xb1c28b86150f42 0x1bbc12187588053 0x1f120f3c59f05b2 0x94216bc3c107a6) (w 0x288c2de87c705ea 0x7cc0f681e90f7e 0x73420482d70e92 0xe3c3dc86150ed2))))) (q (q (q (q (w 0x1f141cb87be84a3 0x9dc0cb87b10922 0x1efa1ffc6150646 0x15bc1ff44098922) (w 0x2ab409c425184a2 0x1efa09cc38f032e 0x1e8c402813912fa 0x6c42ec87b90ed2)) (q (w 0x25f209cc2510562 0xb5a1ffc7690f46 0x1efc1ce863503c6 0x4e43e3882707fe) (w 0x9443a487690f46 0x1cc416388788273 0x9fc2c58b45079a 0x1a0c32e80930ace))) (q (q (w 0x6c42c380fb0d4e 0x4e436684190fe6 0x4e612882b10e92 0xe12128c56f0805) (w 0xb1c3a48b4d15be 0x17642fd88c300c6 0x1f1c17186830362 0xf7441384011376)) (q (w 0x1ee430a87690f46 0x944171c6270f7e 0x9fc00e42518272 0x1a9c32e80930ace) (w 0x14cc3f982730d06 0x6c420c82d70b0e 0x100c12882b10e92 0x1e843b386d705c6)))) (q (q (q (w 0x189c3df81390782 0xa43ac401d8da2 0xf043e2865d051e 0x1c5c03282b10e92) (w 0xa630a8409003a 0x65c01482230e91 0x189c00e871700ca 0xa60328a20803b)) (q (w 0xaa209cc4f10965 0xe9425b419786a2 0x174428c8559041e 0x127c23a88610b9e) (w 0xec01181a302b2 0x16fc54e85c9069a 0xd9c22085e308b2 0xdaa107c407020e))) (q (q (w 0x291c504422380ca 0x11840d885d9092a 0x1502128c65f0a26 0x38c2f9840310ee) (w 0x10d428987dd09d2 0x1e1c26a839084e7 0x141433082d90aae 0x194c325863f058e)) (q (w 0xb5e0ec84350a26 0x100c1ce861d0c79 0x164416b830f01c6 0x764139828d0832) (w 0xcf412884951412 0x197c28986550c9a 0x946324864f0066 0x12544828a4f0521)))))) (q (q (q (q (q (w 0xcf41a2803304a2 0x195c32786550c9a 0x1984265855684a3 0x193432a801d132a) (w 0x94632b82510cbe 0x124c128848d0cb5 0x125c5d1864284a3 0x17d428142738c9e)) (q (w 0xa460bd80110992 0xb5e00e83ab1065 0x184a16cc0550c85 0x59c02a863b0dc6) (w 0x193c326865502f2 0x70a0b3c2510cb2 0xb542bb41c3920a 0xc3e26586ee85c7))) (q (q (w 0x167c01989050c91 0x184c2ce8a61141e 0x176412184c909aa 0x18242ab83950726) (w 0x18fc23184ef0362 0xcf41b086530c96 0x193c32c86550c9a 0x10d428982510bee)) (q (w 0xd3613986570cbe 0x12fc260836b075d 0x197c1a180650a06 0x94413985f70cae) (w 0x198432a864d104e 0xbfa1a1c65b069a 0x168c5bc86131296 0x17640db84c91632)))) (q (q (q (w 0x19240d886090aae 0xd3433088270686 0x193c32a864d067a 0x10d428982510bee) (w 0x9cc32b865f0cb6 0x100c2cf880685ff 0xb42ce82c70c92 0x209c2428a57117a)) (q (w 0x13344a786610682 0x233412184c90996 0x18fc1c086090aae 0xcf41b086530c96) (w 0x144c32786550c9a 0x101c32f865b086a 0x9cc32b82ff003a 0x114a1a1c2510cb2))) (q (q (w 0x1674292846702ea 0x13342e5894f0682 0x1164466824302a2 0x191c1c086090aae) (w 0xbfc00e84070686 0x18fc32d8513086a 0xcf41b086530c96 0x94432c86550c9a)) (q (w 0x197c13986570c9e 0xd0e413899e85ff 0x182c16783b509ed 0x12cc109820d0526) (w 0x179427182d302a2 0x14a42f685fb119a 0xf2c26581b10702 0x101c1a186610a1a))))) (q (q (q (q (w 0x194c325863f003a 0x195c1b0864d0caa 0x5e4300434d8cbe 0xb4c14082cf1332) (w 0x3f431d436b8a1a 0x19541ee83e312fa 0x2d9c31d43858c9a 0x143427b82c705aa)) (q (w 0x9ec30543938cbe 0x1941c98645070a 0x9dc0ad836b0c92 0x18fc0bd84e305a6) (w 0x12b41b086530c96 0x193419e82ff069a 0x17b420c852d0caa 0x191c28681b10bf6))) (q (q (w 0x9cc32b82510cb2 0x59c30042d38cbe 0xb4c2648a0f0ca2 0x191c1a685f70cc2) (w 0x94432c827305fe 0x59e32a864d067a 0x12ac1388317036d 0x138c2638433077e)) (q (w 0x5ec2f6820704ee 0xb4e16381b10b56 0x13241698a8f0561 0x12442ca85050c86) (w 0x59c413847f12fa 0x196419e8647069a 0x197c13982510bee 0x195432682ff0c1a)))) (q (q (q (w 0x240c1df85ee82cf 0x19240bd89a704ee 0x16542fe84c90562 0x209c23f83430922) (w 0x9cc12885f7067a 0x195432682ff0cbe 0x17c2f042d382ce 0x1984286864302f6)) (q (w 0xc5e24886490cbe 0x226216cc1f305b1 0xb6418e84ab058e 0x138c22e84330c26) (w 0x5ec2f685fb04ee 0x183432783170362 0x143432a864d05fe 0xb6632f82d30cc2))) (q (q (w 0x190c2aa81c3036d 0x13042488033040e 0x132c00e85a3141e 0x198428682d90992) (w 0x17dc17f816705a6 0x197c327825104e6 0x59e3268655067a 0x22aa0e1c4070779)) (q (w 0xb1c2e5850108c2 0xd4c1fc85810b5e 0x279400e425182f2 0x1034029823084e7) (w 0x19447442d38896 0xbfe09082e705b3 0x103a18bc82712f9 0xe84593434387d2))))))) (q (q (q (q (q (q (w 0x107c41387230806 0x2fe40bc87290e42 0x59417f81b4869b 0xc7c1908753044e) (w 0x1941a682e71652 0x1db217fc16f0562 0x20c21a6c7710a1a 0x29621b5c125023e)) (q (w 0xf1c0ff88310406 0xcf4306897d06fe 0xcc43f4834d06d6 0x80e17f816f0562) (w 0xcc420183a11049 0xdae41b8782869b 0x5e417f820302bd 0x143c352415f97f2))) (q (q (w 0x144c38c42038d56 0xbfe15880650e2a 0xac2098c13102bd 0x24c0b3415f97e6) (w 0xe160af833086ff 0xe4e15880ff10a1 0x5943c2805103c9 0x112c1c9831f0492)) (q (w 0x57e1c2815f0562 0xac40f2cc2f0641 0x23e20afc15f070b 0xe4e1ce840307e2) (w 0x80e3cd805f0405 0xac41d2c0ff00cd 0xebc1c98066875f 0x5c04288710d16)))) (q (q (q (w 0xb9c17c899b0466 0x92c15880650406 0x7f4033420382be 0x1fec02f836a877b) (w 0xf061f483d486d7 0x2a2c15884fd0cd1 0x21424785f7097e 0xdac173899b0466)) (q (w 0x92c15880650406 0x28cc00e415f82be 0x5ae0b5834c8407 0x8ce15880ff11c5) (w 0xac407f86ad1061 0x8ce41282330742 0xac407f816b0645 0x5ae11988250742))) (q (q (w 0x5ac15880f50641 0x5ae263801c81eb 0x3d4119c2011049 0x1ddc1ac80f58562) (w 0x2a2c33482b08497 0x10e4070424b8496 0xd661738ac0869b 0xac4032829b0639)) (q (w 0x1c840558250878f 0x1d5433981931652 0x6e415880130ec2 0x94612580f502be) (w 0xe141008a050495 0xbd44ae43858562 0xac407a838505f2 0x94441343858496))))) (q (q (q (q (w 0x46c1ee83e90422 0x3d417d8385023e 0x1aec20140f58562 0xac402f80551516) (w 0x20ba07ac0f50496 0x3d40f2421187d2 0x3d6158838503fe 0xeba0f2c97f1651)) (q (w 0x84440741ff81ea 0x28c055844907d2 0xac448280668497 0xcf408787de84a3) (w 0x20d441482510912 0x3d419882b100ca 0x19c41a9823084a3 0x9441ee83e90892))) (q (q (w 0x10c4098841f03fe 0xac4198823705a2 0x46c1e3413181ea 0xb9c56081e50242) (w 0x7dc03341e58562 0x48408d83c700cf 0x79409882c70562 0x3d419881b902be)) (q (w 0xc7c102831c83ff 0x816158878504aa 0xc82118c3bd0561 0x295c1028231074a) (w 0x79409882c703fe 0x57c0dc82b10662 0x136c60440f581ea 0xbe417a87848263)))) (q (q (q (w 0x2c8c2c5415f8562 0xac411988e283cb 0x7fe15888230662 0x102a102c31d0561) (w 0x24c05a82d101ca 0x140c17f844907ea 0x9dc12a8a6d11f6 0xac417a80f5040a)) (q (w 0x8c6246841e840b 0x28c071847d05fd 0x21fc471825704ee 0x6e4102823114ca) (w 0x112a102c2b101ea 0x144c32d4231891a 0x81432f848d0467 0x3d2102c0f50462))) (q (q (w 0x4944134231891a 0x304409287ef03fe 0x7fc10281b90462 0x144c3b241ff8562) (w 0x7fe11881ff0eda 0x11a2102c49301e9 0x7fc17f812f0926 0xc720ffc23101ea)) (q (w 0xa6c0af878500ce 0x1234158806503fe 0x1234198406781ea 0x197a033c0f500ce) (w 0x9dc08c41ff8466 0xbfc15883230496 0x5dc0b882088233 0x5de28a82b082e3)))))) (q (q (q (q (q (w 0xabc3b587a502e1 0x14f4205857f0506 0x4bc426858b01ca 0x11a40a6844b05fe) (w 0x107c12582c7040a 0xac403288e905ce 0x47c08e817705a2 0x112a033c36b00ce)) (q (w 0xe9417f80670126 0x3d424681ff0562 0x3d624882d280cf 0x19c504832101fe) (w 0x19c300411d8562 0x71448c86ec829b 0x7cc0f68785092a 0x19c504811d03d2))) (q (q (w 0x79422541718562 0x7410984070966 0x10c409882d10992 0x125423482370dda) (w 0x1e140ff82ff092e 0x5c420f81e903da 0x19c504811d03e6 0x19c0d7411d8562)) (q (w 0x7cc0f6815e8263 0xac408e80671412 0x282437880f482e3 0x57a07ac2b100ce) (w 0x4740338a090922 0x12441c982d282bf 0x47419980f5062a 0x19c504815f023e)))) (q (q (q (w 0x12e417740f58562 0xb9c03284c713ba 0x282424b85f7023a 0x5de09882b100ce) (w 0x14f42bf83b10559 0x112c1bf80a701c2 0x47417d82c705a2 0x38c09884970bee)) (q (w 0x282407a81770646 0x1244158817100ce 0xd3207ac0671412 0xb44225837f014e) (w 0x47417d80e3029a 0x3d400e81710562 0x4641bf844a8263 0xb1c098849105a2))) (q (q (w 0x57c08f811d05f6 0x5c415880671412 0xbfa07ac0f5003a 0x107a07ac0f5029a) (w 0x47417380f50922 0x3d615880671412 0x19c50484910661 0x3d620c806781ea)) (q (w 0x466507881d04d1 0x1a1208ec09d1481 0xe8c16f80a90dc6 0x1db43d38c53023a) (w 0x1e443c087bb06a6 0x19c24a83730b62 0xb144ce85830232 0x1c16088f11382))))) (q (q (q (q (w 0x297c62940a98d52 0x3b43ac411998da 0x197c08c874b036e 0xb0403386a9058e) (w 0xb1405487ff11e2 0x19ec0fd40a98eda 0x1d2c0a189e3058e 0x2a44b8806700ca)) (q (w 0xcba08cc2c10012 0x2143b6813193b6 0x1f0208cc1190b6a 0x174354414d8922) (w 0x11440cf83a702fe 0x101c1a98abb096e 0x17942e584950f76 0x1dac3c8838108b2))) (q (q (w 0xd43c081b90542 0x2a43d9801d040e 0x14ba01ac0670232 0x1f240a688c307b2) (w 0x172c25b83a30782 0x6c422c85e50bf6 0x12543dd84070702 0x81c16082c7006a)) (q (w 0x19c054801d0f66 0x3ac32f4035858a 0x1d1a054c6370d52 0x4663a68745061e) (w 0x13ec349855f02ad 0x15cc13381fa829b 0x55e033872f0e8e 0x1a3a0afcb931411)))) (q (q (q (w 0x3b43094171938e 0x3bc31e41778c2e 0x1a0207bc17701ee 0x2abc3db417789ce) (w 0x7fe408874683cb 0x816397894f0e55 0x281c0fb81fd0369 0xeac00e41b5977a)) (q (w 0x826113801c83ef 0x72113c4c10039 0x12b426e4231897e 0x92e03383108467) (w 0x13a211ac4ad0469 0x19c271425180ce 0x95e03384e484ab 0x1292134c4bb0039))) (q (q (w 0x19c25042b180ce 0xb4e03384f885a3 0x13d2177c0670945 0x8ac00e42f580ce) (w 0xbe6033830c8457 0x7217fc067094d 0x240c00e430d9192 0xc564a1801c8623)) (q (w 0x72198c0670799 0x12b43ef434d91da 0x6c603381b086d7 0xe020bdc06702f5) (w 0x19c220438180ce 0xdce0338372870b 0x120a1c9c06708b1 0x19c4de43a580ce)))))))) (q (q (q (q (q (q (q (w 0xeae4f5801c874f 0x142a1d7c4ad13d9 0x273400e43b180ce 0xf1e2568a48877b) (w 0x721e6c0670a51 0x2a6400e43d9958e 0x61e0c3801c87ff 0x72204c4ad0901)) (q (w 0x168c00e440b95f2 0x103e57a801c881b 0x7220cc4bd0039 0x12b4517441f96a2) (w 0x10c62568afa8847 0x15f221cc4ad15f9 0x2cec00e444180ce 0x112e03385a08893))) (q (q (w 0x7ea22cc0670b55 0x2de400e41fb80ce 0x44e033811288bb 0xc62233c0670b91) (w 0x19c2e6431980ce 0x11d6256892288d3 0x71a23ec067180d 0xd1400e41c7895a)) (q (w 0x12062568bf4868b 0x183a241c0670c11 0xdf400e448980ce 0x8b6116801c86fb) (w 0x151a24fc0670a85 0x35c00e44a1895a 0xb6256802c81af 0x72251c5ff0039)))) (q (q (q (w 0xcc00e44a58bd6 0x6260c4801c8067 0x72253c4ad12e1 0x19c19d410f821e) (w 0x37625680dc8677 0x1d0225cc8f10039 0x12b44eb44bb80ce 0x27e033809e897b)) (q (w 0x1b5225fc0671025 0x19c08344c180ce 0x131e4c7801c820f 0x72266c0670c35) (w 0x12b40a341498292 0x16002801c828f 0x4da26dc0670db1 0x19c37c4137895a))) (q (q (w 0x138e372801c89bb 0x25ca20ac0670829 0x12b435744e5895a 0x1fe03f801c89d3) (w 0x7225ac0670969 0x19c410435d86ba 0x13d6033875889df 0x1442279c06709e5)) (q (w 0x19c22244f780ce 0xcde0338336888b 0xa2a117c22f0039 0x1b2400e428b80ce) (w 0x13f6308801c89f3 0x7213ac06704e9 0x12b4346401d83d6 0x1406033867683d7))))) (q (q (q (q (w 0x2ba285c4ad0fcd 0x12b409f40af80ce 0x79e03381e6827f 0xa42107c067041d) (w 0x15cc397406780ce 0x5b6018816c8523 0x12b63a185f90e79 0xef61de81d50581)) (q (w 0x95a286c1b10bf5 0x9fc27a450f8996 0xb5422582ae8a23 0xcc2055c0ab07c2) (w 0x133438442af8426 0xe4c2038b588897 0x14563bc877b0a27 0x172c2668b2508a5))) (q (q (w 0x112c38945178726 0x1a8c4368a748897 0x10d454e45298d42 0xac41a782ee8a5f) (w 0x1d145f787028563 0x1c3c41342ef8e86 0x100418f434f8e0e 0x9dc16382dd0e06)) (q (w 0xd3c38d83cb0aee 0xb7633583dd0e32 0x1c4c28984970e21 0x118448c826d02de) (w 0x9b645e85fd0466 0xf941f1856d0b89 0x56c279830f087e 0x56c248871482b7)))) (q (q (q (w 0x1c14358870d0e26 0x17ec12a84950e36 0x2b941e581b10bda 0xb74335826d0e36) (w 0x269c1e5415b8e32 0x269c008426d8e32 0x1c0c074826d0e36 0xb74335871902b6)) (q (w 0x2414381415b8d1e 0x3c607880f30c3e 0x1c6a1a7c9051525 0x1c0c0db826d0022) (w 0xcf40b380f1069e 0xb7433587070e1e 0x420adc71902b6 0x3c427a434f836e))) (q (q (w 0xc141f88167036e 0x56c380866b059a 0x1c3c19e40f18e36 0x9b407843e58e0e) (w 0xa2423640f187ca 0xf2c17a825507c6 0x1ac416a8ae505c6 0x17b438c866b0e0a)) (q (w 0x9b638081b10bf6 0x1c54136802d0e35 0x56c0b3897d0806 0x56e383870f05ba) (w 0x56c136c42d0e11 0x1c52078c0f10e06 0x7b447e415b861e 0xbcc4e88323138a)))))) (q (q (q (q (q (w 0x9dc0db80fd063e 0x1c6434780f10796 0x3f41a787028513 0x1c641fa802d0806) (w 0x1c1c371861f01d6 0x3c4144871b0e1e 0x1912016c6450d1e 0x3c6347866b01ca)) (q (w 0xa2638787070dc5 0x3ac34740f181e2 0x3c632280f10c3e 0xe9216ac3890281) (w 0xa244e342dd8146 0xfac01942898d1e 0xd3e172835c85c7 0xeda1aec5bf0725))) (q (q (w 0x14942f385c304b6 0x96e13c827d0a92 0x9cc252807d0891 0x25d447f43898756) (w 0xcf418a83e71316 0x8d21d5c27303ee 0xafc06c824d00f2 0x3662f2838080f3)) (q (w 0x1d2a126c28105f1 0x143446143e38232 0x1006231851287cb 0x75c25583a10c59) (w 0x48c08f8125039a 0x7643cf841d0836 0x14402f83988743 0x106e1c782d08733)))) (q (q (q (w 0x94420ec28f0ca9 0x1f6c3d38a31086a 0x47c0918b310702 0xe84300442d824a) (w 0x48c092811f1462 0x28c407686548743 0x494091811f1452 0x3b420e824a81db)) (q (w 0x1644216879f0742 0x47c51887a701ea 0x2822076c123024a 0x28a407684971842) (w 0x3b60918125023e 0x29ca1d0c27709b5 0x28443bb441d87d6 0x26c0f5442d9412))) (q (q (w 0x10fe172832083d7 0x49414d86f10211 0x10b40328123023e 0x20ba076c77701da) (w 0x1c72084c82d07d6 0xd3a08fc72f0fa6 0xc64349412381da 0xa6e07686e2824b)) (q (w 0xfb219ec0ed0679 0x3b400a434f81da 0x2e076800a802b 0x22921f6c0ed12f9) (w 0x3b4513442d81da 0xe76076839c88db 0x1122252c0ed15ad 0x3b45d5444981da))))) (q (q (q (q (w 0x13ce0768b1689b7 0x128a1a2c0ed0689 0x3b43f744a381da 0x14ce076881e8a1b) (w 0x2a421e7c0ed079d 0x3b410d454181da 0xc5e07683168437 0xe222a1c0ed1375)) (q (w 0x3b41d5438981da 0x3b607688ce8757 0x151e34a805f0e9d 0xcac19684cb0799) (w 0x28240bc81068a93 0x1a522aac32d0652 0xd74215455980be 0x1d6c24886e9025e))) (q (q (w 0x15761968327091e 0xa522a3c5470dd1 0x10941ba849d092a 0xe4c46685a50b96) (w 0xcb419483270702 0x1d8c3ad874f0a8e 0x36425b42958aba 0x151c24b829481b3)) (q (w 0x1c7c2ac8004852b 0x1ba414a87050aaa 0xca624b84930ebe 0x17b4128828f0c95) (w 0xc9c4a784350b76 0x1d8c0328737065a 0x1dac14a87050922 0x9462a383290eb6)))) (q (q (q (w 0x13d2194c58307b1 0xcb406c437581c6 0xc5a06cc2510656 0x151410c82cb06ea) (w 0x13843b185530aa2 0x1f344a78153026a 0x8fc466876f0856 0x3641e683810a92)) (q (w 0x1d5c1968325064e 0xcac00180010d7a 0xa5438280650e6e 0x1d6c12885470372) (w 0x125c2a340018ed6 0x22406d40018002 0x5940b480608007 0x186205800b0652))) (q (q (w 0x18405d80b701ad 0x34406a82e905da 0x12ea030c40f09f2 0x2c72044c1e301de) (w 0x177411a40d197f6 0x188c075869281ab 0x193206bc0f70c92 0x218206cc69708aa)) (q (w 0x36e0d181d903a6 0x382077c0f30981 0xdaa079c001173e 0x13241134045808a) (w 0xe8427a40f7840e 0x1df424b83f682a7 0x5a61b8891e82cb 0x166211fc0cf136a))))))) (q (q (q (q (w 0x11c2128c0c10186 0xd9c01d81a70a42 0x33c1698071003e 0x20f407087fd043a) (w 0x162429d881b0a6e 0x69e00083e10b0e 0x1ff410e80710f95 0x17ec11f429587c2)) (q (w 0xa542d9881b0a72 0xda41aa423f87c2 0x33c066821d00d6 0x180c2fd85391036) (w 0x1ae1f0823f05a6 0x33c4da816905a5 0x38429e8537107a 0x17c02d805700d6))) (q (q (w 0x55424a8a09039e 0xf840d389130616 0xc1436987c3176a 0x1e3434086a5089a) (w 0x5541d384be80d7 0x1d1c1488157013e 0x24c2c8871500ca 0x1e7436983a501ea)) (q (w 0x434086a50e5e 0x1d1c14884f4813f 0x55c0dd8468819b 0x23820b4c2910e5e) (w 0x20403d80090372 0x1ee11685831412 0x8340cc815509a5 0x110423480cd02ae)))) (q (w 0x1a943ce86d3074a 0x1d1c13382910e5e 0x19403d80818002 0x2e406080a300d2) (w 0xf7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,66497856865310574325678220),(2,102816619053134),(5,98967590600839),(8,9335043359739870642208),(10,98967590600851),(12,107212048482320),(14,70730646773954423271415840),(20,12281446447),(21,842269347316768798),(22,12214755382),(23,1035943375365660822),(25,14832844914),(26,8486344543255389225080),(31,544755279439118145865691332752),(32,139100771770541),(34,1139531665628291187),(35,1810462),(36,981886983817388059),(37,53199082463666751790989448),(39,7890565457472423925014783756255249),(48,6899906535768206827634),(49,114852565058373786924490781),(50,1581239),(51,9335043396027512528952),(53,5111761502371513314765379165487130),(54,563016481593196636),(60,544750443698991235197847158899),(61,72544035665540590987272304),(63,102816619323506),(64,594269254159215454343223525394),(65,1080966727188471920),(67,10183021592041931055122),(68,508942495779119121),(76,58639654561377445085495434),(79,4868238865723254580755405595680786),(80,3408064),(84,9664659489),(85,940939013525403961419945697309),(87,409868250168680467),(94,1035858154019414039),(98,76169447916703687954923676),(104,1035927976698830887),(105,128652524994639),(106,9335043393282626437235),(107,12886081569),(108,13087801377),(109,307042075775556668590215520290),(110,138546317779022),(112,1288047087694594070),(115,105563586428961),(118,14832853186),(119,11806208973589243469849),(120,12214255649),(121,1002817873374779577945752330262),(122,432),(123,124252666609715),(131,58830449360938),(132,120409610993819),(133,873790146729820294),(134,873792345753075846),(135,107214867447922),(136,124804368777350),(137,111234457600773039487164461),(138,14905419600110310195234),(139,873791246241448070),(140,623994323982949520452337795132),(142,945855989051179142),(143,72542633564303475236790304),(145,7121285473553672781938),(146,864791188040056862),(147,107214464712872),(149,2089335797133173826439968242941962),(150,13208413748962376736809),(152,8486448136492783059078),(154,10846928735012546469894),(155,70730646814484620961644594),(156,111830250518345513156714546),(159,1139513521807401075),(160,1892398),(162,1080925487582421017),(163,72544293987523164351414387),(164,132503701987442),(165,6826115059173484216454),(166,8855301946574261977118),(168,1612345298024603689),(169,55310754594347282367504410),(173,594266229594006014790428229686),(174,100617193595030),(175,95667980853276),(176,1080930437935071262),(177,11806479192865622130720),(178,16108019824),(179,24),(180,72542633564357355064647706),(181,124258908258418),(182,70124486732194071538966663),(184,12214992950),(185,2170465435547780508135207559380998),(187,1080949680865435676),(189,8121122872),(190,20605305834445075151186452002658992134),(191,163425616307353245215308726278),(192,262473513392659557448776220682),(193,747805852612901954708832616486),(195,3894675784061386728966843488157760),(196,120960977551474),(201,1053937981860438154),(202,1053944578930204810),(203,7505387883296789250697935456788507),(208,8855419042361449373723),(212,837748700830187551),(214,85770027606044),(215,1925166),(216,413),(217,12885540897),(218,9334921794993040867375),(219,12886392889),(224,11142342363015744405542),(225,896306371617738378730550288463),(227,9298240003512141242424),(232,104581381609640745281486940),(234,7158178969948368552070),(237,10470162465),(242,1080992568865276009),(243,67959316865511071794822338479277752352),(245,837770147750010995),(247,16980353052),(250,864776895597092923),(251,14698569842),(252,981880385942798367),(253,35738154827808),(255,886437612163876186140134916160),(257,1135031363327901810),(258,886437612163849164542370693178),(260,102816485367922),(263,1382802750310584181911351040286974821047517218),(264,16980336835),(268,11289668611578937106450),(269,1139517369091334289),(272,9298212923639857995875),(273,9335151511563211907259),(275,134155586650226),(277,102816619585650),(279,124257364500594),(280,134155586912370),(281,16443146355),(282,819754100241612915),(283,139103925969053),(290,8855279414832968810608),(293,1441187618644951072),(294,11806461178467179749408),(296,8855423546513719083120),(298,206716307144808),(299,1693419988130267192),(301,276899572657911084732245871725231149004965029429477410),(308,134704335839346),(309,79168662855696),(310,106115087212598),(313,124259512238194),(314,481918149437284378),(324,12215099446),(325,292759817054060569),(328,8855301948774091194429),(329,2028399433919380983149711151349784),(331,307042983687451524422865059874),(332,12886417590),(333,13020405905),(334,8855473083357954695207),(340,7505387856700126030729720984199195),(343,517946396499173398),(344,61146921975065661993044060364001869858),(349,1179768),(360,1657386792527921232),(362,896338408520893047877065629755),(363,94909679841768682671276091),(364,106115490021536),(366,85214298890262),(367,1558295504352788506),(369,14832345202),(375,7261682063566002567025611843829807),(378,1711436585663037500),(380,1441187618913452064),(382,119857236893723),(383,1657386792259289136),(384,102816686727315),(385,11806956600814805155872),(390,120410080493682),(391,4612231017211802509372),(392,1017928977057505394),(393,1974481),(394,138553633423474),(395,139104395739296),(396,819690870336127006),(397,4612194960923368480800),(407,126457931284614),(408,30790016974870),(411,981886985562603552),(413,65893320006343494056796182),(414,1671362),(415,864791188308639766),(417,139104395944096),(418,129207314694258),(420,12765561280206010277919),(422,842273746773524594),(423,139103053766850),(428,76473192036149335736828076),(430,359),(431,128656552321162),(433,1630361895557537869),(434,1630361895557636173),(437,139104060407923),(438,2515288693821595278891962281033762),(441,428),(444,1288129559456055387),(446,69520134534379144305754226),(447,3691241495),(448,420),(450,416),(451,562985691509030944),(452,1017933924792713330),(454,1040411787533533215),(456,123314603015258981840576578),(457,424),(459,66528037625912),(460,12396576850888909774879),(461,12886179873),(462,14027341969),(463,12765561280205473407007),(466,17594266632214),(468,1522279351851835410),(469,1017933925329625202),(471,6899902034917157068915),(472,517972787932479526),(473,8634112156672665083962),(475,921139219441970303187357696050),(477,13872496542763753201720),(478,58639839069350577686233202),(480,139102919475354),(483,56826413437437135541125235),(484,15771230239),(485,68727597850680),(486,63779392733266),(487,98967590600871),(488,113647882534899287434543160),(489,544971292731113504),(493,120410617364555),(497,76171182126824892230271036),(498,563012083009683516),(502,132505916686496),(508,12765628834750780792858),(509,86445058993852977741291542),(510,864791192133902366),(511,1135031362992357490),(512,4612203994514123972650),(514,76472601740338977031028882),(516,1139543209493766259),(518,1099002566443196530),(522,111230473644551594096066590),(524,842274297670320242),(525,1657439569421631592),(526,120410617634973),(527,16913031282),(529,1139540460714754163),(532,131953946189936),(534,1139531116342493378),(535,100616656707630),(536,76473413581726354863652979),(540,76473413581726354863693939),(541,1053962164874338334),(543,869297544232173725),(544,32989308665882),(545,8634112154473641828406),(546,66528238559257),(547,16108036326),(548,120406859235442),(549,8633895941007986835498),(556,481918149437308975),(557,1053944579064004651),(558,1139534962821079154),(559,102258943934521),(563,26391433527334),(564,32989308600346),(566,58640023505268317957251218),(567,477898054246660987459260784778),(569,1139531665628430507),(570,6936818044912748806259),(571,119859250315291),(573,91277847448039477437923375),(574,113647882516860699668856888),(576,1139543209829310579),(577,8121024568),(578,139101979762861),(579,104576031409769848825667615),(580,6862891382802493988886),(581,76170370253843043344187423),(591,409860003831472150),(592,8486484141098331586675),(593,986388934044049522),(594,842273747646120104),(595,851280397144834163),(596,9298212975317508284491),(598,896338109720888330699430953002),(602,63779392602162),(604,842273747041992818),(605,35737886392352),(606,1103481976277581939),(607,1193225992035504769351963476334033625973735442),(608,11806208973589243494429),(609,11437765008663691845682),(610,104580717454782197068726298),(611,846779546565034098),(614,486447589735653418),(620,13724936103172250435636),(621,8043591158639566749851),(622,1657386792527667271),(623,16913440948),(625,56524034345510701504708722),(626,6899902032168378056819),(627,702630269064978460),(628,70730646814484620961529886),(629,562985691509047338),(631,409863304178384925),(633,98967590625448),(634,35738154893344),(635,13872987435123136200734),(637,105565330546718),(638,869297544567668850),(640,113648325238679435833966622),(643,1139532216457429020),(644,1080992561818869790),(645,950359589014364275),(646,120959299756177),(647,13872514559911175979064),(648,292766964819165209),(649,517973337956999210),(650,8634112117639532363818),(651,69521277926230652866912298),(652,14351864145614343323654),(653,13651153631026661179442),(654,14315123789751604543522),(655,2312442301262406305528384630046738),(656,14942159955973048975366),(657,15089733908562725388294),(658,15089887040847405711394),(659,3449143),(660,896339319089083022074815307806),(661,3514655),(662,3547451),(663,108203325485551235583762470),(665,869298094256513184),(671,8043618185727237677083),(672,986394981760737434),(673,14832648349),(674,14499591230488700059682),(677,411078048925822023393198867443441444667426),(678,11031603344631304355874),(679,65893541569970098078474267),(683,66528239034471),(685,96718677800160054364004384),(688,3481903),(689,3547439),(690,2271877479334687806636249575604240),(691,10551785325185745502233),(693,3186995),(696,1080969473349263390),(698,70730204092622452745166912),(699,563016481593065532),(700,3547447),(701,1135033558256984169),(703,3416379),(705,1859759),(706,80273610948638),(710,4612194984014454849553),(711,1139531115805499549),(712,3547457),(713,1035908187906162790),(716,1080944184179867760),(717,28455182449),(718,15052993570294320398402),(719,123616834470152191827386402),(726,1080969468920078383),(728,3514715),(730,80273610948728),(731,116010826260627),(732,923341288442667156),(735,3481959),(739,3416427),(741,3481963),(745,262473513392673069347169959946),(747,1053922586415644778),(749,4464621008333423632416),(751,508942496047685664),(752,4362543134),(754,3449203),(760,109412029908202684592807978),(763,15705358563),(766,1139540462862344379),(768,1974318),(770,96718234826095207838384153),(771,7158178974346951868550),(773,2454431560583041301546289728946210),(790,810742502202146832),(800,9298194903193631940710),(819,7627097208897392872371151748735037),(822,9298194926832661831741),(847,9298239935891034996766),(857,819735405792378934),(859,837749804301860922),(863,1597487),(865,80273610948686),(866,120409610993820),(867,981864992377716826),(880,1135006073687965820),(883,12886327360),(887,563013732679901244),(888,106115221545105),(889,58639802162356030840946826),(890,9298023770806375309376),(893,58035412769258448464633883),(895,1053908291220725859),(971,105565330718777),(1001,508942495779250208),(1002,10551947467966604615705),(1009,869297543829495962),(1014,9335151511563212128460),(1016,1139540460647653546),(1017,3547423),(1018,11142297321521979711530),(1019,11806425149669892284448),(1024,11437526296992653131814),(1028,282270278373146871828672757766),(1030,995401079087382592),(1034,851266649557827614),(1036,13872987471407019917366),(1047,14765744323),(1052,869290946961080477),(1054,3416445),(1055,14315123807345938333762),(1056,1139531115268407450),(1059,1139516821147631770),(1061,1597590),(1073,8486340029205837258813),(1075,9298212941231439749181),(1076,13208413754460270542886),(1078,1053905541636317214),(1083,3481969),(1087,102816753819802),(1090,138546317778974),(1092,1053947873034969143),(1098,13208332681418425950255),(1101,96718529974000387191210001),(1115,14698438810),(1117,1134973634403524686),(1118,1139544860908855483),(1119,1080943079768596527),(1126,3449191),(1132,8634112159971199967296),(1139,101717040857265),(1143,100617260679225),(1147,139104060407869),(1149,139104597270716),(1152,851278746333962378),(1154,120960037953681),(1157,869297544366366874),(1161,11806479192865420607517),(1162,104576695564619044209549341),(1183,132505916383377),(1190,247605539200129040543652315146),(1191,13208413754460270772294),(1199,100617260753031),(1206,1139516821147566234),(1207,16913440957),(1221,130306826453197),(1238,100059182391327),(1241,11806479223652350337056),(1243,117269494144196338226946082),(1247,122105197422654854925770786),(1248,102816485294234),(1251,100065222246431),(1257,103366643761299),(1258,13651113095330338922551),(1268,3367548648892260790728930442054176270729756678),(1274,11437499272096421175334),(1277,13651113095330943262770),(1279,16107307120),(1283,1179695),(1284,1425454),(1289,102265051004955),(1290,1080966175620202523),(1292,1425552),(1296,12885426223),(1300,98967590600734),(1312,115460466196614),(1314,1053962723422060682),(1320,1974499),(1322,842274847292006575),(1323,9335151511563211866284),(1327,788223404620783751),(1328,13577348635934797389872),(1329,1053963273782313164),(1330,1139516821147680944),(1338,13355929156955920621615),(1347,96768768655403),(1348,869298643206905886),(1354,1080994218401956011),(1358,13208386729564038815782),(1364,14462490573459618586630),(1373,13355924648408021327914),(1376,8633923006042299809964),(1378,1139540462795235515),(1397,6715403041492127555638),(1407,1080943078694838302),(1408,2028374673607142817089751238328326),(1413,15503015966),(1414,11437499272096421175318),(1415,1139513522210095258),(1418,1053941280395296874),(1420,13577312602188029632529),(1421,98967590600782),(1428,1139516821147631786),(1432,1035926881885814886),(1435,1035927977906790439),(1446,869298093920878737),(1461,117570471175457090184601610),(1465,14942159963120948469778),(1469,13429788193594314154028),(1471,33067857343278268256500813882572209388418291269666),(1472,103916131229862),(1473,2028404388097315963414624241704978),(1475,101167352037399),(1477,138546786983967),(1479,8053448735),(1490,12214255663),(1499,8855419025868774957083),(1502,12482723887),(1505,102258474082335),(1512,119857237680263),(1522,100060793151545),(1524,1080962878159519856),(1528,16107044911),(1540,9335151511563211907253),(1545,138548129792079),(1546,6862891436128740794384),(1549,981883686357368922),(1554,1135039063197065294),(1558,105557411618847),(1559,12953329711),(1560,126450682683423),(1563,9298140900131283918875),(1569,9298212957725321977899),(1589,131951865233441),(1598,131957100691503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576199 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdcc29585670cb5 0x2e434086a50146 0x1ee0b2807b0e2a 0x1df452283c90d49) (w 0x1a9203dc07b001e 0x285404040b98126 0x45c184668103 0x27e04f87b6819b)) (q (w 0xe9203dc3ad00f5 0x69e13881578116 0x27fa10ec2cf02a5 0xe92116c0170536) (w 0x1ec352822d176e 0x1a941bf822d18d6 0x1a40328080847f 0x8b411f87150852))) (q (q (w 0xcf41f884028103 0x99e1bf83a4847f 0xa5603282718e2a 0x5a45048495013d) (w 0xa5432d806900fe 0x1ec3528bb718d6 0x31ac138822d0102 0x8b403d86a5176e)) (q (w 0x1fe000817280f7 0x148a040c0010a41 0x441f409f8002 0x5ce000859c82d3) (w 0x5fa116c0010a31 0x4095417f8002 0x9c6000860a8257 0x2dca14ac00113d1)))) (q (q (q (w 0x45b542d38002 0xc9600088088617 0x12fa0bec00102f9 0x41c843278002) (w 0x13e000804e8653 0x12e2000c001041d 0x17c0a0406180c2 0xcae03d8598841f)) (q (w 0x194195800f0139 0x94612884488657 0x81c504829d04c9 0x1a04172890b077a) (w 0x1d9432d80930faa 0xdcc295878d0e2a 0xcac12880f50af2 0x1f5432d429d80ca))) (q (q (w 0x14ac14e82450d02 0x9443c6871506e6 0x1a940b280650656 0xd142fb83aa848b) (w 0x1d9414ec3c3068e 0x31ac0ab824503ee 0x9140048007018e 0x295447340078146)) (q (w 0x2fc421f831f1412 0x1c03282e501fa 0x3f409140078d4a 0x14ac35287d50d02) (w 0x1c543c6865b06e6 0xf52091c00700ca 0x9160fb815781da 0x1e3b280070246))))) (q (q (q (q (w 0xb740fb876502ad 0x1a04003874701d2 0x1a9404581f7083a 0x48c14e82508247) (w 0x982091c76503ee 0x89c38a82070172 0x5ec29384c9081a 0x1d1c14785f70702)) (q (w 0x51432d40b9800e 0x1a945db806a828b 0x135416d827080d7 0x120c0bd84f509ae) (w 0x124c3d780670f86 0x1d9419e83610da6 0x51432d87c1051e 0x1f02033c0070e8e))) (q (q (w 0x2e632d81650172 0x19c1f883f300d5 0x1d9419e81450172 0x1e09180070e8e) (w 0x312033c065030d 0xa8419d406b80ca 0x31605384688173 0x1d14396855b0f75)) (q (w 0xf52091c7bd0e26 0x17dc18a414583ee 0x11440cf817e82af 0x2a720b2c3531576) (w 0x2e2c504418786ba 0xa3428e419f8922 0x26cc0fd84bb05b6 0x6ca128c1b10b0e)))) (q (q (q (w 0xe40c041b380be 0x1e04141864e8303 0xa76116851c84e3 0xb7617b82f30c59) (w 0x282217bc4630999 0xe342c2432b8d7e 0xcee104816a865b 0x212a04ec09d1095)) (q (w 0x149c09782650116 0xbdc2cc43478702 0x125424885d70d86 0x22dc36383471412) (w 0x2a54019850485ef 0xacc19c84950922 0xae417b8771116e 0x138c359816b040e))) (q (q (w 0xccc0b7832d0b26 0x282217bc10d0222 0x1acc10382f7068e 0xccc08884e302d6) (w 0xbde1968593021a 0x4321a3c0010a25 0x8443aa43558656 0x1004083877106a6)) (q (w 0x175c3618599080e 0xbdc1aa84950922 0xcb42c9810d02de 0x14141f4875485ef) (w 0x1004083877106a6 0xcb42c9816f080e 0x2a542cc85d70d86 0x6ac08683390922)))))) (q (q (q (q (q (w 0xcb617b8495032a 0xaac28282cd03dd 0x3d4275852d0ee2 0x19c199816b040e) (w 0x6ac196810f02d6 0x12440ca8a950236 0xccc088816f092a 0xbdc35b810d0672)) (q (w 0x22da033c10d0656 0xfbc36241098212 0x5c033410d905e 0xbe204cc09912be) (w 0x43e26c8285048e 0x1c72088c08d0101 0xffa08dc73d016a 0x804035419594a2))) (q (q (w 0xf9c27380328357 0x8fc19e84030d0e 0x15dc1f084e683df 0x1bc40f8814a8403) (w 0xaae0f8806a848f 0xe740f742f78536 0xac072849118d6 0xa6c071816705ee)) (q (w 0x7bc1ce823e83df 0x5c08e41ef81c6 0x1940f7800d0666 0x1a5c0758624823b) (w 0xcc4103820283df 0x18841918583055e 0xb7417282fb03da 0xfe2a1803e8407)))) (q (q (q (w 0x18b412985b90679 0x80c190831f03da 0x3c4075809304d6 0x7bc071883900ca) (w 0x3ae08e81db02ce 0x28a412985b9007d 0x20e4190831f03da 0x1a6c16a8b0a807f)) (q (w 0x1a941cb82d70d42 0x172c17183ed09be 0x3d41c983cb0a5a 0x7b419180a904ee) (w 0x2a2417d82f30d22 0xfc16382e5102a 0x76c0f780eb0d32 0x59c18280e3023a))) (q (q (w 0x2a61698114807f 0x27600680170139 0x2412075c0650536 0x1a5c023c33d008e) (w 0x39401f815e81e3 0x281c0b380eb01e2 0x1a1a01fc03f1412 0xe8c0b540e582ee)) (q (w 0xe6c14d80d681d7 0x57e28086a4823b 0x28220bbc84b0679 0x36408e41cb8396) (w 0x8c1d8403f807e 0x61450440218042 0x476165854a81b3 0xc620c2c9b704a1))))) (q (q (q (q (w 0x81c07541ef859e 0x7be0f786aa81d7 0x8b2077c28f01dd 0x1c4c0b48353015e) (w 0x1c620b4c0590e1a 0x1c342e9420386fe 0x1c242ad878284a7 0x9ae39d87230f02)) (q (w 0x1472157c2d3137d 0x83c39142d58616 0x282414d8a0685af 0x164418181f5092e) (w 0x83c3be875101ea 0xfea0fac48f05ae 0xb5e390837f0536 0x1cea0fac03f03e9))) (q (q (w 0xea20fac1f5041e 0xed404fc09f0b52 0x1c6a171c0af05bb 0x2822179c38707a6) (w 0x1b4a17bc4911786 0x107a081c1030382 0xdfc19f42fb821a 0x145c28a43038e06)) (q (w 0x31616680c4860b 0x41c22880af02f9 0xe7c1b7849f003e 0x2a1c504417d88a2) (w 0x29c28383d68643 0xe8c0cb43238146 0xcae13b8396832f 0x7ac19784a10b6e)))) (q (q (q (w 0xca619482d083d7 0x2b4106812b0199 0x116c13a84590162 0x1eec36d87a51412) (w 0x114c5bd8106815b 0x17542f483b70546 0x179416482cb0a4a 0xf043c840b18702)) (q (w 0x83419380a3016a 0xf3425983a3042e 0xe042f286db0f4a 0x5d40d18452819b) (w 0x4ac24880ac8257 0x1e940a880b103f6 0x1eec203849b0db6 0x12341c088cd0f66))) (q (q (w 0x53c0c341758e66 0x13d425d80b102b2 0x2842e38175080e 0x1e9424d848d0f76) (w 0x1ccc0fa87b30db6 0x53e23c833c8163 0xb3434283f50a0a 0x566399876d058e)) (q (w 0x5660ac85df035d 0x41c00f803b0101 0x85c15282a3074a 0x149408a85e9076e) (w 0xe042f282c90596 0xd44191879082eb 0xee419382a90692 0xedc0878217095e))))))) (q (q (q (q (q (q (w 0x90c2cf85e90cbe 0x5440ba81fb019a 0x161c3e486db0f4a 0x23341b985b10362) (w 0x33620383810bca 0x13d425d81e102e9 0x5643dd8407019a 0x2c43e080a10b8e)) (q (w 0x1b6c3d987330f92 0x202058c1f50f4a 0x13c048808d009a 0x13608a851d0aca) (w 0x1802027c37f1619 0x193a028c62100a2 0xa3c2488a0900be 0x101c0bc8b7e8103))) (q (q (w 0x19f43328679011b 0x18ac04640cd8cfe 0x24fc318862f0c32 0x75c0e980cd07ea) (w 0x20425d84911412 0x2c416682c90596 0x2842e3848d0936 0x312040c2f703ea)) (q (w 0x28240e780cd0376 0xa1c0fd849b0922 0x184a046c4f5051a 0x24fc2488a0903ae) (w 0x7ec147808d07ea 0x171c17b808109ea 0x123405881f50142 0x29d414b84568103)))) (q (q (q (w 0x19845048c430516 0x126c16482cb0922 0x171c3de86df0e6a 0xa3c330408d8142) (w 0x101c04680cd89ea 0x123404087b50f7a 0xdb2040c0b103ea 0xc1c53082ff034a)) (q (w 0x23621a8287051a 0x1c9c0d885d9072e 0x2c4040872f0d6a 0x43e22681f50e56) (w 0x4d20acc45f09e9 0x23ec2a9872505ae 0x132426786210a8a 0x11f404481dd03c2))) (q (q (w 0x9c22f811f0976 0x1cb41d9852f040a 0x1cbc0ac82c7021e 0x2c439386b50e56) (w 0x14ac0d885ed0102 0x7d41c088cd06e6 0x18fc0468656821f 0x1134147865b0ca6)) (q (w 0xa443fb81ae823f 0x5d41fa801082eb 0x176408f81b10b0e 0x604062411f8362) (w 0x100c230841a818b 0x6b41fa80fb06d6 0x7640ee8613018a 0x194c32b843503c6))))) (q (q (q (q (w 0xa1c0d885d90cb6 0x13d40fd828d051e 0x204058844d023e 0x59a062c10f03ea) (w 0x9c554411f851e 0x101c2a2842502eb 0x10d43fb81e10a5e 0x218c33f86650cf2)) (q (w 0x3ec10d41818522 0x18cc0ef804c81f7 0x1e7432d80fb117e 0x18ba0d2c7650da6) (w 0x2241cb875d01f6 0x161c0278181034a 0x149c1b9852b0362 0xb241668381119a))) (q (q (w 0x13e08f84bb0596 0x7642a28175129d 0x195c203852f0256 0x196432d86530c7e) (w 0x934143828f051a 0x31402784f503f6 0x161c04080b1021e 0x171c1c088cd0362)) (q (w 0x71a027c1f50142 0x1ed40d885d9011a 0x11343e186df0f52 0x13c0fa80b1019a) (w 0xe6409a408d8102 0x169c2a984650696 0x14942a28a6105fe 0x1764140828d060e)))) (q (q (q (w 0x1f0c36f87a90362 0xb2c16480270f7a 0x119416840c58e6a 0x3140e340cd86c6) (w 0x1ef4203894f0a5e 0x1f0c1c088cd0f6a 0xa340ee8b00818b 0x7ec12685df050e)) (q (w 0x253c01380c509ea 0x2343de84070a5e 0x1ea436f87c30af6 0x161c466804f0f6a) (w 0x2c40fa81b10702 0xa14026404f8102 0x2b40dc865f02aa 0x13d429585c70256))) (q (q (w 0xe1c1b984070142 0x1ecc39987bb059e 0x13c0fa87a50db6 0xf2a026c48d0936) (w 0x10cc12a408188be 0xbd423083130956 0xe1c2f685fb039a 0x20416784cb0362)) (q (w 0x6ba026c04f009a 0x2063e087330636 0x5cc21b84dd0849 0x1bbc0f3836509a2) (w 0x1eec231840707ca 0x16fc2e581550102 0x166c1c384f510ee 0x1ecc39987c1059e)))))) (q (q (q (q (q (w 0x1cba040c7a50db6 0x236265872b0aae 0xb3c056c11f09e9 0x7d40268081011a) (w 0xb54149404d809e 0xf4153819b074a 0x23340a884510a26 0x46a027c2410702)) (q (w 0x442040c0a307ae 0x66c1d281150122 0x144c027803d054e 0xe04466815108a2) (w 0x2034282403d8482 0x46c1f48080809f 0x1bc10683268103 0xf02046c3a50882))) (q (q (w 0x28c08d8081032e 0x23ec2ba873a8103 0x144c15181370992 0xb1c3a288d90e86) (w 0x13e027874c8123 0xf140be844f0959 0xb1c0488461009e 0xdcc2d8849b0e3a)) (q (w 0x7d446c80a10b8e 0x1343a6848d0e8a 0x1794040871c8123 0x20605085c70702) (w 0x24404082750c01 0x1c7424688d90e8a 0x246026874d03ea 0x2c602684950dcd)))) (q (q (q (w 0x29d428981cd0641 0xdfc0b440c594c2 0xfe450483b503d6 0x1cec51084c50682) (w 0x171c06685b10d72 0x9c0d885d90142 0x23343a18435084e 0xe9404583730702)) (q (w 0x1cf446c87450102 0x2340a88256804f 0x13c27f82c70992 0x118401383c507d2) (w 0x109c0948081018a 0x2c446c874503fe 0x17642f688cd0b8e 0x6c41c080a1086a))) (q (q (w 0x1ae43a680910e8e 0x1d0c3a5871d0e7e 0x1802013c1f5009a 0xf2027c04d1442) (w 0x1d1c1f183bb08c6 0x2c446c8745009e 0x6c405085ed0b8e 0x1d0c38e873f0d72)) (q (w 0x9c26584ed03ea 0x42013c04d0e96 0xf61fa873308be 0xb1c28286670a05) (w 0x122027c159009b 0x7e201ecc37007a 0x11da040c491127e 0x10d414d86291632))))) (q (q (q (q (w 0x17641fa80810f1a 0x1e443c487550362 0x30dc024803d016a 0x199c47d403d83ea) (w 0xfa40ac82c70a0a 0x17642f682f70e5e 0x1ccc39a872b0362 0x7dc1e0408183ea)) (q (w 0x512046c0a3004e 0x29c046868707d6 0x9c01e80a30102 0x2061bb87ec807b) (w 0x13a046cbbd0c01 0x176439a872b0066 0x23439781b10bda 0x13e0fa80270e66))) (q (q (w 0x2e3c50484950039 0x7410183a4803b 0x13c01e802703ea 0x59c1478010803b) (w 0x4600e80270066 0x74425482e3090d 0x282402c84950f7a 0x7c36f848b0f06)) (q (w 0xe941b985b10f26 0x44013803d009e 0x7dc195802e8023 0x22c3958733003b) (w 0x7d41d2808d0e5e 0x13e0138011007a 0x262c10388f70881 0xd142fb835f04e6)))) (q (q (q (w 0x7dc2168043069e 0xbec1d2808b0892 0x22c00e87b48087 0x1f241d2819f0f86) (w 0x9c0fa804f0086 0x5da021c011007a 0xe242fb842d06ae 0x9c008810d03ee)) (q (w 0x7d402183a50116 0x24c3304011807a 0x10c1d280110e36 0xf243c04011807a) (w 0x10e49f8050807b 0x1942027cbc3035d 0x2d4028c4f5051e 0x1c8a046c04f059e))) (q (q (w 0x4404683c9043a 0x13c4194408d807a 0x11f421a859f09aa 0x17b42ec848d0342) (w 0x93414083d31366 0x156c39586b50e4e 0x11dc0d885870a7e 0x2861bf87008123)) (q (w 0x156c234828d04a5 0x28416782f302c6 0x26cc226805f00b2 0x2441d281b10b0e) (w 0x13b40fa808d007a 0x6c42c3826b0022 0xf600884ed011a 0x13340ee81e11299)))))))) (q (q (q (q (q (q (q (w 0x6845e1846314c2 0x1cac39380330086 0x161c4d985d90e5a 0x2cc02487330362) (w 0x27a021c4770e4a 0xfe405782df07be 0x7c2d8805906a6 0x10c39183a506e6)) (q (w 0x7d435a87250e5a 0xf6013803d0022 0xb3c05a80510f21 0x4401e82cf02a6) (w 0xf40db81628087 0x10c00881b10b0e 0x282424a85f6807b 0x10e0fb8bbd062a))) (q (q (w 0xb4c11689bf04a1 0x6c42c389b300ae 0x44276804280a3 0x10e0fa803d004e) (w 0x2b42da835b02ad 0x128c224830d0136 0x13b40fa80a303ee 0x10c167803d004e)) (q (w 0xd142fb408d8022 0x15fc156820704e6 0x9dc045802e8123 0x162429e816301c2) (w 0x7dc16782fb0122 0x9c0fa8043011a 0x13d2017c03d0022 0x10c167803d836e)))) (q (q (q (w 0x1cea008c011005e 0xb72017c0110792 0x13141fc805900e2 0x1d1408d86b90e76) (w 0x1c7439e849f003e 0xbc021c3730b62 0x19ba046c011004e 0x28c05383d507d6)) (q (w 0x124400e87468123 0xe9402f808b1412 0x1c740fb83890122 0xbc2fb873b0e86) (w 0x9c008874b011a 0xbfa008c03f03ea 0x100c1c783970612 0x7621a80e307ea))) (q (q (w 0x9e13e81e10495 0xcda017c4eb0f69 0x281a046c065041e 0x282408480ed0a1a) (w 0x1502046c08d092e 0x27e051809181fa 0x28608483a50912 0x232053c0fd07d9)) (q (w 0x8c434408d807e 0x2c61c088cd0266 0x16c10a820b00fd 0x2ce1c0852704ca) (w 0x994131823b0649 0x38401b812f00b6 0x1c2201bc7f30af2 0x2d6032837f0792))))) (q (q (q (q (w 0xa6a050c0a1035d 0x127c05c80490eaa 0x13c05a80a1074a 0x27c1d2404f807e) (w 0x27e032828906fe 0x305407f88410555 0xe940518a1300a6 0x27c046804f0932)) (q (w 0x1bc413b8818813f 0x27c1bf8715138e 0x126403281b10bda 0x23601f808d009e) (w 0x23407e83eb07d9 0x28640f9806a813f 0x27c04683430356 0x284c0298c1480d7))) (q (q (w 0xdfc13640a1874a 0x19403580ff0142 0xd0c0d5406b813e 0x27c03580e303b6) (w 0xdfc144406b811a 0x6a423b408d80ca 0xa6c04680e10172 0xfc1b9852b00d6)) (q (w 0x2340248266811b 0xf74286409f80d6 0x1c241b985b107f2 0x19404f87130e16) (w 0x1ac0468049009e 0x12404f89c68093 0x1892024c03f00ca 0x17c0298a09048e)))) (q (q (q (w 0x3400b806700ca 0x12602487510026 0x1a8429484070271 0x60008894809f) (w 0x1a842948407025e 0xe142e38381119a 0x1ae0bc86890d3a 0x1de43c088bb13f5)) (q (w 0x60008a74811b 0x84c22c804f00d5 0xe142e383810bca 0xc6018804a809f) (w 0x12dc1d183db020d 0x1802025c3810bca 0xa0c1cb404f809e 0x1aa435286a10c7a))) (q (q (w 0x22144ea406b8092 0x27e34886a110da 0xe54050c0f10c2d 0x1a8c34c84350d3e) (w 0x2d635286a10d52 0x1a4205cc1f11411 0x13e02486a3009e 0x124416f80eb0985)) (q (w 0xe2434d843b05fa 0x3f431e8283009e 0x16c42bc8699062e 0x1a84354837301ea) (w 0x17dc03280490d22 0x12434b806b091a 0x316246806a809f 0x29a066c0650711)))))) (q (q (q (q (q (w 0x1a6c05586630066 0x17ec2f2809f019a 0x6c41c085b10a5a 0x1aac351837301ea) (w 0x3142fb80490d22 0x12434b804f00d6 0x28402a8140809f 0x13e02780490d32)) (q (w 0x2822035c18f1411 0x4ec504409f8286 0x29e0dc81928143 0x2822055c18d1411) (w 0x72450440c583da 0x3ae0e28a08819b 0x2822076c1e91411 0x11b450440f1875e))) (q (q (w 0x3f65208a0881f7 0x2822084c14b1411 0x257c504410d94be 0x4465758a08821f) (w 0x282208dc1b906f9 0x264504412b969a 0x4ce3798a088133 0x282209ac1b91581)) (q (w 0x1bc450440838106 0xae0158a088273 0x282209dc13f1411 0x6e41ac4035806a) (w 0x50e0ea8a08827f 0x194024804f0d1d 0x1a8424681608093 0x124008825909f6)))) (q (q (q (w 0x3de07b825e809f 0x13c02480110d51 0x105c20884b2809f 0x13e249804e828b) (w 0x3d40bd857901ed 0x124008869081ef 0x1cf40e187448297 0x1d0c3a687470e76)) (q (w 0x11ec18389f482a3 0xbc1098459025e 0x42017c21302f2 0x176415841538092) (w 0x177c0d8827905b6 0x5562ed81d90fa6 0x55e02480110d25 0x1a5c14d82cd0cc5))) (q (q (w 0x124008814d0632 0xfc12c81570296 0x24fa0acc601029b 0x58630b866307ea) (w 0x5820b1c89b0982 0x1a6c34c84ef00aa 0x161c0b180e30686 0x1aa435181790362)) (q (w 0x13c12c869109f6 0x55c0a680490022 0x4bc000405582b2 0x1d143a188d902f2) (w 0xe142e388cd0d72 0xe042f28213028a 0x1d2c37a81368003 0x11642788a7481c7))))) (q (q (q (q (w 0x1d1409b88d90002 0x610983850b8e 0x52c000802f0245 0x6c42c382590092) (w 0x15407a85790ac6 0x601f8159009e 0x964024801103dd 0xe24021402f80aa)) (q (w 0x17dc12c80490d26 0x52a000c001009e 0x601f8001005e 0x6000848f0299) (w 0x39c2b8801d0829 0x7635284350d26 0x1f4c2b182c90239 0xbe0ec80f50bbe))) (q (q (w 0x18f4077829b0cc5 0x161c2ec8b190c2e 0x1a6435281b1086a 0x1aa434886930d2e) (w 0x10e02480110d42 0x1a94027c5e10fa5 0x50402140558d26 0xbc0bc8b0a81cf)) (q (w 0x1a4c34e86890842 0x12400880010d22 0x44352804301ce 0x281c300803f0092) (w 0x178427a40018536 0x433182cd005f 0x12400886910d26 0xa1c06d4001807e)))) (q (q (q (w 0x40a986968023 0x295a021c2a10003 0x10043e44049897a 0x222428740db8f66) (w 0x1c4c3dd87bd03ca 0x1f02073c1b10bda 0x93438d40db81b6 0x2912077c30f0232)) (q (w 0x270416280f10a16 0x100435541198002 0x48e20387b4823b 0x20a2c21f0001) (w 0x824000414b844a 0x54e1708000829b 0x20abc2eb0001 0x62c000415985d2))) (q (q (w 0x58e0c8800082c3 0x2035c06b0001 0x30400040c38186 0x2fe05f80008183) (w 0x20b4c2b90001 0x2ec0004173856a 0x5d617280008177 0x205bc0b70001)) (q (w 0xb040004177857a 0x5f6161800082f3 0x20c0c2bf0001 0xb14000418b85e2) (w 0x63e0218218831b 0x20c8c22b0001 0x2ac00040d981b2 0x64e17380008157))))))) (q (q (q (q (q (q (w 0x20cbc2290001 0xbb4000419f8566 0x69615b80008343 0x20d4c3110001) (w 0x274c00041ab869a 0x6e62fe8000835b 0x2078c0f10001 0x10c0bf41c592da)) (q (w 0x71e532800082ff 0x20e4c3c70001 0x129400041d190fe 0x75e20c800083ab) (w 0x20c1c0430305 0x2ca400041db961e 0x77e021832483bb 0x208dc11b0001))) (q (q (w 0x88c00041e18602 0x796202800083c7 0x20f3c4b90001 0x11d400041338266) (w 0x7ae45e800083d3 0x20f6c7f10001 0x242c00041ef8fc6 0x4d609a800083e3)) (q (w 0x2041c0830001 0x52400041f3898e 0x51e0a380008293 0x20fac4850001) (w 0x13940004005800a 0xae015800083f3 0x2020c0410001 0x13f400041ff845e)))) (q (q (q (w 0x8264238000840b 0x2106cac50001 0x10c0da413b8276 0xd601a8000836b) (w 0x2107c9c10001 0x50c000413f827e 0x1e603c80008287 0x2109c41d0001)) (q (w 0x18400042178c0e 0x8662c7800080c3 0x592003c0070001 0xcec00041658086) (w 0x86e021851e8003 0x11ca01bc043006d 0x10e0c5821907de 0x1bc0388443096d))) (q (q (w 0x7dc18a4219812a 0x1e5c07d81c6843b 0x1de43c083bb04ee 0x88e21c81ca843f) (w 0x88c0e6824b01c5 0x88e0d885870396 0x1ed2112c6ff0f65 0x88611284cb0442)) (q (w 0x10c2114c2c702ed 0x1c520a5c19f0296 0x1c6a077c0ef049a 0x5e2115c7110802) (w 0x17c4384422f858e 0x1df211dc7110e16 0x9063d7878d0be2 0x90e34783d30d25))))) (q (q (q (q (w 0x6b60d6804902ed 0x592123c05d02c9 0x16402e8165815e 0x309428a424b880e) (w 0x12a4203816484a3 0xe4c2e587b50f7a 0x101c123416580b2 0x57a129c059048f)) (q (w 0xeb4522415f87fa 0x46212ac06b0286 0x4660788255035e 0x1161f4804507ad) (w 0x48a077c0ef07c5 0x604103804b0a36 0x39c06d80ef058e 0xe042f281b10b0e))) (q (q (w 0x18cc18786388097 0xc206dc0d30c6e 0x2c02980db01fe 0xc72005c2c702a6) (w 0x244075800b0392 0x1804128804b016a 0x36452283a3008a 0x240fc816f00d6)) (q (w 0x89a018c0f10232 0x2041eb404b92de 0x2061f4860109fe 0x10c2018c0310489) (w 0x12b43a24091833e 0x36c0db82f881b7 0x161c0c08209058e 0x3be1c985cb0362)))) (q (q (q (w 0x50c300816f0296 0x122078c0d9035e 0x2430080ef094e 0x5bc01881af01e2) (w 0x474351404981b2 0x10043c540ef8d42 0x592078c7890f26 0xb1c02e83790402)) (q (w 0xdcc295818103e2 0x6bc0b780f101de 0x46404281308233 0x50c03d82510156) (w 0xc40d7816f0092 0x5940e1862e810b 0x172c02e80d300a6 0x17c4320405d8726))) (q (q (w 0x21407383050233 0x5bc128807b01e2 0x6bc1c985cb0092 0x1ee30081430062) (w 0xc72042c0f10f19 0x3c625382350492 0x3c40c081f10015 0x2405580d9035e)) (q (w 0x34c02e82408017 0xe4c2e5800b0172 0x2d40b7808504a2 0x464120400b835e) (w 0x21400580e7060a 0xe4c2e5816f04a2 0x17c434d400b835e 0x17635086a30d32)))))) (q (q (q (q (q (w 0x12403d86010015 0xdfc132400b8062 0x4a40c68207138e 0x15e408481cb0272) (w 0x83c00a404981ea 0x12407680c503f2 0x5400481f8802b 0x6bc00581c5016a)) (q (w 0x1a4c1298744802b 0xf439d873d0e86 0x7e40bc8069058e 0x6bc1c985cb0016) (w 0x2e30080150062 0x1184266817b0f21 0x132428283d1043e 0xcc0ff800704ee))) (q (q (w 0x64c10481c703c6 0x6c42f685f702de 0x81427980c500d6 0xdfc198401581b2) (w 0x1ee088844a8093 0x124385871b0e2a 0x81c0cf831d04ee 0x31400a80b507fe)) (q (w 0x2c018820509e6 0x1ac2fb80d902de 0x2e60ff8142802b 0x1312062c14d03b5) (w 0x5ac39e83a30df6 0x13b4163819f007a 0x402069c3730b62 0x8fc001829902da)))) (q (q (q (w 0x2a541bd8383088e 0x17dc01980d30a0a 0x5405c80a10012 0x13cc018806b0bee) (w 0xe06c800b018a 0x1a4c27a80330099 0x1a8435483fd0d4a 0x1360d885ed0bb2)) (q (w 0xc402680eb0005 0x1aa2001c00b002a 0x1ec38d40a18486 0x67c025407b8e16) (w 0x1ec0db80488173 0x1c05c8181040e 0x17dc00a800302de 0x56018800b00d6))) (q (q (w 0x1a6434d85090999 0xc00a86a30d56 0x1804035816f0062 0x13401e83028007) (w 0xcc200ac2c7038a 0x1c22024c37f0506 0x1c4c335871b122a 0x59c024870b009b)) (q (w 0x16c40c6820703de 0x6640bf404986e6 0xd4c2668a61015e 0x1cec02c80b108c6) (w 0x1cf43a1874d0e8a 0x6c42ec8587049a 0x1c2c144804c80f7 0x1c024807a809b))))) (q (q (q (q (w 0xb1c1b985b1009a 0x2d4092404982f2 0xc40d780150092 0xb1c0c68207006a) (w 0x1804005800302f2 0x1c4c11587148007 0x5607786a48017 0x12c40b384450449)) (q (w 0x51c4c583a3005a 0xfa452b85050992 0x18ba016c3810bca 0x304c31986310802) (w 0x2c13380148063 0x28c300800b805a 0xc0d280d902de 0x8ec389402d80d6))) (q (q (w 0x17405183a506fe 0x1ac01683930b96 0x1c0a016c00302de 0x99c0924049807a) (w 0xb1c00180a30092 0xfa406a81dd02ee 0x176001802d0182 0x1c64389815b0e35)) (q (w 0x1ee163837f00d7 0x33c0658567010d 0x14c40cd819d00d6 0x41401c822d02fe) (w 0x7a409082390016 0xe9410c801f00f6 0x14ac0d885350146 0x6bc1c085e506e6)))) (q (q (q (w 0x2fc02e80e5005a 0x57c354400b8006 0x174005801f816a 0x18040d781b10bda) (w 0x1cec01c82468017 0x36c39e87430e8a 0xb1c0c98049049a 0xe4c2e581b10b0e)) (q (w 0xe9410c8203035e 0x4940d783810bca 0x4ec0d682c70326 0x6bc01680030146) (w 0x99c026402d8016 0xdcc2d880030146 0x7c016800b035e 0x6bc0d885ed005a))) (q (q (w 0x3fc095400b8c02 0x6241bb8a62803f 0x87448083e90a0a 0x30c05f81f704e6) (w 0xe64c58a62805b 0x2c0d785f70059 0x10ec16f402d8006 0xa2413386990d36)) (q (w 0x7fc0b580c70746 0x2ac05183730b62 0xb42fb800b02d2 0x3f2024c1af0006) (w 0x7940f58bd104d2 0xf4262405d846e 0x5dc0b582c70746 0x59a01ec3730b62))))))))) (q (q (q (q (q (q (q (w 0x3f45e88289088a 0x5cc28184c904d2 0xcc101805d007a 0x28c1d2808b03fe) (w 0x12e0258176807b 0xe9401e837f0099 0xc05183730b62 0x6bc2fb802d0092)) (q (w 0x3ec18e403d8016 0x132427b827709f6 0x5ac000823102e6 0x1a6c21d82df0746) (w 0x1804003803d0d32 0x16c42fb800b03fe 0xb40d885ed06e6 0xfc0d780030146))) (q (q (w 0x1aa4015801c8003 0x5bc0bc40038d42 0x2c6c0e186e08017 0x306c5988b1517d2) (w 0x12dc11084b4803b 0x291408783a3040e 0x17940558255008a 0xae00082450702)) (q (w 0x81c04080ad01c5 0x83c0c682c70466 0x914015803502f2 0x6bc0008065007e) (w 0x51404881908057 0xf647784f4805b 0x76c279842f0131 0x3640d78001005a)))) (q (q (q (w 0xa6c018402d8156 0x9dc489808901ca 0x6c04d81650266 0x54042803f0106) (w 0x40d780f50b22 0x18dc1cb862e8037 0x219c123866c8063 0x13d404480310536)) (q (w 0x50c03481e104ee 0x172c02c80db0036 0x21400a82510726 0xac04181af00ca) (w 0xfc01680ab02de 0x2e40f940158002 0x6bc2fb8001002a 0x7ec2a74015805a))) (q (q (w 0xb1c1d281cb039a 0x6c01786928037 0xfc16380650116 0x6c0ae81ca8037) (w 0x6340ea801b885e 0xac276804102f2 0x13d2016c001002a 0xd401f811f045e)) (q (w 0x79c1c985cb02a2 0xac00a802d00ca 0x563008001035e 0x1941378b81053d) (w 0x1cf41a9824a8057 0x172c3a187450e76 0x262016c6930726 0x5a40558001019a))))) (q (q (q (q (w 0x45c015402f802a 0xbc0bb810f0216 0x5406180c10002 0x5140b984308057) (w 0x54020802b0063 0xb201ac001035e 0x10bc01f8065007a 0x55c0c5803509b6)) (q (w 0x540188177058e 0x402081af005e 0x22c1d284f6805b 0x17b40eb81ab04ee) (w 0x10bc1e740318362 0x1174264839b0062 0xb40c8822700c2 0x28c2fb80650082))) (q (q (w 0x4041802f002a 0x69c2f0402d835e 0x3d42c882f904ee 0xbc00a80a30452) (w 0x172c016802b02a2 0x403281af0726 0x45c08680d68063 0x1940ac81a1003a)) (q (w 0x2ec05b81af0002 0x3a40728177002a 0xac0a880310006 0x1764016802f00ca) (w 0x41c985cb0362 0x2e1c1d24003835e 0xae44284e8803b 0x27c11182770039)))) (q (q (q (w 0x30c250401d80ca 0xe94045801d042e 0x65c0a2802f0146 0x81c015801502e6) (w 0x1940d7802d0006 0x12a001c03f0002 0x401680030322 0x180401781af0bee)) (q (w 0x3e429940018282 0x11ba001ca0702ea 0x281c0fe800301fe 0x40b1816109e6) (w 0xcba001c00118fa 0x7e4004818d00fa 0xe001818d0a16 0x149c12f80bd0661))) (q (q (w 0x288400040098702 0x7043fa80d0802b 0x81c0be401d83b2 0x66c2a68182805b) (w 0xe4c2b0801c805f 0x177c163800b003b 0x97a005cba51442 0x2fc2018c20b04f2)) (q (w 0xfc00180010016 0x123400780a68007 0x7141048481046a 0x3e24680028017) (w 0x1fc10584cf026d 0xd1c0598219012e 0xbbc097843d0762 0x1c0c35c873f0e8a)))))) (q (q (q (q (q (w 0x16fc34987430e96 0xd61c085e50726 0x2cdc01ec1bd07a5 0x85416940458002) (w 0x1eec3cc89bf1002 0x1b041a340498d9e 0x1241d881870826 0xe4c2b087f500be)) (q (w 0x1261c085270062 0x66c3d2822504b5 0x6ec25d81fb07a6 0x16fc24d8049020a) (w 0x1261c085e50726 0x20041e98215055d 0x12436587950f66 0x149c27680450062))) (q (q (w 0xbe2022c0010702 0x108c16381fb0022 0x144c083846106ce 0x460d8858709da) (w 0x11600080451359 0x97c163816f0059 0x494436812f0022 0x1a3c35486a307fa)) (q (w 0xd402286890d42 0x13b400783810a4e 0xe00080030016 0xf4c4db830b04c5) (w 0x1e5c3ba86c10062 0x17c1c085271442 0x9ec12f400b80ae 0x1b04054402d8416)))) (q (q (q (w 0x1fc28984670346 0x1dd42038215025a 0x16c02f877b011a 0x149c1c985bf005a) (w 0x409783810bca 0x46188001171e 0x11ac01d829c808b 0x8628981070042)) (q (w 0x854010802300fd 0x4b444a84b3005a 0x1a8c355886d025e 0x1a7435088850d52) (w 0xe4c2df80450d12 0x41c085e50a4e 0x40078ba50043 0xc7a001c03f0006))) (q (q (w 0xc0e88153185e 0x74510400f8002 0xc107816f17e2 0x702007c00f0002) (w 0x177c3fb827d005e 0x3c5d2401d83b2 0x93c604400f8002 0x119a011c121027e)) (q (w 0x30c4000402d825e 0x1234007402f8d42 0x1165d280008077 0x12e0a981d10639) (w 0xd2010c03b0041 0x81c12f84fb0092 0xb40b781c502fa 0x13b409783810a4e))))) (q (q (q (q (w 0x9403f402d82ae 0x20041318347042a 0x1a8c35484fb0762 0x74c02486890d3a) (w 0xb40e6804b006a 0xbc097802109da 0x149c00780030472 0x2e94000803b0702)) (q (w 0x193a001c03f0002 0xe9402f800f8126 0xe00080030146 0x9c13c825d0529) (w 0x3e00783a48043 0xc012c047140d 0x1234352402d8002 0x15842938031003a))) (q (q (w 0x6c41c983810b0e 0x1a4c34e8689089a 0xc350812f005a 0x28200ec0450002) (w 0x1a641c584570376 0xec41c9886d0b96 0xb4350812f0d46 0xe000801d0006)) (q (w 0x1ae200ec3470761 0x2e92016c1050206 0x177a001c0010006 0x1df42d687f70042) (w 0xe9404a87750e76 0x6c42c3805f00b6 0x8607a8563005a 0xbe2e081130229)))) (q (q (q (w 0x1dcc0bc80430ce9 0xbc16980f3014a 0x177c0138279058e 0x1cec3be87f70bb6) (w 0x17642c3805f0eea 0x158c01687f30362 0x8406f80a301ea 0x8600080030842)) (q (w 0x1cec3c0803d0015 0x123c010400b80be 0x28c10440218006 0x24c13080e1040e) (w 0x6d418e864f04ee 0x3d401187f30af2 0x17c0108193091e 0xa010c0030002))) (q (q (w 0x181431e4027891e 0x1a940d885870d26 0x450380470002 0x45d28021004e) (w 0xa010c0030926 0x3e403c40278926 0x281c05180c90cea 0x3c16383dd0002)) (q (w 0x17ec06e82f50016 0x1e04612806d0362 0x9c010805f0f06 0x2e001848f0002) (w 0x1a9430b8aff0b19 0x5540238692801f 0xc21086a50a12 0x843558689004e))))))) (q (q (q (q (q (w 0x123c000800b140e 0x2001c0450006 0xa4000400b80be 0xa3c32740218006) (w 0x16443fb805f0f02 0xc0148bf101ea 0xc03280550002 0xa624780278002)) (q (w 0x14403a80730a35 0xe042f283a500b6 0x1bc03884b4805b 0xbc02d8050805f) (w 0x1234013402d805a 0x6ec0de801c805f 0x13840df8a9c803b 0x51425980118022))) (q (q (w 0xb1c2048135040e 0x101c00e81fb0976 0x1b043c087830ef6 0x179400587790eea) (w 0xc0178381119a 0x840148001004e 0x1e0406e802c8063 0x13b402f87750d82)) (q (w 0x8600080210062 0x81c0a2801109d1 0x12ec1638409026a 0x9c355801d03f6) (w 0x194349869d0d12 0x21b435186a90006 0x40178381119a 0x4601080290d42)))) (q (q (q (w 0x1dc0c7856b0309 0x132c4d9802b079a 0x21b42c8801109da 0x1a84354802f01ea) (w 0x1a2434e86930052 0x19412c80010042 0x30b400040038006 0xe01f80028023)) (q (w 0x16001800b0009 0x24c00ec03701e9 0x2c32787090ef2 0x1de2010c0010006) (w 0x1f4c003848f003a 0x2c3848be506fe 0x6cc00880010006 0x23c13140118002))) (q (q (w 0x1a84004812f0436 0x15e435281cf091e 0xa2c3e984bb0a22 0x1a24000800301ea) (w 0x1a3c31e827f0d3a 0x260088693007e 0x6ac08d813d079d 0xcf41df819503ea)) (q (w 0x123c52881490352 0x4600181910002 0x1c00a8005009d 0xc000803f0022) (w 0x53c0dc40058012 0xc00283450066 0x7dc1f48038800f 0x11140b84009841a))))) (q (q (q (q (w 0xb6426480ff0576 0x4247802303c6 0x1403281670326 0x31f423f833c8023) (w 0x2401981b90022 0x140018001000e 0x17c01b8778800f 0x24c000800301ea)) (q (w 0x59c5d28001004a 0x124c00280650002 0x135c11e86ee8013 0xe9402d805703be) (w 0x1dec3c1877d0662 0xdfc005878104e2 0x123c0008009000e 0x40328ba50006))) (q (q (w 0x11c007400b800a 0x2c34c86a30d56 0x240038005091e 0x19401080078002) (w 0xa0c07b400b800a 0x1a3c35086a9025e 0x1c2fb800b0c7a 0x19400180010012)) (q (w 0xcd4000c03f000a 0x1600680008007 0x2003c3330001 0x5c00040098026) (w 0x2400280670017 0x3e35f8000801b 0x7c39c40118282 0xf940318019058e)))) (q (q (q (w 0x19cc3b883dd00a6 0x1d841098211105e 0x1c0028001035e 0x96404e80008027) (w 0x49c00d8430802b 0x1144020846103da 0x6a40e184070ee2 0x1d541a980150e0e)) (q (w 0xe142e3883d0026 0x1a5c00781af0ec2 0x443ae85990ea2 0xc006800b0002) (w 0xe0028009000e 0x400186bf0c01 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h31 h55 h59 h61 h79 h95 h103 h107 h108 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u106 := (R u112 (R u108 (R u107 Z2250 107) 108) 112)
  have u100 := (R u112 (R u108 (R u107 Z2254 107) 108) 112)
  have u124 := (R u112 (R u108 (R u107 Z2255 107) 108) 112)
  have u76 := (R u112 (R u108 (R u107 Z2256 107) 108) 112)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2576199 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1228,(R u112 (R u108 Z2474 108) 112),Z3876⟩,⟨(R u65 Z449 65),Z1401,Z2794,Z3957⟩,⟨(R (R Z824 u76 76) u79 79),Z1551,(R (R Z3225 u125 125) u128 128),Z4034⟩,⟨Z1046,(R u98 Z1949 98),Z3595,(R (R Z4112 u103 103) u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1264,Z2594,Z3902⟩,⟨(R Z590 u44 44),Z1447,(R Z2880 u55 55),(R Z3975 u79 79)⟩,⟨(R u82 Z910 82),(R (R Z1656 u95 95) u128 128),Z3325,Z4052⟩,⟨(R u18 Z1087 18),(R u112 Z2057 112),Z3651,Z4147⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1299 18),Z2665,(R Z3921 u76 76)⟩,⟨Z663,(R (R Z1497 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),(R Z3993 u103 103)⟩,⟨Z953,Z1752,Z3465,Z4072⟩,⟨(R (R Z1151 u31 31) u55 55),(R u108 (R u107 Z2205 107) 108),Z3799,(R Z4163 u124 124)⟩⟩,⟨⟨(R Z400 u71 71),(R (R Z1364 u31 31) u59 59),Z2753,(R Z3939 u76 76)⟩,⟨(R Z747 u31 31),Z1527,Z3086,Z4016⟩,⟨(R u82 Z999 82),Z1905,Z3540,Z4094⟩,⟨Z1200,Z2339,Z3833,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1236,Z2512,Z3882⟩,⟨(R (R (R Z509 u66 66) u76 76) u106 106),Z1410,Z2802,(R Z3961 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1623,(R u63 Z3235 63),(R Z4038 u103 103)⟩,⟨Z1057,Z1969,Z3615,Z4127⟩⟩,⟨⟨(R u65 Z116 65),Z1273,(R (R Z2619 u55 55) u59 59),Z3908⟩,⟨Z622,Z1464,Z2901,(R (R Z3979 u79 79) u124 124)⟩,⟨Z917,(R u34 (R u1 Z1666 1) 34),Z3335,Z4058⟩,⟨(R u82 Z1103 82),(R Z2088 u43 43),Z3706,Z4151⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1316 82),(R (R Z2697 u100 100) u124 124),(R Z3925 u76 76)⟩,⟨Z681,Z1501,Z2965,Z4004⟩,⟨Z966,(R (R Z1795 u100 100) u103 103),Z3491,Z4076⟩,⟨(R u119 Z1168 119),(R Z2299 u61 61),Z3805,(R Z4167 u124 124)⟩⟩,⟨⟨Z406,Z1370,Z2761,Z3943⟩,⟨Z780,Z1532,(R (R Z3096 u44 44) u59 59),Z4020⟩,⟨(R u82 Z1010 82),(R u34 Z1912 34),Z3550,Z4098⟩,⟨Z1210,(R u112 Z2358 112),Z3849,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1247,(R u34 (R u18 Z2551 18) 34),Z3886⟩,⟨Z517,Z1414,(R u127 (R u119 Z2841 119) 127),(R Z3965 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1631 u31 31),(R u63 Z3268 63),Z4044⟩,⟨Z1069,Z2014,Z3619,(R Z4131 u124 124)⟩⟩,⟨⟨Z173,Z1282,(R Z2644 u123 123),Z3913⟩,⟨Z632,(R (R Z1473 u31 31) u61 61),(R (R Z2933 u59 59) u61 61),Z3983⟩,⟨Z936,(R u98 (R u65 Z1692 65) 98),Z3412,Z4062⟩,⟨(R u82 Z1114 82),Z2109,Z3739,Z4155⟩⟩,⟨⟨(R u7 Z308 7),(R u82 Z1325 82),(R (R Z2721 u55 55) u61 61),(R Z3930 u76 76)⟩,⟨Z700,Z1507,Z2971,Z4008⟩,⟨(R u18 Z972 18),Z1852,Z3498,(R Z4080 u103 103)⟩,⟨Z1186,Z2311,Z3813,Z1186⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1390 u95 95) u123 123),Z2776,Z3947⟩,⟨Z788,Z1536,Z3195,Z4026⟩,⟨Z1025,(R u34 Z1924 34),Z3560,Z4102⟩,⟨Z1216,(R u112 Z2369 112),Z3861,Z1216⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1256,(R u98 (R u82 Z2577 82) 98),Z3898⟩,⟨(R u107 Z554 107),(R (R Z1443 u76 76) u124 124),(R u119 (R Z2855 u103 103) 119),(R (R Z3969 u79 79) u103 103)⟩,⟨(R u82 Z902 82),Z1649,Z3317,(R Z4048 u124 124)⟩,⟨(R u18 Z1077 18),(R Z2033 u48 48),Z3635,Z4143⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1288,Z2654,Z3917⟩,⟨Z651,Z1490,Z2946,Z3987⟩,⟨Z948,(R u98 Z1731 98),Z3458,Z4066⟩,⟨Z1129,(R u34 Z2134 34),Z3774,Z4159⟩⟩,⟨⟨(R u7 Z315 7),Z1341,(R u119 Z2727 119),(R Z3935 u76 76)⟩,⟨Z720,Z1513,Z2991,Z4012⟩,⟨(R u18 Z983 18),Z1887,Z3517,Z4090⟩,⟨Z1191,(R Z2327 u125 125),Z3826,Z1191⟩⟩,⟨⟨(R u65 Z440 65),Z1395,Z2787,Z3953⟩,⟨Z817,Z1541,(R Z3201 u61 61),Z4030⟩,⟨Z1038,(R u98 Z1942 98),Z3579,(R Z4108 u103 103)⟩,⟨Z1223,(R u63 Z2396 63),Z3868,Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1230,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3879⟩,⟨(R u65 Z450 65),Z1404,Z2795,Z3958⟩,⟨(R u18 (R u1 Z833 1) 18),Z1552,(R (R Z3226 u125 125) u128 128),Z4035⟩,⟨Z1048,(R u98 Z1950 98),Z3596,(R Z4113 u103 103)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1265,Z2598,Z3903⟩,⟨Z618,Z1452,(R Z2881 u55 55),(R Z3976 u79 79)⟩,⟨(R u82 Z912 82),(R (R Z1657 u95 95) u128 128),Z3327,(R Z4053 u103 103)⟩,⟨(R u18 Z1089 18),Z2064,Z3670,Z4148⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1303 18),Z2671,(R Z3922 u76 76)⟩,⟨Z664,(R Z1498 u125 125),(R (R Z2961 u123 123) u125 125),(R Z3994 u103 103)⟩,⟨Z960,Z1765,Z3467,Z4073⟩,⟨Z1156,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3800,Z4164⟩⟩,⟨⟨(R Z402 u71 71),(R (R Z1366 u31 31) u59 59),Z2755,(R Z3940 u79 79)⟩,⟨Z777,Z1528,(R (R Z3092 u44 44) u59 59),Z4017⟩,⟨(R u82 Z1000 82),(R u34 Z1906 34),Z3543,Z4095⟩,⟨Z1202,Z2348,Z3835,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1239,Z2537,Z3883⟩,⟨Z512,Z1411,Z2804,(R Z3962 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1628 u31 31),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4040⟩,⟨Z1058,(R u7 Z1971 7),Z3616,Z4128⟩⟩,⟨⟨(R u65 Z117 65),Z1274,(R (R Z2620 u55 55) u59 59),Z3910⟩,⟨Z628,(R (R Z1469 u31 31) u61 61),(R Z2911 u128 128),(R Z3980 u79 79)⟩,⟨Z924,(R u34 (R u1 Z1668 1) 34),Z3337,Z4059⟩,⟨(R u82 Z1107 82),(R u107 Z2102 107),Z3733,Z4152⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1319 82),(R (R Z2699 u100 100) u124 124),(R Z3926 u76 76)⟩,⟨Z692,Z1502,Z2966,Z4005⟩,⟨Z967,(R u34 Z1800 34),Z3493,(R Z4077 u124 124)⟩,⟨(R (R Z1176 u71 71) u95 95),(R Z2300 u61 61),Z3806,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R u1 Z408 1),Z1375,Z2762,Z3944⟩,⟨Z782,Z1533,(R Z3097 u44 44),Z4021⟩,⟨(R u82 Z1011 82),(R u34 Z1916 34),Z3553,(R Z4099 u124 124)⟩,⟨Z1211,(R u112 Z2359 112),Z3854,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1248,(R u34 (R u18 Z2557 18) 34),(R Z3895 u76 76)⟩,⟨Z518,Z1415,(R u127 (R u119 Z2843 119) 127),(R Z3966 u79 79)⟩,⟨(R u18 Z890 18),Z1643,(R u63 Z3269 63),Z4045⟩,⟨Z1072,Z2017,Z3620,Z4132⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),Z1283,Z2647,Z3914⟩,⟨Z633,Z1478,(R (R Z2934 u59 59) u61 61),Z3984⟩,⟨Z937,(R u98 (R u65 Z1694 65) 98),Z3432,(R Z4063 u124 124)⟩,⟨(R u82 Z1115 82),(R Z2115 u106 106),Z3741,(R Z4156 u124 124)⟩⟩,⟨⟨(R u7 Z309 7),(R u82 Z1328 82),(R (R Z2722 u55 55) u61 61),(R Z3932 u76 76)⟩,⟨Z701,Z1509,Z2972,Z4009⟩,⟨(R u18 Z974 18),Z1866,Z3500,Z4083⟩,⟨Z1187,(R (R Z2323 u111 111) u125 125),Z3816,Z1187⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1392 u95 95) u123 123),Z2778,Z3948⟩,⟨Z789,Z1538,(R Z3198 u61 61),Z4027⟩,⟨Z1027,(R u98 Z1932 98),Z3574,(R Z4104 u103 103)⟩,⟨Z1217,(R u112 Z2370 112),Z3862,Z1217⟩⟩⟩,⟨⟨⟨Z88,Z1259,(R u98 (R u82 Z2583 82) 98),Z3899⟩,⟨(R u107 Z558 107),(R (R Z1444 u76 76) u124 124),Z2859,(R Z3971 u79 79)⟩,⟨(R u82 Z906 82),(R Z1653 u95 95),Z3318,Z4049⟩,⟨(R u18 Z1081 18),(R u112 Z2051 112),Z3639,Z4144⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u18 Z1290 18),Z2655,(R Z3918 u76 76)⟩,⟨Z652,(R Z1494 u95 95),Z2948,Z3988⟩,⟨Z949,(R u98 Z1740 98),Z3460,(R Z4067 u103 103)⟩,⟨(R u7 Z1132 7),(R u34 Z2135 34),Z3784,(R Z4160 u124 124)⟩⟩,⟨⟨(R u7 Z317 7),Z1343,Z2736,(R Z3936 u76 76)⟩,⟨Z722,Z1515,Z2998,(R Z4013 u124 124)⟩,⟨(R u18 Z985 18),Z1898,Z3521,Z4091⟩,⟨Z1192,(R (R Z2328 u111 111) u125 125),Z3828,Z1192⟩⟩,⟨⟨(R u65 Z443 65),Z1398,Z2788,Z3954⟩,⟨(R u112 Z818 112),Z1542,Z3221,Z4031⟩,⟨Z1039,(R u98 Z1943 98),Z3582,(R Z4109 u103 103)⟩,⟨Z1224,(R u63 Z2398 63),Z3873,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1231,Z2488,Z3880⟩,⟨(R u65 Z452 65),Z1406,Z2799,(R Z3959 u124 124)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1606,(R (R Z3227 u125 125) u128 128),Z4036⟩,⟨Z1051,Z1959,Z3613,Z4125⟩⟩,⟨⟨(R u1 Z103 1),Z1267,(R (R Z2615 u55 55) u59 59),Z3905⟩,⟨Z619,Z1453,(R Z2883 u55 55),(R Z3977 u79 79)⟩,⟨(R u82 Z914 82),Z1659,Z3328,Z4055⟩,⟨(R u18 Z1094 18),Z2074,Z3684,(R Z4149 u124 124)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1305 18),Z2673,(R Z3923 u76 76)⟩,⟨(R Z665 u79 79),(R (R Z1499 u95 95) u125 125),(R Z2962 u123 123),Z3997⟩,⟨Z961,(R Z1768 u43 43),Z3488,Z4074⟩,⟨(R u119 Z1159 119),Z2276,Z3801,(R Z4165 u124 124)⟩⟩,⟨⟨(R Z403 u71 71),(R (R Z1367 u31 31) u59 59),Z2756,Z3941⟩,⟨Z778,Z1529,(R Z3093 u59 59),Z4018⟩,⟨(R u82 Z1007 82),(R u34 Z1910 34),Z3546,Z4096⟩,⟨Z1203,Z2349,Z3837,Z1203⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1242,Z2538,Z3884⟩,⟨Z513,Z1412,(R u127 (R u119 Z2834 119) 127),(R Z3963 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1629 u31 31),(R u63 Z3265 63),Z4042⟩,⟨Z1063,(R Z1979 u55 55),Z3617,Z4129⟩⟩,⟨⟨(R u65 Z128 65),Z1277,(R u119 Z2632 119),Z3911⟩,⟨Z630,(R (R Z1470 u31 31) u61 61),Z2912,Z3981⟩,⟨Z926,(R u34 (R u1 Z1669 1) 34),Z3339,Z4060⟩,⟨(R u82 Z1109 82),(R u107 Z2103 107),Z3735,Z4153⟩⟩,⟨⟨(R u7 Z302 7),(R u82 Z1322 82),Z2700,(R Z3927 u76 76)⟩,⟨Z694,Z1503,Z2968,Z4006⟩,⟨Z970,(R u34 Z1802 34),Z3495,Z4078⟩,⟨Z1182,(R Z2302 u61 61),Z3809,Z1182⟩⟩,⟨⟨(R u1 Z411 1),Z1381,Z2767,Z3945⟩,⟨Z783,Z1534,Z3177,(R Z4022 u103 103)⟩,⟨Z1021,(R u34 Z1917 34),Z3555,(R Z4100 u124 124)⟩,⟨Z1213,Z2363,Z3858,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1251,(R u34 (R u18 Z2560 18) 34),Z3896⟩,⟨Z524,Z1421,(R u127 (R u119 Z2847 119) 127),(R Z3967 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1644,(R u63 Z3271 63),Z4046⟩,⟨Z1074,Z2021,Z3632,Z4141⟩⟩,⟨⟨Z194,Z1285,Z2652,Z3915⟩,⟨Z634,Z1479,(R (R Z2935 u59 59) u61 61),Z3985⟩,⟨Z938,(R u98 (R u65 Z1695 65) 98),Z3451,Z4064⟩,⟨(R u82 Z1119 82),(R u34 Z2122 34),Z3756,Z4157⟩⟩,⟨⟨(R u7 Z310 7),(R u82 Z1329 82),(R (R Z2724 u55 55) u61 61),(R Z3933 u76 76)⟩,⟨Z705,Z1510,Z2977,Z4010⟩,⟨(R u18 Z981 18),Z1875,Z3505,Z4084⟩,⟨Z1189,(R (R Z2325 u111 111) u125 125),Z3817,Z1189⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1393 u95 95) u123 123),Z2779,(R Z3949 u103 103)⟩,⟨Z791,Z1539,(R Z3199 u61 61),Z4028⟩,⟨Z1032,(R u98 Z1936 98),Z3575,(R Z4106 u103 103)⟩,⟨Z1218,(R u112 Z2371 112),Z3864,Z1218⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1260,(R u98 (R u82 Z2586 82) 98),Z3900⟩,⟨(R (R Z559 u76 76) u79 79),(R (R Z1445 u76 76) u124 124),Z2871,(R Z3973 u79 79)⟩,⟨(R u82 Z907 82),(R (R Z1654 u95 95) u128 128),Z3321,Z4050⟩,⟨(R u18 Z1082 18),(R u112 Z2052 112),Z3641,Z4145⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1293 18),Z2656,(R (R Z3919 u76 76) u79 79)⟩,⟨Z653,(R (R Z1495 u95 95) u125 125),Z2958,Z3989⟩,⟨Z951,(R (R (R u98 (R Z1745 u66 66) 98) u100 100) u106 106),Z3462,Z4069⟩,⟨(R u7 Z1135 7),(R u108 (R u107 Z2198 107) 108),Z3787,Z4161⟩⟩,⟨⟨(R u7 Z318 7),Z1349,(R u119 Z2739 119),(R Z3937 u76 76)⟩,⟨Z723,Z1516,(R (R Z3015 u106 106) u124 124),(R Z4014 u124 124)⟩,⟨(R u82 Z997 82),(R Z1900 u103 103),Z3524,Z4092⟩,⟨Z1197,Z2329,Z3829,Z1197⟩⟩,⟨⟨(R u65 Z446 65),Z1399,Z2789,Z3955⟩,⟨(R u112 Z819 112),Z1546,Z3222,(R Z4032 u124 124)⟩,⟨Z1043,(R u98 Z1944 98),Z3589,(R Z4110 u103 103)⟩,⟨Z1225,(R u63 Z2402 63),Z3874,Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1235,Z2499,Z3881⟩,⟨(R Z483 u2 2),Z1407,Z2800,Z3960⟩,⟨(R u18 (R u1 Z838 1) 18),Z1617,(R Z3229 u128 128),Z4037⟩,⟨Z1052,(R u7 Z1965 7),Z3614,Z4126⟩⟩,⟨⟨(R u1 Z104 1),Z1268,(R (R Z2616 u55 55) u59 59),(R Z3906 u103 103)⟩,⟨Z621,Z1455,(R Z2884 u55 55),(R Z3978 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 (R u1 Z1663 1) 34),Z3333,Z4057⟩,⟨(R u18 Z1095 18),Z2083,Z3696,(R Z4150 u124 124)⟩⟩,⟨⟨Z288,(R u18 Z1306 18),(R (R Z2694 u100 100) u124 124),(R Z3924 u76 76)⟩,⟨(R Z666 u79 79),Z1500,(R (R Z2964 u123 123) u125 125),Z3998⟩,⟨Z963,(R u107 Z1792 107),Z3489,Z4075⟩,⟨(R u119 Z1162 119),(R Z2297 u61 61),Z3803,Z4166⟩⟩,⟨⟨(R Z404 u71 71),Z1369,Z2757,Z3942⟩,⟨Z779,Z1530,(R (R Z3094 u44 44) u59 59),Z4019⟩,⟨(R u82 Z1009 82),(R u34 Z1911 34),Z3547,Z4097⟩,⟨Z1205,(R u112 Z2357 112),Z3847,Z1205⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1245,Z2539,Z3885⟩,⟨Z515,Z1413,(R u127 (R u119 Z2837 119) 127),(R Z3964 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1630 u31 31),(R u63 Z3266 63),Z4043⟩,⟨Z1064,Z2011,Z3618,Z4130⟩⟩,⟨⟨(R u65 Z130 65),Z1280,(R u119 Z2633 119),Z3912⟩,⟨Z631,(R (R Z1471 u31 31) u61 61),Z2922,Z3982⟩,⟨Z935,(R u98 (R u65 Z1689 65) 98),Z3341,Z4061⟩,⟨(R u82 Z1113 82),(R u107 Z2106 107),Z3738,Z4154⟩⟩,⟨⟨(R u7 Z305 7),(R u82 Z1323 82),Z2710,(R (R Z3928 u76 76) u103 103)⟩,⟨Z695,Z1504,Z2969,Z4007⟩,⟨(R u18 Z971 18),(R u34 Z1811 34),Z3496,(R Z4079 u103 103)⟩,⟨Z1184,Z2309,Z3810,Z1184⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1389 u95 95) u123 123),Z2768,Z3946⟩,⟨Z785,Z1535,Z3194,Z4024⟩,⟨Z1023,(R u34 Z1922 34),Z3559,Z4101⟩,⟨Z1214,Z2365,Z3860,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1254,(R u34 (R u18 Z2561 18) 34),(R Z3897 u79 79)⟩,⟨Z529,Z1425,(R u127 (R u119 Z2850 119) 127),(R Z3968 u79 79)⟩,⟨(R u82 Z901 82),Z1646,(R u63 Z3273 63),Z4047⟩,⟨Z1076,Z2030,Z3633,Z4142⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1286,Z2653,(R Z3916 u124 124)⟩,⟨Z650,Z1481,(R (R Z2938 u59 59) u61 61),Z3986⟩,⟨Z941,(R u34 (R Z1729 u2 2) 34),Z3452,Z4065⟩,⟨(R u82 Z1120 82),(R u34 Z2125 34),Z3763,Z4158⟩⟩,⟨⟨(R u7 Z314 7),(R u82 Z1332 82),(R (R Z2726 u55 55) u61 61),(R Z3934 u76 76)⟩,⟨Z719,Z1512,Z2978,Z4011⟩,⟨(R u18 Z982 18),Z1886,Z3506,Z4087⟩,⟨Z1190,(R (R Z2326 u111 111) u125 125),Z3823,Z1190⟩⟩,⟨⟨(R u1 Z426 1),Z1394,Z2781,Z3951⟩,⟨Z794,Z1540,(R Z3200 u61 61),Z4029⟩,⟨Z1037,(R u98 Z1937 98),Z3578,(R Z4107 u103 103)⟩,⟨Z1222,(R Z2380 u106 106),Z3866,Z1222⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1262,(R u98 (R u82 Z2587 82) 98),Z3901⟩,⟨(R Z588 u44 44),(R (R Z1446 u76 76) u124 124),Z2872,(R Z3974 u79 79)⟩,⟨(R u82 Z909 82),(R (R Z1655 u95 95) u128 128),Z3324,Z4051⟩,⟨(R u18 Z1083 18),Z2053,Z3644,Z4146⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1297 18),Z2664,(R Z3920 u76 76)⟩,⟨Z654,(R (R Z1496 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),Z3992⟩,⟨Z952,Z1746,Z3463,Z4071⟩,⟨(R u7 Z1141 7),(R u108 (R u107 Z2200 107) 108),Z3789,Z4162⟩⟩,⟨⟨(R u7 Z320 7),(R (R Z1363 u31 31) u59 59),(R Z2751 u125 125),(R (R Z3938 u76 76) u124 124)⟩,⟨(R u7 Z735 7),Z1520,(R (R Z3017 u106 106) u124 124),Z4015⟩,⟨(R u82 Z998 82),(R Z1901 u103 103),Z3536,Z4093⟩,⟨Z1199,Z2335,Z3830,Z1199⟩⟩,⟨⟨(R u65 Z447 65),Z1400,Z2793,Z3956⟩,⟨(R u112 Z823 112),Z1547,(R (R Z3224 u125 125) u128 128),Z4033⟩,⟨Z1044,(R u98 Z1948 98),Z3591,(R Z4111 u103 103)⟩,⟨Z1226,(R u112 (R u108 Z2472 108) 112),Z3875,Z1226⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
