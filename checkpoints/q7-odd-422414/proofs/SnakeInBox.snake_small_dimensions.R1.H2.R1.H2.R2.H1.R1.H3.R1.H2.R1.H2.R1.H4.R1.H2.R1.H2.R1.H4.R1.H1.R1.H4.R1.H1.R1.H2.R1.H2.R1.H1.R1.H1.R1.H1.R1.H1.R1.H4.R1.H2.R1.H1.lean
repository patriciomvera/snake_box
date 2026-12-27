import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2076050 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12148170901) (lf 1612345848116068390) (lf 3473779)) (node (lf 954862087250813074) (lf 11658630518499183001628) (lf 13577380161132188794928) (lf 10469720092)) (node (lf 88859811120682653817520134) (lf 7315497035) (lf 1056889) (lf 15369453626)) (node (lf 26941189316623) (lf 5973401673) (lf 3227973) (lf 136355146301546))) (node (node (lf 13356032135) (lf 12416639143) (lf 66528037642281) (lf 3441023)) (node (lf 50031738724379) (lf 11806492703664302850080) (lf 1666395641519685682) (lf 639011)) (node (lf 11879653543) (lf 43435743043599) (lf 3326217) (lf 16643981376)) (node (lf 62125695688721) (lf 51133398278219) (lf 3473751) (lf 62125695688721))) (node (node (lf 9887652997286160605194) (lf 66524816023577) (lf 1925227) (lf 126453501706256)) (node (lf 35736342700049) (lf 47834057990151) (lf 136905641320629) (lf 102266258800686)) (node (lf 102816082665643) (lf 131955422757064) (lf 3162407) (lf 16643981390)) (node (lf 1080961228892078224) (lf 121510263619740) (lf 3539297) (lf 1080961228892078224))) (node (node (lf 114358941221000) (lf 32439015923739) (lf 16175177963) (lf 10201374744)) (node (lf 1417385) (lf 14027399305) (lf 136905574121688) (lf 12214452278)) (node (lf 3288702989) (lf 14564368595) (lf 3391803) (lf 15435874405)) (node (lf 133603213631667) (lf 133606435250403) (lf 3506539) (lf 133603213631667)))) (node (node (node (lf 1204363) (lf 16443187381) (lf 127558852821190) (lf 3309941)) (node (lf 1499289) (lf 12685107373) (lf 132506789224625) (lf 128653330300956)) (node (lf 127005875314855) (lf 100344827939109294114947084) (lf 1056833) (lf 133053390143546)) (node (lf 1360112928808026126) (lf 66526426882073) (lf 3162439) (lf 1360112928808026126))) (node (node (lf 92919001391241) (lf 35737953558581) (lf 136905372803303) (lf 83572547584016)) (node (lf 1286173) (lf 811075) (lf 133605898215603) (lf 737315)) (node (lf 12416589993) (lf 1504245711217672206) (lf 3457297) (lf 15704342595)) (node (lf 62126769446929) (lf 1558296054712647754) (lf 3359067) (lf 62126769446929))) (node (node (lf 95118293082253) (lf 136901614297257) (lf 1630361895557480490) (lf 136349106503696)) (node (lf 10625612834976674545680) (lf 5436416071) (lf 16712114357) (lf 11677646894)) (node (lf 129205167038635) (lf 63228026216531) (lf 3457327) (lf 15435874390)) (node (lf 63225878454323) (lf 8657772625) (lf 3359079) (lf 63225878454323))) (node (node (lf 936845489248239752) (lf 1414162721943142426) (lf 15906726061) (lf 131951596797976)) (node (lf 1876141) (lf 1663051) (lf 136904768684216) (lf 15369420854)) (node (lf 12684992683) (lf 16443449557) (lf 3522875) (lf 16107044965)) (node (lf 8929043885775664726162) (lf 1876069) (lf 3309933) (lf 8929043885775664726162)))) (node (node (node (lf 1105927) (lf 1499191) (lf 127008761233574) (lf 3424633)) (node (lf 1253401) (lf 851282596235411612) (lf 132506722107568) (lf 11677319203)) (node (lf 6715398561535624495238) (lf 14832771277) (lf 3293443) (lf 704576)) (node (lf 11812593830) (lf 5973286937) (lf 3359055) (lf 11812593830))) (node (node (lf 1812045835) (lf 66524816023607) (lf 136904835915945) (lf 100065222246416)) (node (lf 103364630315148) (lf 1876169) (lf 133605831098546) (lf 15704342563)) (node (lf 15637749897) (lf 7583965263) (lf 3375389) (lf 704590)) (node (lf 132503030849705) (lf 1810525) (lf 3490139) (lf 132503030849705))) (node (node (lf 43433863536651) (lf 833265998702641304) (lf 129758144315562) (lf 95667712540696)) (node (lf 811043) (lf 7047094345) (lf 2039929) (lf 126455514972206)) (node (lf 129205167022219) (lf 133604958691475) (lf 3359031) (lf 16643981398)) (node (lf 63225878437907) (lf 1585337443753328672) (lf 3506535) (lf 63225878437907))) (node (node (lf 12013707411) (lf 12617998506) (lf 132507057627309) (lf 10940022812)) (node (lf 30239724216359) (lf 58829979607051) (lf 15906611389) (lf 133053121708086)) (node (lf 11879686285) (lf 48934106587207) (lf 3375425) (lf 16643981413)) (node (lf 3825639475) (lf 958565) (lf 3441009) (lf 3825639475)))) (node (node (node (lf 4765048839) (lf 170428060852262) (lf 62129454243881) (lf 3416479)) (node (lf 14563877001) (lf 35737953509409) (lf 64329148555315) (lf 12482723875)) (node (lf 3288670247) (lf 15906480269) (lf 3482023) (lf 15435874368)) (node (lf 62125695688749) (lf 136903761928345) (lf 3162451) (lf 62125695688749))) (node (node (lf 2885902347) (lf 35737953542169) (lf 136904835670185) (lf 9664380944)) (node (lf 35736342732825) (lf 125358554317000) (lf 13724904574675183108148) (lf 16241680498)) (node (lf 58827831894059) (lf 7583965257) (lf 3227941) (lf 15435874382)) (node (lf 797232803100295312) (lf 6241820701) (lf 3440993) (lf 797232803100295312))) (node (node (lf 82209907429036952849072136) (lf 1116994424494424216) (lf 62129722712109) (lf 10201096216)) (node (lf 1859747) (lf 14564270279) (lf 13872528070710125068344) (lf 136351119769646)) (node (lf 1417261) (lf 7852433491) (lf 3506487) (lf 15704342618)) (node (lf 102816485367955) (lf 63229100089443) (lf 3342697) (lf 102816485367955))) (node (node (lf 86321931657363) (lf 35738222026797) (lf 62129722499121) (lf 10469507100)) (node (lf 56628003266567) (lf 13691871370) (lf 15839494332) (lf 12482887738)) (node (lf 8707709976289488486540) (lf 188022327492678) (lf 3522881) (lf 133056342933606)) (node (lf 7852204085) (lf 2007269) (lf 3539313) (lf 7852204085))))) (node (node (node (node (lf 1138823) (lf 16443154611) (lf 1612345298024710182) (lf 3506547)) (node (lf 954862087519248530) (lf 103916399665309) (lf 13577380161131920359472) (lf 10469810204)) (node (lf 100617059377319) (lf 6241787981) (lf 8658034753) (lf 126456320278586)) (node (lf 1360113478899417126) (lf 8120901719) (lf 3260741) (lf 133057014022256))) (node (node (lf 9740205152083657170950) (lf 12282388647) (lf 108807456308923179341512744) (lf 3473791)) (node (lf 50031738707987) (lf 581699) (lf 1666395090623021106) (lf 1335374)) (node (lf 12416524455) (lf 1504246261309063238) (lf 3244301) (lf 639043)) (node (lf 62126769446957) (lf 51133398278171) (lf 3490135) (lf 62126769446957))) (node (node (lf 86321394720907) (lf 94300641405253634983526424) (lf 1630362445917470794) (lf 128652524994576)) (node (lf 2214797329) (lf 98531217821732469624815622) (lf 16443662549) (lf 11677466670)) (node (lf 96218878664843) (lf 114912656949392) (lf 3326247) (lf 737366)) (node (lf 1466419) (lf 6241853521) (lf 3162467) (lf 1466419))) (node (node (lf 936845489248239752) (lf 1414163272303001642) (lf 132507057873101) (lf 15369175064)) (node (lf 1482921) (lf 15638143177) (lf 136905574121656) (lf 12214517814)) (node (lf 7315267629) (lf 14832804051) (lf 3440955) (lf 15436914790)) (node (lf 133602945163411) (lf 1053968771944571042) (lf 3539307) (lf 133602945163411)))) (node (node (node (lf 1335435) (lf 16443220149) (lf 127558852821158) (lf 3342709)) (node (lf 1499283) (lf 12685107357) (lf 132506990739664) (lf 131951865233436)) (node (lf 100617059360903) (lf 14027432139) (lf 3162371) (lf 136351925076026)) (node (lf 97318524510375) (lf 8120901717) (lf 3342663) (lf 97318524510375))) (node (node (lf 110511187435657) (lf 31339772813337) (lf 132506789404873) (lf 85771570872336)) (node (lf 85837127663781805736280084) (lf 11953940565911115726914) (lf 134156727894226) (lf 1335386)) (node (lf 11879653513) (lf 1712209) (lf 3490065) (lf 16107044931)) (node (lf 97318524526737) (lf 1558296054712647706) (lf 3391835) (lf 97318524526737))) (node (node (lf 112710479126669) (lf 136901614297241) (lf 130307900334251) (lf 85772107743256)) (node (lf 319523) (lf 5973286983) (lf 136905641074869) (lf 11677679662)) (node (lf 102816082649227) (lf 50033618214931) (lf 3506479) (lf 15704342614)) (node (lf 32439284424723) (lf 5973352481) (lf 3408231) (lf 32439284424723))) (node (node (lf 3422773267) (lf 103916399648939) (lf 130307900154029) (lf 133051108442136)) (node (lf 1876149) (lf 50033081294923) (lf 1121530463204868280) (lf 126456051843126)) (node (lf 11611234445) (lf 16443482325) (lf 3277117) (lf 16108003440)) (node (lf 8929061900174174208146) (lf 827491) (lf 3342701) (lf 8929061900174174208146)))) (node (node (node (lf 4764803079) (lf 31339772796967) (lf 1908841) (lf 3449251)) (node (lf 48932092846089) (lf 35738222010417) (lf 1085497268139327664) (lf 11678277678)) (node (lf 8486285992611741450374) (lf 15906513101) (lf 3326211) (lf 737344)) (node (lf 11745444006) (lf 8120901657) (lf 3440975) (lf 11745444006))) (node (node (lf 1812062219) (lf 31339772715033) (lf 136905372803273) (lf 102264245534736)) (node (lf 120956816359564) (lf 1745101) (lf 2007157) (lf 15704809578)) (node (lf 8560118009301034123400) (lf 5436465169) (lf 3326241) (lf 737358)) (node (lf 132503030849681) (lf 6241869909) (lf 3539291) (lf 132503030849681))) (node (node (lf 43433863536647) (lf 1116994424628740264) (lf 129207784521898) (lf 100065759117336)) (node (lf 1368227) (lf 7047159881) (lf 66527500640313) (lf 128654538260526)) (node (lf 6862972516324592599178) (lf 14228807826) (lf 3408183) (lf 827482)) (node (lf 92487031319405306755432466) (lf 1585337443753263136) (lf 3539303) (lf 92487031319405306755432466))) (node (node (lf 1466515) (lf 12550815914) (lf 15906480301) (lf 95667980976156)) (node (lf 56628003282983) (lf 99740291233316286277107722) (lf 16376496348) (lf 136351656640566)) (node (lf 15906250925) (lf 1540279456911474758) (lf 3440961) (lf 16644874360)) (node (lf 4094074931) (lf 1876195) (lf 3457393) (lf 4094074931)))) (node (node (node (lf 11208302727) (lf 170427993702438) (lf 66527500755017) (lf 3359103)) (node (lf 972878684850651272) (lf 11806492703664571351088) (lf 64329148424243) (lf 12483584058)) (node (lf 3825541159) (lf 44535523139655) (lf 3514795) (lf 15704342592)) (node (lf 35737416622121) (lf 119311240331416) (lf 3359063) (lf 35737416622121))) (node (node (lf 11476770955) (lf 66524816023605) (lf 8855486620552901755048) (lf 9664413712)) (node (lf 2214830105) (lf 1630279) (lf 13724918087123332661300) (lf 16643981347)) (node (lf 58827026554891) (lf 7583965201) (lf 3260709) (lf 15704342606)) (node (lf 1080961229026328744) (lf 6241755165) (lf 3473761) (lf 1080961229026328744))) (node (node (lf 97316510998665) (lf 1531963) (lf 13429734148749317144620) (lf 10201186328)) (node (lf 10773348927599370633250) (lf 15638012103) (lf 13872528070709319761976) (lf 102266795671606)) (node (lf 4094009387) (lf 6241853525) (lf 3522871) (lf 16107044954)) (node (lf 133603213615283) (lf 106993846205060452603936802) (lf 3391851) (lf 133603213615283))) (node (node (lf 99516339626131) (lf 35738222026781) (lf 62129454063665) (lf 10469531676)) (node (lf 56628540137479) (lf 1679437) (lf 134156258083004) (lf 12482953274)) (node (lf 1433647) (lf 1777753) (lf 3547567) (lf 136354877866086)) (node (lf 7852236853) (lf 1892455) (lf 3359091) (lf 7852236853))))) (node (node (node (node (lf 1204359) (lf 12685090997) (lf 128108608643239) (lf 3539315)) (node (lf 1253523) (lf 12685107381) (lf 132507057856721) (lf 15369207836)) (node (lf 96218610196615) (lf 5436448781) (lf 1056881) (lf 128655343566906)) (node (lf 1360113478899417102) (lf 5973401625) (lf 3293509) (lf 136355548954736))) (node (node (lf 84122371432583) (lf 101167352135846) (lf 108807751456828358694338600) (lf 3506559)) (node (lf 50031738707979) (lf 614467) (lf 134706483716275) (lf 704547)) (node (lf 11342766217) (lf 1504246261309063182) (lf 3162383) (lf 704579)) (node (lf 35737416572945) (lf 51133398212635) (lf 3539287) (lf 35737416572945))) (node (node (lf 112709673787531) (lf 101717107974297) (lf 1630362445917470762) (lf 131951059927056)) (node (lf 4362346521) (lf 13423403142) (lf 16443662517) (lf 11677491246)) (node (lf 129204361732267) (lf 1728595) (lf 3309867) (lf 827478)) (node (lf 32439284441139) (lf 6241853473) (lf 3309923) (lf 32439284441139))) (node (node (lf 114361021636748) (lf 1414163272303001626) (lf 132507057873069) (lf 126454038577176)) (node (lf 1876137) (lf 14564270217) (lf 136905573990584) (lf 12214550582)) (node (lf 7315365933) (lf 16443416787) (lf 3473723) (lf 15704342629)) (node (lf 133603213598867) (lf 1089997568963535010) (lf 3178861) (lf 133603213598867)))) (node (node (node (lf 1335443) (lf 16443154581) (lf 1044962122311188646) (lf 3252619)) (node (lf 1499271) (lf 12685058205) (lf 132506990739632) (lf 133051376877596)) (node (lf 127005875364007) (lf 14832738507) (lf 3187075) (lf 548928)) (node (lf 96768768688294) (lf 5973385241) (lf 3162443) (lf 96768768688294))) (node (node (lf 900803498022609030) (lf 35737953558569) (lf 132506789404841) (lf 10939924496)) (node (lf 85837127663781805736280076) (lf 1679561) (lf 134156727894194) (lf 15435874339)) (node (lf 15637815465) (lf 5436465229) (lf 3244315) (lf 16241279043)) (node (lf 132503030849709) (lf 1558296054712582170) (lf 3440987) (lf 132503030849709))) (node (node (lf 918828892453707914) (lf 136901614280857) (lf 129758144512202) (lf 10200834072)) (node (lf 352291) (lf 7047028807) (lf 16443416757) (lf 11677769774)) (node (lf 129205167055019) (lf 63228026183699) (lf 3522863) (lf 16107044950)) (node (lf 63225878470707) (lf 1585337443753328720) (lf 3424615) (lf 63225878470707))) (node (node (lf 5570256915) (lf 103366643826858) (lf 16175177933) (lf 136349643374616)) (node (lf 1026919682631073954) (lf 58829979639883) (lf 16443613405) (lf 128655075131446)) (node (lf 15906218155) (lf 14832803989) (lf 3326269) (lf 16241279077)) (node (lf 8929061901273685835922) (lf 860261) (lf 3285391) (lf 8929061901273685835922)))) (node (node (node (lf 2617368583) (lf 1396146674501828646) (lf 66528037642343) (lf 3187075)) (node (lf 10268876937) (lf 35738222010401) (lf 1990771) (lf 12214255651)) (node (lf 8486322021408760414342) (lf 14027432077) (lf 3350935) (lf 827456)) (node (lf 1450033) (lf 103972048106303450790821912) (lf 3457359) (lf 1450033))) (node (node (lf 2885804043) (lf 66524279136297) (lf 136905372803241) (lf 9664200720)) (node (lf 120958896808084) (lf 1876173) (lf 66528306159701) (lf 16107044899)) (node (lf 1400875) (lf 62127843434513) (lf 3178789) (lf 827470)) (node (lf 132503030833297) (lf 6241869901) (lf 3318163) (lf 132503030833297))) (node (node (lf 9961448974183116652550) (lf 1116994424628740248) (lf 1941613) (lf 102264782405656)) (node (lf 1400995) (lf 5973286921) (lf 13872528070710125199448) (lf 131953073193006)) (node (lf 8633859947400709554314) (lf 5973385299) (lf 3424567) (lf 1876058)) (node (lf 102816619602099) (lf 1585337443484827680) (lf 3211625) (lf 102816619602099))) (node (node (lf 1728659) (lf 1548349) (lf 8855504637150434525356) (lf 100066027552796)) (node (lf 30239724199943) (lf 129206375243915) (lf 16376496316) (lf 12482773050)) (node (lf 15906349229) (lf 188022394642514) (lf 3473729) (lf 128658296356966)) (node (lf 7852171315) (lf 1908965) (lf 3482023) (lf 7852171315)))) (node (node (node (lf 1368199) (lf 101717107957927) (lf 66527500754985) (lf 3383707)) (node (lf 32437539397651) (lf 11806492703664571351072) (lf 1666395641519816786) (lf 524323)) (node (lf 7046832169) (lf 44535523139599) (lf 3547567) (lf 16107044928)) (node (lf 35737416622097) (lf 136354006204568) (lf 3408215) (lf 35737416622097))) (node (node (lf 13624500363) (lf 35737953443865) (lf 9150634525732254580904) (lf 9664503824)) (node (lf 2214830097) (lf 47834058006599) (lf 16712114419) (lf 16644333688)) (node (lf 58827831861259) (lf 132505178579089) (lf 3309861) (lf 16107044942)) (node (lf 1080961229026328720) (lf 14832803997) (lf 3490145) (lf 1080961229026328720))) (node (node (lf 114910844559501) (lf 33539064487979) (lf 13429720636300764741676) (lf 10201251864)) (node (lf 1417379) (lf 14564335817) (lf 136905641238745) (lf 12214337590)) (node (lf 7315234859) (lf 5973385237) (lf 3309881) (lf 16241279066)) (node (lf 133602810945683) (lf 106994141352965631956762658) (lf 3441003) (lf 133602810945683))) (node (node (lf 99516339658901) (lf 35738221977629) (lf 13577380161132188991568) (lf 10469621788)) (node (lf 88858040197222780681601030) (lf 5436448843) (lf 3129472) (lf 12482986042)) (node (lf 26941189349415) (lf 5973401685) (lf 3178821) (lf 131957099724906)) (node (lf 12416622771) (lf 1612345848116297798) (lf 3391859) (lf 12416622771))))) (node (node (node (node (lf 1335431) (lf 12416622741) (lf 128108608413863) (lf 3277173)) (node (lf 1253511) (lf 103916399599773) (lf 132507057856689) (lf 126454307012636)) (node (lf 127005338443943) (lf 7315628109) (lf 8657969217) (lf 131953878499386)) (node (lf 1360113478899384334) (lf 48934106505241) (lf 3342661) (lf 136355683172466))) (node (node (lf 92918464454791) (lf 1515577) (lf 108807751488355205353373736) (lf 3539327)) (node (lf 10404224881745549475850) (lf 680003) (lf 134706483585203) (lf 1335382)) (node (lf 15637749927) (lf 1504246261309030414) (lf 3375377) (lf 737347)) (node (lf 62126769446953) (lf 50033349713947) (lf 3211609) (lf 62126769446953))) (node (node (lf 95118293049483) (lf 136901614297269) (lf 1630362445917274154) (lf 133050571571216)) (node (lf 4362346513) (lf 1646665) (lf 16712114389) (lf 11677581358)) (node (lf 102815948431499) (lf 50033618231379) (lf 3359023) (lf 1876054)) (node (lf 63225610018867) (lf 6241787937) (lf 3342691) (lf 63225610018867))) (node (node (lf 114361021636744) (lf 1414163272302936090) (lf 15906726093) (lf 128653061865496)) (node (lf 1482925) (lf 15638012041) (lf 1121530463204868280) (lf 12214640694)) (node (lf 11879686315) (lf 14832836821) (lf 3506491) (lf 15705350250)) (node (lf 6863008549520194945170) (lf 1089999767986790562) (lf 3244397) (lf 6863008549520194945170)))) (node (node (node (lf 89070240874630) (lf 9002857885867424759956) (lf 127558852591782) (lf 3375481)) (node (lf 100065759871110) (lf 12684992669) (lf 132506990543024) (lf 136349911810076)) (node (lf 127005338427527) (lf 15906480331) (lf 3227907) (lf 639040)) (node (lf 11812593834) (lf 8120901705) (lf 3391821) (lf 11812593834))) (node (node (lf 900812294652502150) (lf 35737953558553) (lf 136904835915977) (lf 95667175669776)) (node (lf 121508719730829) (lf 1745097) (lf 134156727763122) (lf 15436374118)) (node (lf 15637881001) (lf 5436465225) (lf 3326235) (lf 16643981379)) (node (lf 97318524493969) (lf 1558295504352788506) (lf 3473755) (lf 97318524493969))) (node (node (lf 43433863553039) (lf 136901614182553) (lf 129758144512170) (lf 10939990040)) (node (lf 417827) (lf 5973352521) (lf 9150688575524852891828) (lf 15369355310)) (node (lf 129204361715851) (lf 102158438002440724053245970) (lf 3162419) (lf 16241279062)) (node (lf 63225610002451) (lf 1585317652275527712) (lf 3457383) (lf 63225610002451))) (node (node (lf 1220755) (lf 12617998514) (lf 16175177901) (lf 10469269532)) (node (lf 1368103) (lf 50033081278475) (lf 16443613373) (lf 131953610063926)) (node (lf 12685025453) (lf 16443416725) (lf 3350935) (lf 16242221170)) (node (lf 1482805) (lf 893029) (lf 3375473) (lf 1482805)))) (node (node (node (lf 4764852231) (lf 170428060852274) (lf 62129454243913) (lf 3219847)) (node (lf 12416393353) (lf 35738221944865) (lf 64329148555347) (lf 12215148598)) (node (lf 1384489) (lf 15906611405) (lf 3449251) (lf 1876032)) (node (lf 35737416622125) (lf 136903762026649) (lf 3490127) (lf 35737416622125))) (node (node (lf 5033287691) (lf 66524279136281) (lf 132506789159081) (lf 9664315408)) (node (lf 120958896808076) (lf 1876181) (lf 66528306159669) (lf 16241279011)) (node (lf 32438747504683) (lf 7583965261) (lf 3195173) (lf 1876046)) (node (lf 132503030800529) (lf 6241869853) (lf 3375457) (lf 132503030800529))) (node (node (lf 1187857) (lf 1116994424628641944) (lf 62129722712141) (lf 10201071640)) (node (lf 1466531) (lf 14027399367) (lf 13872528070710125199416) (lf 133052584837166)) (node (lf 8633913990596238000266) (lf 6241820755) (lf 3473719) (lf 15435874394)) (node (lf 133602945179827) (lf 1859683) (lf 3309929) (lf 133602945179827))) (node (node (lf 14161436819) (lf 35738222026805) (lf 1974385) (lf 102265050841116)) (node (lf 56628540203047) (lf 15705145547) (lf 16376365244) (lf 12482797626)) (node (lf 15906218125) (lf 188022394642502) (lf 3506497) (lf 131956831289446)) (node (lf 4094107701) (lf 1941733) (lf 3506545) (lf 4094107701)))) (node (node (node (lf 1630343) (lf 12416639155) (lf 66528037642313) (lf 3408255)) (node (lf 32437539397643) (lf 11806492703664571285536) (lf 1666395641519816754) (lf 1335360)) (node (lf 7046897705) (lf 44535523106831) (lf 3383707) (lf 16241279040)) (node (lf 62126769446959) (lf 136354006106264) (lf 3424599) (lf 62126769446959))) (node (node (lf 111062084059275) (lf 66524816023593) (lf 9150666052578913616040) (lf 15369109520)) (node (lf 4362346525) (lf 56630687948871) (lf 136905641320661) (lf 100067235512366)) (node (lf 90067113590792198824411146) (lf 132505178546321) (lf 3326245) (lf 16241279054)) (node (lf 1080961229026295952) (lf 14832738461) (lf 3514795) (lf 1080961229026295952))) (node (node (lf 96766755176584) (lf 33539064422427) (lf 13429734148748914294828) (lf 10201284632)) (node (lf 1482915) (lf 15638077641) (lf 136905641238713) (lf 12214362166)) (node (lf 4094042157) (lf 7852499029) (lf 3359035) (lf 16643981402)) (node (lf 102816619585683) (lf 106994141370980030466244642) (lf 3457387) (lf 102816619585683))) (node (node (lf 117108525703317) (lf 11658617006051033448476) (lf 13577380161132188991536) (lf 10469687324)) (node (lf 88859811084653856798556166) (lf 6241755211) (lf 8658034801) (lf 12483076154)) (node (lf 26941189349391) (lf 48934106603545) (lf 3195205) (lf 133056611369066)) (node (lf 12685058227) (lf 1612345848116297766) (lf 3424627) (lf 12685058227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0a3c4c3ef08b9 0x18d20d0c1a10352 0x1e2e0d0862f033e 0x1d043c6c3310645) (w 0xb7415c478f8f0a 0x1e4e30e85c88f23 0x15e23cac61d0ae1 0x1e5e15085798a3a)) (q (w 0x15cc3ccc6130c21 0x1e7615084d70f37 0x1e7e30886130be1 0x151a3d0c3e10811) (w 0x184c2dc47a38c3a 0xf543d3c6110f4b 0x1eae20a84d48f53 0x1eb628f861b09f9))) (q (q (w 0x186a3d7c61d0b6d 0x13f42db87b18c3a 0x183a3dac3d50f67 0x10543d583fd0f26) (w 0x157e30e855e8f27 0x36c2c285b50a79 0x31c1ea47b78556 0x173e28c85ce8f73)) (q (w 0x1ec430747bb8806 0x1eac3dec4fd0f63 0x1f0630784d68f7f 0x10fa2a3c7950a8d) (w 0xc2c3c847c3824e 0x186c30e85ee8f8b 0x1f2630685e68f8f 0x1f2e06d845d0a72)))) (q (q (q (w 0xaac22e87c90b01 0x14ae2df852a8f93 0x60a3e6c14d0325 0x4d413847cf81ee) (w 0x1f4e0f0826c8fa3 0x1a2a3eac19f0541 0x13f23ebc75b076e 0x147431347d98c4a)) (q (w 0x9ec34547db89fa 0x1f7e0f2826e8fbb 0x120a3f0c1390309 0x17bc15083d509a6) (w 0x3a3f1c5710b6e 0x153a3f2c0d703ca 0x8c410a454f8c2a 0x1fa600d802e8fcf))) (q (q (w 0x5143f5c1ad031d 0x1fbe0fe81e68fdb 0x1fc60b4816d09e9 0xa74131855f0ae1) (w 0x1fd6230848a8fe7 0x12ba3fbc10d0815 0xa2c37a47f9897a 0x1ff6353800e8ff7)) (q (w 0x15dc3ffc5bf0b79 0x1652401c3d31003 0x16fc2cb45958bea 0x155628b85548b2f) (w 0x16dc402c61d0b51 0x202628d8566900f 0x16c22b0c6190ac1 0x1aac00748099012))))) (q (q (q (q (w 0x202e401829e8d57 0x3a34fc69f001d 0x188427e469b8d36 0x1f6e3ed855a8c43) (w 0x1522406c10d0319 0x18742a8480f8a32 0x1562408c5710aa3 0xfe427948138a36)) (q (w 0x184c2cf481587ee 0x206630e859a902f 0x188a34bc697001d 0x152627e85490bea) (w 0x14742a6481b830e 0x207640b85928a9b 0x1c4437182310ea1 0x1b8c1c186f2903f))) (q (q (w 0x208e40c85b69043 0xf4a412c7950b35 0x3b228dc51b0b7a 0xaaa353c7470d4e) (w 0xfe427a48278afa 0x145429f482987ee 0x504138451581b6 0x20ae2cd83768a7f)) (q (w 0x1dc2416c4bd09c9 0xa7a417c3ed09ae 0x5340c648319002 0x9942b085529067) (w 0x12f425648358436 0x20e61f0844e906f 0x16aa2c8c61d0b21 0xeac2ce85ab8c32)))) (q (q (q (w 0x20f62e684009077 0x20f241fc4bd09c1 0x10a43a445178a2e 0x11b4247483d8e9a) (w 0x142428087209083 0x2116086840e9087 0x1d5a423c10d0325 0x212e3bc88498692)) (q (w 0x13f414f87950c35 0x213e349800e909b 0x44a351c6a3001d 0xb7c21e411381a6) (w 0x1892428c48f091a 0xfe427146258b7e 0xb8c248485387ea 0x14642f9485585ba))) (q (q (w 0x1b241c186d890af 0x5a40ba845090b3 0x95c071825490b7 0x95e0ce82a084ab) (w 0x17a42ec6130bfd 0x18742fd485f8076 0x218e097885090c3 0x21960fe820504dd)) (q (w 0x14d4433c6150a15 0x135a434c0db0002 0xe4c26c486b8826 0x21be30c85fc90db) (w 0x100c2fe86190b95 0x151c14f45cb8946 0x142c0004547830a 0x59c0ab450b8a1a)))))) (q (q (q (q (q (w 0x8bc118866c8a1b 0x1c2c09c86d88bfb 0x1afc11886c290e3 0x21d607b821890e7) (w 0x21b228ec51d0ad1 0x3dc2014569846e 0x3641f983e490db 0x123c16f834287cb)) (q (w 0x8c41504877891a 0x21ee230844e90f3 0x13ca28cc5190ae9 0x14642f9487d8966) (w 0x12cc13a84f68a33 0x21fe23084f28be7 0x13da408c811042d 0x115443e48818406))) (q (q (w 0xec425984f69107 0x221e2fa85de910b 0x222627c820b09e5 0x222e0b4816f031d) (w 0x992446c121031d 0x4e4223488f839a 0x176e30c85da9123 0x12cc27a48938aa6)) (q (w 0x225e22a84f8912b 0x17762ff86130bb9 0x122a2ffc51d04c5 0x115424548998856) (w 0x22761b584f89137 0x16662be86150b31 0x13da2c6c6150b19 0x124438e489f898e)))) (q (q (q (w 0x1b540ce86449143 0x17ba451c17b033e 0x8dc39048a59032 0x173630985cc914f) (w 0x10f2454c3670571 0x10f6245848f025a 0x22ae1b482e50571 0x1272456c16f0521)) (q (w 0x6f228fc51f0bf6 0x9ca0dec1bf01c2 0x104c27441bf8386 0x22be0fe82508bf7) (w 0x1384272812f0875 0x22ce0a781929163 0x3a45ac887088d 0x17c4241464f8c9e))) (q (q (w 0x4433857c8be3 0x72c434457d8556 0xf5c2564867838a 0x22e60f08272916f) (w 0x13e245dc1950925 0xda427948bd84ea 0x230607b8748917f 0x230e3a180a10cfd)) (q (w 0xb121f1c3f307c5 0x20c41e848c585b2 0x231e19d83d49063 0x12aa2fbc5bf0bed) (w 0x4bc27248c986d6 0x78425848cb89c2 0x13f43d884d8919b 0x233e3d983d08f63))))) (q (q (q (q (w 0xea4468c5ab0c3d 0xbbc2be48d389fa 0xb5c20748d585d6 0x5d407648d785be) (w 0x139446584f3040a 0x1b941a486e291b3 0x2376214849091b7 0x237e1bb882307a9)) (q (w 0x23861a583470af9 0x654471c4130921 0x239612082a109b6 0xea42ef85f50b5d) (w 0x3b22efc2ed0892 0x43c083800f0286 0x80c105826c91cf 0xe4c3d484da91d3))) (q (q (w 0x22340c947a9882a 0xeac40383d0911b 0x12742df8602900f 0x17dc2de48eb8b62) (w 0x105c19c847c8b7b 0x23b63ed82168bef 0x1b0a409c8130b45 0x118436a48ef818e)) (q (w 0x237a479c41511e3 0x2fc36148ef91de 0x7f423280ec91eb 0x23de27288cb1162) (w 0xf4247cc4ff11e1 0x23c22cfc59f0f4a 0xcc423e47a58a0a 0x23f61db88ce91f7)))) (q (q (q (w 0xff247ac8f50ce5 0x102a479c5d111e6 0x12aa47fc109085a 0xf52480c3e10986) (w 0xcc436a4903865e 0x18742db846107aa 0x241636384fd0c36 0x20ae2db861d1055)) (q (w 0x189627e86250b45 0x242615f890786ee 0x19ca30fc61f09f9 0x13dc485c3b70516) (w 0x243e06286c2921b 0xdec1cb8651120a 0x1a4c25f84af11ee 0xec448648f78d9e))) (q (q (w 0x161e2c382aa920b 0x168c1bb490d865a 0x12ac1eb88f30b7e 0x1b1c36482bf0986) (w 0x1b4447b86d910b2 0x237a3d2c9010f4a 0x1ebc1e648df818a 0x16fc2d1461b8c36)) (q (w 0x23ce0a887e48b47 0x9a447bc51d0c4d 0x1e7c23e491189fa 0x1b4436a84150f56) (w 0x156e2bd855a8f3f 0x233a2bdc23711d9 0xcc43cf4913818a 0x156c10d479f8daa))))))) (q (q (q (q (q (q (w 0x245e1988480922b 0x2466112801d0225 0x1b3c3d284670571 0x11f445283728f4b) (w 0x22962828331057e 0x1b1a3e3c7c709f9 0x1b6442c8415114a 0xae41b083651162)) (q (w 0x115436786c908ce 0x1b5436887a5068a 0x246e20a83fc914b 0x229248ec81706e9) (w 0x48c27448a588c2 0x2486218840b123f 0x10c4491c1090815 0x13040eb84ac924b))) (q (q (w 0xd8c46c84f6924f 0x119c25e82b906c2 0x1a4c36787a511b3 0x16062c082aa9253) (w 0xb12495c5b70799 0x1024496c40b0042 0x10243e18410925f 0xcc4209847c8f87)) (q (w 0x18742f786c7125e 0x1b2442c83730b36 0x1b543d2834508aa 0xf8449487c30576) (w 0x13822cdc6cf114a 0x11842cd48a58852 0x23e446c86d88b37 0x1e9436786930b36)))) (q (q (q (w 0x1e9625e84aa8b37 0x114246cc4bd09e5 0x18ba47cc13505d2 0x20ac1e64929818e) (w 0x24c619882bf1057 0x12ba499c1270875 0x1b1a49ac4c103ae 0x22c41d8837b1262)) (q (w 0x141436484bd11b2 0x1b5436786d10b36 0x16162c282aa9163 0x17c2498c3d70955) (w 0x184422e861302c6 0x185426a879f0bca 0xf7c25585c30966 0x1b3434886c507ae))) (q (q (w 0x105427f8441092a 0x117636a83310da2 0xf342f2c3b109e5 0x1724259861d0b6e) (w 0x105427f83fd0f26 0x17c636a83310da2 0x17c2308c3b110f9 0x117636382bf08ba)) (q (w 0x1352309c1630f91 0x216422e461d8f4e 0x1b2436c82fb0da2 0x166c36782b91162) (w 0x1e4e19e848e88bb 0x3b230dc61b09f9 0x7fc42d848b086a 0x12bc27a830d0622))))) (q (q (q (q (w 0x166c34984bd11b2 0x1e7e22e86cf0572 0x1f2615f85011055 0x1b2442c82bf11dd) (w 0xcf4363862f0a02 0x1e7c36c843d0656 0x1b3c15c86d10b36 0x1664155445d88ba)) (q (w 0x16c62df85b08b33 0x16a22dfc8f709f9 0x2fc1d6829d0f2a 0x1b0417486c30142) (w 0x3b4113828910b6 0x7fc46584e50ce6 0xec41b383bd04ea 0x1b3c34988d909ea))) (q (q (w 0x117425f84af0b36 0x1e5628486c28b53 0x16a63ca85a90d95 0x113c226803d05f1) (w 0x16fe2df82648f3f 0xafc25583d70be1 0x17943e445f18da2 0x17263d785c88f93)) (q (w 0x17c421e832b0f91 0x1b4436786c710b2 0x166c2d486c90db2 0x17c6174844c8b53) (w 0x130c2d447af87ae 0x1ecc1e9445d88ba 0xeaa3e4c3b10b53 0x1232415c4fd11a2)))) (q (q (q (w 0xafc191487d8826 0x234615f878c9163 0x23be135816902a5 0x24bc42c841309a9) (w 0x240422e48f78db2 0xf447784f89203 0xc3434988390962 0x113436789010572)) (q (w 0x117622e859b07c2 0x122a349c30d09f1 0x8bc15048ef8852 0x24de13386c09203) (w 0xf8a3f4c1250fd1 0x35c0f543e381b2 0x446069811083d7 0xf9a267c3f9099d))) (q (q (w 0x35c0f443e781b2 0x54e06a815283d3 0x5520abc0d502ad 0x34c08a415581aa) (w 0x7b606b81ec822b 0x11d20f3c0d703cd 0xfd421d447587ee 0x10fe1fa843e8877)) (q (w 0x22aa3f7c0d70fdd 0x35428648ab87f2 0x1eae27f87aa8a1b 0x12e2211c3ed0845) (w 0xa8c16144b987e2 0xbce15282f28587 0x109a212c3ed0849 0xfc425d442787da)))))) (q (q (q (q (q (w 0x74e06781d28977 0x116a07ec0cb01f9 0xfbc22f445b87de 0xd3e153834e88bf) (w 0x40209fc0cd027d 0x32c07f41018196 0xf7606883dc81ff 0xf7a1edc0d107b5)) (q (w 0x14042b443df81a2 0x231e28288c68ad3 0x2352473c0d511cd 0x142441848d5854a) (w 0x238615388e09063 0x237a3d4c5010f51 0x140c3f148df870a 0x144628880008fc7))) (q (q (w 0x2289c5130001 0x14d406d40018a1e 0x14d629b80da8a1f 0x36a29bc53901b5) (w 0x14f406d45398a76 0x14ee2bf82aa81b7 0xc22155c5830555 0x189c27e43098b1e)) (q (w 0x13f631184fc8a7b 0x14a2184c6190611 0x18542e145298bea 0x160e30a85888aff) (w 0x1502292c6150a49 0x185c29a45418c2a 0x14ee30b853a8a6b 0x14da000c60d0001)))) (q (q (q (w 0x18342c045378c1a 0x14e62f685388b03 0x1442155c5ed0555 0x16d42c245118b6a) (w 0x14862b785208b0b 0x14ca297c56f0a5d 0x15bc2a145338ade 0x15b62b7856c8a87)) (q (w 0x3a289c56f0a25 0x37c00740d381a6 0x36606c800e81bf 0x3a06ac0d5001d) (w 0x37400740d781ae 0x15be357800e81bb 0x3a2c4c6b9001d 0x1af4007458f8ce2))) (q (q (w 0x170e359800e8b6b 0x3b2007c62d001d 0x2c0764007800e 0x3600680ec8017) (w 0xf6a076c2a907b9 0xaa41ef43db8552 0x3b61f580ec87bb 0xf721edc3eb07b5)) (q (w 0xfcc1f343dd87d6 0xf9e17688b087bf 0x35a2f6c21f0fdd 0xa722fac00b000e) (w 0xc5c247460d84f6 0xb3e16787b68c2b 0x106e20d841d0f6d 0x9cc137816902a9))))) (q (q (q (q (w 0x185e3d68570883b 0x232230cc7c70901 0xd94258462386c6 0x28c09f4365895a) (w 0x161441385450a16 0xb0415e815d060e 0x11241d483af006a 0x16c419283230886)) (q (w 0x13f43ec8595110e 0xbb434886c50d9a 0x13dc0ba8474827f 0xb0415e857c8a8b) (w 0x23404580d88c4f 0x19c61a289308c5b 0xd4a357c3d70885 0x1dc1a946b380ea))) (q (q (w 0x1af630b82a08d73 0x2c0068007109d 0x22c61a284ae909f 0x70c45b48c98386) (w 0x24ee15d83229273 0xa7249ec5790539 0xaf446a493f8c2e 0x250e259849c9283)) (q (w 0x1e7a4a2c5850bad 0x17cc26c494788c2 0x20642bc860f053a 0x175421149498b4a) (w 0x221c2d0494b8a6a 0xafc1ec83730886 0x13ca4a6c34905da 0x12322a2c4c70a8a)))) (q (q (q (w 0x1464241494f88ca 0xafc1fe49518542 0x255610584f892a7 0x2382475c8eb0751) (w 0x1e3419282c1006a 0x1b34176813f0892 0x187c2ed83310d22 0x113209fc7d90b2e)) (q (w 0x24a414f4957861a 0x12342458195067a 0x2566195848a9253 0x9941b980a30c4d) (w 0xd9425581c3068a 0x110c15c813d07ae 0x11b43608275088e 0x179448284f708aa))) (q (q (w 0x1b3c1d883b506be 0x12cc34886c50d9a 0x57422f413d85da 0x179c22486278886) (w 0xcb4255858107ae 0xf341a28347065e 0x176c3ff813d0752 0x1f6428e88170b56)) (q (w 0xbb429e86210c3e 0x12cc23b86c50d9a 0x1abe22a86ae827b 0x15dc31787ff0f71) (w 0x1ee62458929067a 0x1ee2427c6cf109d 0x213c216848b0656 0x131413a828f0d86)))))))) (q (q (q (q (q (q (q (w 0xec423685e509f2 0x20c23dcc3b70ce6 0x16641a74905817e 0xec448584f8869f) (w 0xd2448e86208b33 0x234a48ec6c91217 0xc6c1e6492985da 0x16ac3ff83730752)) (q (w 0x188430f87d9102e 0xb0e00b82c292b7 0x257619883250f1a 0x256a4afc3310c35) (w 0x144c2c549618692 0x25741a68033002e 0xea41d6878d064a 0xefc15c40178662))) (q (q (w 0x257627c858b877a 0x1b224b1c5150bd5 0x22fa4b2c9290692 0x24c422148bf86ce) (w 0x24c6176861f0bb6 0xa724b3c0c50ca1 0x21644af4969818a 0x46608c80da92d7)) (q (w 0x127a4b6c34906e9 0x216448e496f87ae 0xb6c16b848a92e3 0x123c16f848c92e7) (w 0xc94161832292eb 0x25de23682b88587 0x23c24bcc9090da1 0xb041bb48f192d6)))) (q (q (q (w 0xcbc19688e112d7 0xeb422383cd0072 0x205c2d585db0ffe 0xbb4310861f0fb2) (w 0x1b3422a88f10da6 0x2164364895b0d22 0x24241f086d091e3 0x1b5c22e82ad0f3e)) (q (w 0x3b24bdc95b068a 0xe41948449057e 0x17144b5850b0066 0xcbc1968585104e) (w 0x165c3ff83ad079a 0x1f6440b85ab0bb6 0x1b4c17686210c3e 0xd2c1a388f112f6))) (q (q (w 0x1b1436686c912b6 0xe642c89710d22 0x1132478c7a10da5 0x654426495b87c2) (w 0x136c0fc84b892f7 0x25f6084840e83f3 0x22ea0fcc1f909a9 0xe843c648bb8656)) (q (w 0x4fc478497f86e6 0x171436b86d101da 0xafc36286cd0b0a 0xaac30381f90826) (w 0x165c4bf82bb057a 0x18843ec88170f32 0xecc1da86c50d9a 0xb1c09e88f6827f))))) (q (q (q (q (w 0xf5c07685c50b0a 0x118436982ed0886 0xed436286cd08aa 0x1b5436886d70766) (w 0xe442c86c9027e 0x18843cc86d912e2 0x25f209ec61f0bb6 0xae4216887312e6)) (q (w 0x12cc261884f0f62 0x13e42f2828f051a 0x19cc1d886cf027a 0x1b4436b87b9076e) (w 0x2164364813f0daa 0x4f636c89710072 0x115423084470da5 0x166413a89368bcb))) (q (q (w 0x238401a85e509f2 0x25ac1918329065e 0x165c1b983a10746 0x1f6428e88170bb6) (w 0xafc29e86210c3e 0x1b2409f86d5027a 0xec436c86910d9a 0x21644b88039076a)) (q (w 0xe626284ac806b 0xbfc191413d83ae 0xd4365413f8606 0x17961978584806b) (w 0xbca367c3450955 0xbce1938323006e 0x11f424183070c25 0x176236cc4150c27)))) (q (q (q (w 0x20041e847b98a2a 0x24f42e04859853a 0x104416d840a90e7 0x23c613d890485b7) (w 0xf844ad830d0f3d 0x24de25284f491ef 0x9cc13881ff03d1 0xb7417187f4927b)) (q (w 0x26060e1821692e3 0x260e26281db0959 0xdca4c2c15104e1 0xd141b94987857e) (w 0x262e0a482709313 0x1ec24c6c3d70939 0x784112498f8966 0x26c03780829323))) (q (q (w 0x1ec42f9829c8107 0x265628a860a9327 0xa724cbc11d0849 0x4d41314999844e) (w 0xbcc2c688269337 0x163619885a885e7 0x4424cec9450849 0x11b4279499f8042)) (q (w 0x102c4cf84089343 0x268e1bd84e4933f 0xa7446789a5844e 0x26a611382a0934f) (w 0xae24d5c22709c5 0xb6449749ad8866 0x15e44d449af8812 0xe641cb82b89353)))))) (q (q (q (q (q (w 0xd9c18887909363 0x5bc094884e8f23 0x13e424684c909d2 0x26ce230887f0852) (w 0x213a4dac205109d 0x138427484c9049e 0xe0432886130826 0xf4c1ea835b070a)) (q (w 0x26724dbc6c50d9a 0x91c27149b9823a 0xd5c2c349bb8992 0x11a414484f8937b) (w 0x270614284f6937f 0x217424e49c38992 0xb041bc49c58c42 0xf6c251806b11aa))) (q (q (w 0x17141a4869107f6 0x1b1436682eb0b0a 0x272612384e4938f 0x272e14181d504dd) (w 0x13e24e6c921109d 0x23aa4e7c469051e 0x59c1eb845105d2 0x4a4188884f0f3e)) (q (w 0x13a43fa84b30992 0x10a4452848d0762 0x23ae1a484611366 0x171427083db1285) (w 0xaf430985850826 0x273c4db83c512fe 0xed41d983b70ce6 0x110436286cd0762)))) (q (q (q (w 0x1b54198834907f6 0xdf44e3461391d6 0x25841d583a90702 0x168c2d8885d0c26) (w 0x18842db85ef0b2e 0xd41a487ad0fb2 0x1b2422086d70d96 0x23ae12484e88c27)) (q (w 0xafc1bc49438862 0x13a24bfc34912c3 0x118421a848d0252 0x168c4bf86c89367) (w 0x1b4436b86cb0fb2 0x259c36146138c26 0x146e195851a92cf 0x26de146828f109d))) (q (q (w 0xec41db867309f2 0xd241658016938f 0x11544e3892912be 0x1b54198878d08fa) (w 0x1b141fd84290862 0x104c17680350d22 0x16c42cb87ad0bde 0x1b2c30986d30fb2)) (q (w 0xafc36440178dae 0x5c36883d907fa 0x1b4c36b86210b9a 0x273200bc4130c26) (w 0xb344dc469188de 0xcc43c6848108fa 0x1b3422a86910daa 0x1a461fd84d10d8a))))) (q (q (q (q (w 0x122c204832b1275 0x271c091840c8d8b 0x1b1436a878d0576 0x138427484c90d22) (w 0x1b0a206c3b3076a 0x92c348c65112d2 0x127c12e81cd0d7e 0x138427484b3044e)) (q (w 0x112422a85990d82 0x103436883d90886 0x17bc2cb885d0bb6 0x1f64310861f0ae2) (w 0xbb41ef86d70f5a 0xd436586130da6 0x11cc27c4017802e 0x1b4c4b286d6881b))) (q (q (w 0x5e00b86cb0c26 0xedc33989b709ed 0x247436545998762 0x5e00b837b0dae) (w 0x1894309c349130d 0x19ce1f089ae8c4b 0x18ba35fc4c11391 0xcac199848f036a)) (q (w 0x1b06490899e8c5f 0x10bc2cd88f711b1 0x1b160da84928b37 0x13da366c80107a9) (w 0x115427a491d82ea 0x23d64db88f49277 0xae24b2c7ff07a9 0x19cc4bc49b78622)))) (q (q (q (w 0x12aa339c37b002e 0x1b441f182bf1312 0xf5c2e783fc92f3 0x1dc1b984ad0b42) (w 0xd141b08353057e 0xb8c2cd845d0da2 0x1b2425e837b0826 0x1b2400b80350ce6)) (q (w 0x1b542cc895e8b37 0x12f41bd84290862 0x24c2339c017006a 0xd1419586d51136) (w 0xdec49483cd12be 0x16dc00b8035097a 0x19cc2cd86d30f5a 0x93c13a86909137))) (q (q (w 0x226c1d8859909ee 0x12f433984e3044e 0x1eb42b88017006a 0x1f642d186c912f2) (w 0x5c01a84bd06f6 0x259a2ccc6cb0b36 0x17a2cdc84f049a 0x23d449d46738092)) (q (w 0x16dc2f783d308fa 0x104c46583310f5a 0x5c2cc84bd09c2 0x11bc27a4691806a) (w 0x166e2cd88f5109f 0x1b4c1f186cf1251 0x138434886d50852 0xd400b8599097a))))))) (q (q (q (q (q (q (w 0x13d431789b48d9f 0x1b3c365462f88c2 0x166c3d983d30c5e 0x139446586910daa) (w 0xd400b8599097a 0x13dc0ba89b48b37 0x13942cd83b111b2 0x5c2cc84bd1196)) (q (w 0x1ae42564017806a 0x4b421d40358956 0x166e0b681528b33 0x127425181f50975) (w 0xe141ba462f87b6 0x13a412586c08d23 0x15162a282b88d73 0x147a360c4ed09c1))) (q (q (w 0x1e9c1e8451f87ae 0x1b5615783c08d9f 0x1e9e0d181a70a29 0xeb23d9c30d1151) (w 0x12aa44dc7d90b62 0x1ac28548a9897e 0x25c445f82b891eb 0x1e5c2e0493188c2)) (q (w 0x7960f282728f2f 0x1ae23dec7bd09b5 0x1614304493b8852 0x11f42de83d492cf) (w 0x23d601988f492e3 0x180a30ec61d07a9 0x93c27449798b46 0x1ed24dac4311313)))) (q (q (q (w 0x8ec28a49b98656 0x136c23d82a0938f 0x1ffc3cc857107aa 0x11ee3ec86210f5a) (w 0xcec46385bd0905 0x27261a483728b7b 0x1b1a4e6c29909b5 0x1f941374017802e)) (q (w 0x2026404826693a3 0x74a4e9c1c30449 0x132427241d38a9e 0x275626484f68a9f) (w 0x275e279879109c1 0x99a4ecc4c509e9 0x1e5400b49db8a3a 0x1e562888608802f))) (q (q (w 0x11b427984dd0915 0x277e0b984f493bb 0xffa4f0c20909e9 0x2841d549e387ae) (w 0x279e09a818493cb 0x9ca4f4c2410de5 0x54413949eb829a 0x9dc11c829c93db)) (q (w 0x210619e884093df 0x27c60cb819b01b5 0x27ce13881ff04e5 0x1ba4006800b0d2d) (w 0x27de11f851493eb 0x27d2403c3b7100d 0xd8425549f5800e 0x53413849f986d2))))) (q (q (q (q (w 0x27f61f089f893f7 0x27fe20284890321 0x20ea500c36106a5 0x136241dc9c90692) (w 0x14340c94a038482 0xa3427b4a058322 0x28260d98190940f 0x1aca505c1070815)) (q (w 0x76c1364a0d86c2 0x265425c4a0f850a 0x28461d884f6932b 0x114c227830f05f1) (w 0xe74157839e9427 0x7e64b381f8873b 0x4521cfc6e913e9 0x13042564967824e))) (q (q (w 0x41c0c649f583b6 0x285e0b7848e942b 0x111250cc1cd093d 0x11542404a1b88aa) (w 0x214250ec4510bde 0xd0a50fc0e1035a 0x1cc06b43438616 0x12ac10181e69443)) (q (w 0x52c49e4a238962 0x3540698192927b 0x10440938110944b 0x31432f4a278812) (w 0x28ae09c81829453 0x1132516c3d70891 0x1be22cdc4530b36 0x28be0e181cd04e6)))) (q (q (q (w 0x21a2518c2e3081d 0xf02519c0f901e6 0x7342504a35862e 0x28e609a81be946f) (w 0x138251dc8530ee5 0x128251ec4b306f6 0x15340c14a3f90de 0x290e0e682149483)) (q (w 0x2402522c20309e9 0xfac4344901833e 0x5f413142a98552 0x2202524c215148f) (w 0x5a427c488183fe 0x4d413a85469497 0x23404587fc949b 0x9bc5268272949f))) (q (q (w 0xc004808e949b 0x280e1c48a0294a3 0x11d2529c897088d 0x3bc4e94a5582e6) (w 0x28824e9c18304c6 0x102a52bc225011a 0xcac4714a598852 0x21404386aa91c7)) (q (w 0x29761ec875894b7 0x122a52fc3d9093d 0x12f401a4a618866 0x13d2532c9f914c7) (w 0x17d4533c4690512 0x13843f781fd07ea 0x1dc53284e51196 0x299625e84ad0956)))))) (q (q (q (q (q (w 0xc3e227830f08a5 0x120a534c2bf064d 0xcc44b84a6b866a 0x4a427149718a0a) (w 0x29be232844e94db 0x164a47dc50511f5 0x145e15f88d10a2e 0x16222c9c5ff0a79)) (q (w 0x17fe3b7800b000e 0x1c0400580070d35 0x354069818c8d37 0x1a6a538c00b000e) (w 0xec427c469b801a 0x29c60068a7094e7 0x13e427a836b099d 0x2c006869e94eb))) (q (q (w 0x64234fc717000e 0xe0c3884a77835a 0x1b3e36784d894f3 0x29ee139816904dd) (w 0x104253ec2db0589 0xafc3884a7f87c2 0xf842054a818e32 0x1c4415f870e9507)) (q (w 0x4a4091818c950b 0x2a2615d8410950f 0xd4a545c28904e1 0x13dc2578a8d86c6) (w 0x227644e84ce951f 0x13ca48ec91d09e5 0xad415b83f70782 0x11bc50f4a9187f2)))) (q (q (q (w 0x2a4e234844e943f 0x222c1384a95828a 0xcec39e4a978282 0xedc33b4a998666) (w 0x2a7622a8a729537 0x123254fc5910649 0xbb41914aa188c2 0xdec19983d49547)) (q (w 0x2a9e25e89de954b 0x25b2554c4bd09e9 0xc54026459f8b3e 0x2382555c05f00ce) (w 0x11d2556c2ef05d6 0xa40334aaf862e 0x2ace0a68a129563 0x2ad615883f5125d))) (q (q (w 0x2a1a55bc4af0e3d 0x2abc27b4ab9829a 0x43c0c84aaf89ea 0xb7c24283409577) (w 0x740c84abd8626 0x26de1b589b6957f 0x24ca560c14514dd 0x24ce27184e505c6)) (q (w 0x2b0e0b681730319 0x642562c33107a5 0x2b260948ac78246 0xf92565c41508fd) (w 0x20741914acd894a 0x4c011481d86e6 0x1641ea832705aa 0x255443f40138666))))) (q (q (q (q (w 0x26dc27c402388c2 0x10a424642d589ea 0x1f642cb832492ab 0xa1427a49b785da) (w 0xe143da4acf8992 0x244e284891295a3 0x24fa569c32b0b51 0x118427a4ad58a12)) (q (w 0x121624284f295af 0xae256cc2ed0759 0x4e42224adb867e 0xb8c16c87a095bb) (w 0x2b86218840a95bf 0x13ee2c5828f09f5 0x314284822f0d79 0xf643dd84fc95c7))) (q (q (w 0x226e050889a8f77 0x2b961c183850cd9 0x7aa573c3930cb9 0x129e10184a700ee) (w 0xb7c21d8489031d 0x2b9457387508913 0x196c1c2873095d3 0x18e173806295d7)) (q (w 0x19aa576c3850ccd 0x1cc0f54aef870a 0x53c0c74af1844a 0x25b44bc84a295e7) (w 0x49c0c849798692 0x9ba57bc12d15eb 0x13a457441d983b2 0x41c5384af986f6)))) (q (q (q (w 0x288257dc3f307c6 0x288613782710296 0xfb415182bd1339 0xec444b8480933b) (w 0x257c57ec5ef112f 0xae257fc3310f5a 0x1f404d44cb8996 0x2c0e26682b89603)) (q (w 0x2c1613d80bf1015 0x2c1e4d8824d1601 0x21434bc0870d2d 0xab4159839a9613) (w 0x2b9e1c18ae69617 0x17d2584c0891611 0x3a450f45f5801a 0xaa606882a8943f))) (q (q (w 0x25a2562c5051589 0xa9c1a749698a12 0x24ce4298932869f 0x267227dc0e909f5) (w 0x13fc3df499d857e 0x2c1e0758b068f7f 0x28ca4afc50512bd 0xfb420d4a338196)) (q (w 0x1876280861c8837 0x23924a4c5031291 0x14142fb48e58a06 0x237e28488de8bef) (w 0x240249ec0091279 0x13fc36c49018a0e 0x2bfe2828afe8db3 0xc9a586c27b1099))))))))) (q (q (q (q (q (q (q (q (w 0x2c3e15f8333009e 0x1bba34dc7010d35 0xf844964b1188c2 0x5943db492d8f42) (w 0x2c561ec83fe9627 0x86010840712cd 0x3f2203c7ff07a1 0xccc33e40198032)) (q (w 0xafc20040fd8c56 0x2c5e18582f892cf 0x2c6615a83f70f3d 0x140894b1b87e6) (w 0xfdc246411383d6 0x12f427141eb87ea 0x2c7e25e8932963b 0x19e2590c10d1265))) (q (q (w 0xb6c21f4b238176 0xaec422443f8816 0x22c06a4b258826 0x2ca63118034964f) (w 0x2cae226803d02a5 0x59c0a94b2d889e 0x256e41c895b007a 0x2bc2212c7b90849)) (q (w 0x42c06947b98242 0x234512410b94ae 0x22c0854b2f8116 0x2cce10584e29663) (w 0x75c2608b210449 0x2cd60068a249643 0x1c005800d0b69 0x104259bc7730b6b)))) (q (q (q (w 0xbb42244a7d94fa 0x2cbe0a78b2e9673 0xba01cc0390e3d 0x112c24642e785ce) (w 0x2cf6237848c9677 0x11bc27c4b3f8826 0x2d0e1a4849c9683 0x2276237889d109d)) (q (w 0x3625a2c16d04d9 0xfcc003800b001a 0x2d260ea85f4968f 0x15aa5a5c00d01a5) (w 0xba41d64b4d8a72 0x2d460d9818e969f 0x161a5a9c01d1321 0xd9c2724b558f4e))) (q (q (w 0xb742744b57898e 0x4b421f4b5985be 0x2d76086822496b7 0x85a5afc10914f9) (w 0x9245a34b61839a 0xa141374b63848e 0x22c046864e96cb 0x2c006864e96cf)) (q (w 0x2da633180070cc6 0x3400580070b85 0x1c06a4b6b8ece 0x1c3514b6d801a) (w 0x2dbe39b800d0016 0x2dc627184ef0919 0xae25b9c2d5091d 0x177424f4b7596ae))))) (q (q (q (q (w 0x17760e683d915ba 0x13aa4cfc429133d 0x25142134b779362 0x2b74449821496f3) (w 0x224e0e683d901ee 0x109c18083591289 0x128c24f82cd023a 0x60c1ff84030892)) (q (w 0x203c1ec81391126 0x21bc2ab88870b9e 0x3dc0e682150aa6 0x155e08a81908aa7) (w 0x224e07781350319 0x12324a2c4df109d 0x14042d44b7b89be 0x14041c988ce96fb))) (q (q (w 0x1aaa5c0c66b16ff 0x34003858f076e 0x14043da458f8016 0xc0ab818e9707) (w 0x3e005800e970b 0x2c00680070add 0x342ff47638ec6 0x2906520853c8bff)) (q (w 0x2e1e37980f70ef5 0x1f9c1ff84b31271 0x1e642aa85cd09ae 0x2a4e0a48a929273) (w 0x210a5c4c19f053d 0xd2451b4b8b8992 0x268e25989a2946f 0x2e361fc83f509c1)))) (q (q (q (w 0xc9415f82ed0ee9 0x1e2c38e4b8f864e 0x4a40dd478b9146 0x18409581ba9147) (w 0x8c435e412b80ca 0x87610e818c9723 0x2e4e126824f16dd 0xeb25cac1e1095d)) (q (w 0x43456148099012 0x5dc0b98064972f 0x2e6e08281909733 0x120c23f83371625) (w 0xe2c1c785849627 0x12e43d3860a973b 0x136c26b838b03f6 0x115c5ce4b9f853a))) (q (q (w 0x13f442b847d1706 0x6ac0d786a6973b 0x240e1c789029743 0x2d6e3fb810d16b5) (w 0x60c0c280150201 0x5760ae87888203 0x1f5413c827713ed 0x10fa4fbc19f053e)) (q (w 0xd3a5d1c40b15ee 0xb6c15c4ba580da 0x2ea607b83fe974f 0x233c080835f0f55) (w 0x143c2a6838b0a82 0x27dc13c853d0b0e 0x8fc11d829f0272 0x57408047ab8faa)))))) (q (q (q (q (q (w 0x161c2c285430bd2 0x108420f838b060e 0x120c24083d507a6 0x15d42bb88570ffe) (w 0x246c00c83fe8203 0x7344764019882a 0x150e21484e282bb 0xf842f4c10715c1)) (q (w 0x14f2570c6a71237 0x6b435349db93b6 0x6a45354bab8362 0x12c41b2835294d7) (w 0x2ebe077818c975b 0x2ec6146828f0d4d 0xa825d9c42d1541 0x25d42c54bb59006))) (q (q (w 0xf4a5dbc46f09f2 0x215c3ff8481153a 0x21aa5dcc5750aee 0xcec2404bbb8966) (w 0x93c57a8b1c977b 0x2efe19b8b5495eb 0x22c25e0c38b0b0d 0x48c58e48b1897a)) (q (w 0x2f1657487b09787 0x2f1e4d8846707c5 0x12ea5e4c3b713c9 0x1504287435986b2) (w 0x18e41bd88c69797 0x4b40d7874d09d2 0x13243534bcd8362 0x2f461da83d2979f)))) (q (q (q (w 0x14f42ad881f16c1 0x13a25e9c6e30e9e 0x11b421a8bd59362 0x11bc3534bd7849e) (w 0x2f6e3a38bd717b3 0x7b45eec0710169 0x129c5ee8a2283db 0x7b60f684f7094a)) (q (w 0x12f427b8af51761 0xa740ca881f094f 0x1c4429e8579053e 0x1bec37181cd0e9e) (w 0x1974117893e95eb 0x2bd638886e315ea 0x6345eec0ef0435 0x156c28e8263026a))) (q (q (w 0x1b8c37d897b0a7a 0x2d24bdcaf50e22 0x31432e4af580fa 0x2ec43538af517bf) (w 0x31c31c81ab035e 0x156c40f821897c3 0x644077853d094e 0x1c44284897b17c2)) (q (w 0x14244bd8bdf0dc6 0x4d42c94be38e22 0x2f8c3a781cd031e 0x1b8c37d897b17c2) (w 0x1a9a4bdc7110a12 0x89c5e684c902e6 0x15e43a887ff0542 0x65429e8b910fb2))))) (q (q (q (q (w 0x13dc38885090dc6 0x2f864bd827509f2 0x161c5e8c32d17a1 0xe2c26b811d0a2a) (w 0x1ec43ff8799071e 0x207c3ec86211722 0x1d1439284a70ea2 0x9e428486e30d4a)) (q (w 0x1d0c37d871104ee 0x9d45f084f70966 0x572253c73112f6 0x1d3419884810526) (w 0x13f4264885717b6 0x1154253874f17a6 0x1b8c39884f709f2 0x1bec4bd82750a12))) (q (q (w 0x65435e44a78e22 0x12f45e2875097a7 0x23b25e2c4f70966 0x2f143a781cd045e) (w 0x1b8c253865d045e 0x1c444bd82750a12 0x2bd435344a78df6 0x18e45ef81ab035e)) (q (w 0x112c57d4af5818e 0x2f160b68bad098a 0x2f143a787db1485 0x13e40c8818f01de) (w 0x1b8c0f6808509ee 0xa5457a8bdf0df6 0x14244bd8275094e 0x2c3433f41ed8e22)))) (q (q (q (w 0x65438886fb03da 0xd3e175834e894f 0x2fc3888509094d 0x129e0f6867f0e22) (w 0x98a3edc81f127d 0x157c449ca431126 0x13da4bdc1cd0aa2 0xd541a74af5897a)) (q (w 0xeb41e889030396 0x25ec3ff82651792 0x15c42bb855f100a 0x1d143a8881f053a) (w 0x14241db827b0dc6 0x4520e5c711017e 0x2e1407182050a86 0x21fc0ba81910522))) (q (q (w 0x16fa1a7c4bd11b2 0x2e163a7897b839a 0x9ec37181cb069e 0x230c39884a70cfe) (w 0x142437d874303da 0x14242c6434f8e22 0xd3c57a8b848b1b 0x2fc2c6874d0396)) (q (w 0x1d0c46183b70a12 0x19fc13d84a70e62 0x1c4437186fb03da 0x15c42af888e83db) (w 0x31c1998bb4869f 0x11544f044a78a12 0x17bc01584811602 0xcc43d6837b15d2))))))) (q (q (q (q (q (q (w 0x2ec4353874d12be 0x18e40d581af0366 0x27862848195094e 0x6445c2c0ef0431) (w 0x162c4f086210aaa 0x278628483b10e8e 0x6540d984a70c71 0x2fc2c6874d0396)) (q (w 0x207c4f0867f1186 0x7b41d887110dc6 0x72e37d87430e62 0x18e426489ab094d) (w 0x6b40d881b30d4e 0x1862253c1950866 0x1a9c26484f508aa 0x6540d581af1762))) (q (q (w 0x31c2d446198e9a 0x1d3419886190c72 0xec43a3858b094e 0x6cc31c44a78a12) (w 0x2c142c683330e9a 0x654253867f017e 0x25d2253c5090762 0x163621988550d82)) (q (w 0x2d64024824f0d4d 0xac033805f160e 0x31c06286390cba 0x16343a683310b52) (w 0xec43a3858b077e 0x70c45846198a12 0x223c1328bc90e9e 0xb3a458c55f100a)))) (q (q (q (w 0x8a41ae830502c2 0x2b41e983d1045a 0x16dc14e829f0156 0x2fc45885710a62) (w 0x186433f88c304f6 0x1d0c28481cb094e 0x1c440f683b10e62 0x1bec35287450e4a)) (q (w 0xec45be40ab8dc6 0x5865648bd8815b 0x16a20e5c97516e5 0x15e44d341ed876e) (w 0xb3421342cf8a7a 0xae2166c3ff0806 0xc162478855062e 0x21aa1aec4b31431))) (q (q (w 0x3c410a44a78f32 0xe3c1e64235846a 0x164e09c85928a63 0x21d230cc45512a9) (w 0x21ae284853d0ab6 0x21aa308c4610c21 0x22c63718711103e 0x20dc3a581c30b25)) (q (w 0xffc1eb89a794ca 0x3dc25e84e30826 0x26ae37186210b9a 0x27863a781cd0435) (w 0x156c43a82271356 0x1b8c07b85090a7a 0x2ac36486fb1162 0x156c10c48758e22))))) (q (q (q (q (w 0x142437188b18a7a 0x286605287429357 0x5f4131826710ce 0x15842bc829b032e) (w 0x1d14392861f0a7a 0x3d428486fb0d4a 0x2ac36486e301e2 0x2dce0be829a960b)) (q (w 0x1c4440f8b051355 0x67c4aa874c9357 0x11140c18455032a 0xf5c1f0874b0272) (w 0x14f42ed854d134e 0x20e24d3c7490c3e 0x4d44d8874b08ce 0x98c416865d0b26))) (q (q (w 0x1584113822f0426 0x1b8c3a3861f160a 0x1b242848749134e 0x128a4d3c6fb0156) (w 0xf6c1acc49f06b2 0x143c28a857f0c16 0x852582c22d0452 0x98c09b8b0516e6)) (q (w 0x158443785790ab6 0x7342c9861f0a7a 0x1a943a289a70e9e 0x2ac36486e30df6) (w 0x29924d3c4d10a12 0x269c4d54b7387c2 0x102a43ac71110ea 0x269e1f084ad1776)))) (q (q (q (w 0xdc22f819f0fc1 0x1d2c22484450602 0x70c12e8867134e 0x1d1428a85eb0e4a) (w 0x23b413b86a504f2 0x3c4287857f01da 0x1e6410c80ef01ea 0x18842ed854d0ab6)) (q (w 0x142424a861f0a7a 0x21ac3a4827704f2 0x1c4443a8751103e 0x1bec37180ab0d92) (w 0x1d3a435c7450d4a 0x1424371886b02ba 0x21ae40f87110df6 0x67c4d88ae30cb9))) (q (q (w 0x1184209874d09c2 0xd41eb83e307fe 0x2aa457a83bd077e 0x3dc1fd8747097a) (w 0x18842ad85cd13c2 0x9d428480f70a7a 0x17824d3c27b0cfe 0x197456e80c5080e)) (q (w 0xf841bd89b10e96 0x10bc01a84e107ae 0xec41de858b077e 0x12f45548af508aa) (w 0x101e3a485090e8e 0x8541498a2b1609 0x1d0a149c1cd04f2 0x244450c85110146)))))) (q (q (q (q (q (w 0x182c1ac83db0272 0x36c28785150afe 0x156c14980f501e2 0x187c29e886f0a9a) (w 0x269c203874f039a 0x142435287450e4a 0x19fc13b827904ea 0x21d443584d104f6)) (q (w 0x1b2437186fb0e22 0x188c2a240ab8156 0x79a149c2af0566 0x130c27b462380ee) (w 0x27c04e851090d7 0x36c29c856b0502 0x27e230848e813b 0x15ae1f084c3174d))) (q (q (w 0x29f2182c3670609 0x924353487587c2 0x10d435349a7848e 0x14ec2d383949357) (w 0x59c0b98450872b 0x124423889ac8b4f 0xcf456d4471891e 0x98a4f0c471135b)) (q (w 0x6d43534a198272 0x13c31c8a2b836e 0x1fda56dc1950a8e 0x4340c847f78826) (w 0x82410284f4960b 0x2ba44dc88e4974f 0x183c2b887510cba 0x1aca4dcc5090f5a)))) (q (q (q (w 0x75c26284af06c6 0x2ed61ec84a28d67 0x26e25ddc97505a9 0x1c444dcc0ab0112) (w 0xec448e4bc58e9a 0xa742bb87ff07a6 0xcac27d867f04f6 0x1234247897509be)) (q (w 0x91c4d38bab02c2 0x2ac28486fb044e 0xdec478867e82c3 0x10cc27283b10b16) (w 0x2eac4dd84c90046 0x2ac37d8747032a 0x2f6613a884c91e3 0x26ec24384c909ea))) (q (q (w 0x1d3428481951756 0x3bc0c84bdb8156 0xf6431085cd07fe 0x26ec49384130e9e) (w 0x2ac582874907c6 0x78c1a94bdf8e96 0x12b441684ab13f2 0x2cfc1ff41e3897a)) (q (w 0x3bc08185cd0d4e 0x1d3c57883d90c42 0x1d241f18bdf03c6 0x2f6c3a580ab160a) (w 0x23c45798b30967f 0x2f140b08b3f0156 0x58638885090e9a 0x23c6284822717a5))))) (q (q (q (q (w 0x15c43078b9f0541 0xe3c36c4b318a12 0x1eb45c183b30bde 0x1d14392874916fa) (w 0xcc458286d98ea2 0x2ac28487310e86 0x2aa59fc8f10882 0x2f2c00c4b9f960a)) (q (w 0xf640d381a304ee 0x2cc42e682a1053a 0x10543d686210ae2 0x84435287450e92) (w 0x1bec3a885090156 0x644788b9e8033 0x1c441138b3f0e96 0x1f2a598c6c902c2))) (q (q (w 0xa845658337047e 0x17bc3f1827904ee 0x14243d6884d0ae2 0x1d0c19886d88f97) (w 0x1b6622085090e62 0x1f8c59fc3310e61 0x2c140ca85090f5a 0x1d4405586c90db2)) (q (w 0xe2c25987be8db3 0xce422a8b1309ea 0x21343f18acb04ea 0x14243d685ef082a) (w 0x36c59f8b9c8f7f 0x1a943a287250346 0x142411d823f082a 0x6411f823b0f7e)))) (q (q (q (w 0x1a943a287250e92 0xefc52a40198ea2 0x19fc13a84f709ea 0x12940ca8b0d109a) (w 0x2c141128b5b07be 0x43423b85090df6 0x1b643a580190156 0x1b240b087111662)) (q (w 0x11a44458aa88033 0x8fc42383e4847f 0x269c2348145089e 0x225c2d446d98156) (w 0x21342f78275167e 0x1efe0ca85090f5a 0x20b458e82e30b31 0x2bd4171858a8b33))) (q (q (w 0x2f3a52ac82d163a 0x63c0818933028a 0x24cc0c84b138322 0x1efc5894b31897a) (w 0x1efe36c80ab08ee 0x8fe590823f15c1 0x13d427b846716e9 0x26ec26481ff085e)) (q (w 0x4345ae823f15e2 0x11dc3a386d90f7e 0x1fc410e423f8156 0x13e210ec4bd106e) (w 0x111422a84790f92 0x9d4305835904ba 0xa8414e89ef0f4e 0x187c2b885db10de)))))))) (q (q (q (q (q (q (q (w 0x8743a783d90f5a 0x197426886a50e8a 0x2ac4d38bd30496 0xf8c37d8509044e) (w 0x120a10ec74b0e92 0xcec1ef88570fee 0xa8431c8aa90aea 0x6545d0817302de)) (q (w 0x4340c880ab0a12 0x89c12389a7043a 0xb8c272421d8156 0x11e64dd84c90876) (w 0x231c1ff837b0bf5 0x2e84578863901de 0x16dc2e68bcd08f2 0x1d3c1ec87ad0c42))) (q (q (w 0x1d2405584770b32 0x233c19b89bc8db3 0x7241bd85150f6a 0x56424f89c509d2) (w 0x12cc20984170832 0x40c49983ff0d4e 0x1d143928af101de 0x1d3c05584770d4a)) (q (w 0x18842e6861f10de 0x11e23dfc6fb0e92 0x1d3c1ec87bf01c6 0x2ac3a486d91662) (w 0x16f431c447988ee 0x2c745d0837b0826 0x65423b8b21105a 0x13240ff8aae8b7b)))) (q (q (q (w 0x8942de8af101ce 0x87423c810d160a 0x11dc00c823f0e96 0x142405586c902c2) (w 0x14245e940198e22 0x23c44318aa082c3 0x227210ec4610e8e 0x256c11fc6a702de)) (q (w 0x11e62308ba70252 0x135c2dec61107a5 0x15cc2bb87990ffe 0x104c16a8275053a) (w 0x27c55089750656 0x1d1c230821d08f2 0x89c3a8817b0a12 0x1d143e58748843b))) (q (q (w 0x4bc49144798d4a 0x1b6630b87d48c23 0x1424113821d0e9a 0x2ac0eb8918843b) (w 0x2cac43d47bf81c6 0x5ec07387bf07ca 0x642308711043a 0x1f262848bd88f7f)) (q (w 0x2b427c47cb8e22 0x4b43fa832b0f96 0x2b60ca84610d4e 0x21ec42784a51231) (w 0x2b4070816702de 0x2b6055801902f6 0xcf431c819d0f95 0x162c43f84c30572))))) (q (q (q (q (w 0x25d407082d50522 0x1d1c056809f10a2 0x1184388821d0ea2 0x2272056c7bf0032) (w 0x113401e815302d2 0x1efc05683e510f6 0x2b6230801902f6 0xeb209ec3e10279)) (q (w 0x157c402826711f2 0x19fc13d829f0ae2 0x1d1c2c587431186 0xcfc44c47bf8762) (w 0x6540dc87bf0f97 0x2df23fbc4610e22 0xec43fb809f0656 0x1bec07180e70046))) (q (q (w 0x640bd87110a12 0x1a9c0b482d48fef 0x20e404f8bb312ea 0x218e230874712b6) (w 0x218c055821d0f71 0x5ec431823f02f6 0x21ec2028af0847f 0x25d435382d502d2)) (q (w 0x8fc04f8aa11766 0x118405687f710c6 0x1d440bd80ab0e8e 0x2b63888019043a) (w 0x1bea10ec3310905 0x67c220875108f2 0x6438880ad0e9a 0x1e8c59f8100847f)))) (q (q (q (w 0x8443a287250ae2 0x4061fd84410156 0x13e427b84670ad5 0x9d413d867f0b16) (w 0x42416d8101053e 0x142437d87470d4e 0x2ac09e83e1033e 0xcdc19c8bc08203)) (q (w 0x15c43f183d113ee 0x152c3d183b10ffe 0x4d40b4818309f2 0x11a421f883901de) (w 0x1c941f0810101c2 0x142437d86a50e8a 0x4063a6819f0ea2 0xe2c4e2835707a1))) (q (q (w 0x171c2c383db096a 0x1f8c4fb83370672 0x1d3c3d685710b6e 0x67c11f83fb0202) (w 0x1c9422080ad0e9a 0x142437d86a50e8a 0x2b63a880190e22 0x1eaa080c96308bd)) (q (w 0x67c3f183370672 0x15c430789b90e9a 0x1a943a287250f5a 0x1d4428480ab0422) (w 0x117a11fc74b0df6 0x176c56e84490602 0x4cc2bc899886af 0xf5c56e80270bc6)))))) (q (q (q (q (q (w 0x103c22a88d7058a 0x42424684910816 0xcfc2484027885a 0x2b411f42c58856) (w 0x27a056c0190e22 0xf4c4d3832b02de 0x15dc1bd87ff105a 0x9d41d8829f1062)) (q (w 0x14240558aa911b2 0x59c5db423f88c2 0x9d413d81530cfe 0x21ec226884d007a) (w 0x1bec3a3823f07ca 0x21ca11fc4610a12 0xedc27283d3044e 0x9d43a184c70cfe))) (q (q (w 0xb5449882b91762 0x18e4195833d086a 0x67404f8aa112ea 0x1d1c230823f032a) (w 0x269a11fc17b0a12 0x1d1c25e8a55109e 0xc04079810088f3 0x203c56e84490306)) (q (w 0xf6430f84fd0bb6 0x9dc33f84790e9e 0x213413a827904f6 0x11dc05586a50e8a) (w 0x1fca25ac6fb0272 0x20dc0f181c3044e 0x117a0f1c0ab0df6 0x112428a83010bd6)))) (q (q (q (w 0x164c2ed81c915ba 0x78c3a783d90c3e 0x4e423b86a50e8a 0x12d40cb819b0df6) (w 0xf641ab861e83c7 0x145423c85eb0e9e 0x9d413d82770cfe 0x12d40cd819703c6)) (q (w 0x8fc3a583e30272 0x1bec35287450e92 0x78e23b85090156 0x4d427487c508a1) (w 0x9d40b78adb134e 0x1e5a11fc7470e62 0xec45ac83d3044e 0x131c11f84f905aa))) (q (q (w 0x2a8419589d7032a 0x14243a384610fea 0x2ac0f184291376 0x11bc01386a6847f) (w 0x6540ce89550c72 0x10a44dd86fb109a 0x24ba013c74b0156 0x1024353846f12e6)) (q (w 0x19fc20383df124a 0x8fc013827504f6 0x78c1fd84291376 0x9e05585090df6) (w 0x1d340f1c19f0f91 0x6438880ad004e 0xd5e284884c847f 0x161c46783b30e85))))) (q (q (q (q (w 0xcdc274851506f6 0x17dc24084130832 0x17bc596845508fe 0x19fc52a83e50f5a) (w 0xd5c13c827b04ee 0x1d1c3a28725134e 0x2ac28486fb0d4a 0x18c27444198e92)) (q (w 0xdec1508639044e 0x59c0b5832b0676 0x113c2d488cf0ae2 0xf941d887bf0f5a) (w 0x10642348aa909f2 0x67c0bd85090df6 0x2ee2031c0270e9a 0xb642074419967e))) (q (q (w 0x10bc084894308bf 0x13e426487bf0d4e 0x11e637d80ab09ea 0x26c4084845f0735) (w 0x138c27486a7098e 0x117e4d387471376 0x10bc15c858b113d 0x19fc23c846708be)) (q (w 0x1d1c20c829f04f6 0x117e28480ab0df6 0x67c2848419053d 0x89c20c82a088f3) (w 0x114220cc19f0a12 0x60c09a825f169e 0x16dc077854d100a 0xb641e8840f0b82)))) (q (q (q (w 0x1d0c20c84e906f6 0xec43df842f08f2 0x18c22f846909f2 0x67c28486fb047e) (w 0x1c4405680270e9a 0x182c1ac40638032 0xdc519851503a2 0x11243f081830236)) (q (w 0x176c437880f0542 0x1eb430f84fd0ae2 0x1d14392874f07b2 0xd201bc1390d4a) (w 0x9dc01b84bd0526 0x1d241f1884d04f2 0x1d340cf84d10e8e 0x157c4e940378e96))) (q (q (w 0x142414f85710f46 0x1bec3a58139033e 0x2aba11fc0ab134e 0x249435382938992) (w 0x9ec33f840707be 0x78c01b83fb047e 0x142405580270e9a 0x67c1ab423f8df6)) (q (w 0x89c4d784e88833 0x60c3d185710542 0x67c284840b01de 0x257222fc0270e9a) (w 0x117e3a3845f085e 0x2bc223cc5090a91 0x104c23f85f91352 0x11e40c180ef0816))))))) (q (q (q (q (q (q (w 0x101c1ef845f08aa 0x39c20c827b0cfe 0x78c01b83fb047e 0x67c031874b0272) (w 0x6405680270e9a 0x1c4428480ab0df6 0x9e3e384828033 0x112201bc7cb12b9)) (q (w 0xf64031c61f0bb6 0x314044865c815b 0x6638880ab0032 0x78e28a85d90599) (w 0xdec11fc5fb0905 0x81411244078bde 0xbb4448445f83fe 0x12d60778af088f3))) (q (q (w 0x21e22a4c2310ce9 0x52c138454b833a 0x17de1f08bac8ad7 0x5d42fcc16d04e1) (w 0xe7c21a86ee8bf7 0xa8c15383788f2f 0x6040c880168f47 0xa823d5c19501de)) (q (w 0x20c20d2c22d034a 0x2d3413f47b986f6 0x11ae23584508f7f 0x29923e3c2bf10d9) (w 0x26c427247c98952 0x5d40b789548f97 0xdd44d184a08fe7 0x188411385a310ba)))) (q (q (q (w 0x19123fbc8ed0fb2 0x218e54c86370662 0x195a436c431081d 0xccc3994879870a) (w 0xd9c171839a9123 0x124244fc4e509c6 0x194a461c435036e 0x195a478c5fd13d2)) (q (w 0x29ba2fec5fd114e 0xccc31d48a78292 0x248e081819091f3 0x2c5b64925835e) (w 0x132412684e49267 0x2bd451a8aa892b7 0x25ce4658b4692c7 0x13e24d1c4671361))) (q (q (w 0x269e2c582b908da 0x1a9a40dc0f71035 0x146423f49a98512 0x136444283d08a33) (w 0x15cc2bb87990ffe 0x1e1423087809373 0x19142308642937b 0x27a615d89c893a7)) (q (w 0x9c24fbc2891689 0x13240f4800902aa 0x1eea519c5f9155e 0x2a6607b8a35857e) (w 0x2b6e21a81b70919 0x113a2ffc76f0bfd 0xd2570cb471266 0x2c741cb8431178e))))) (q (q (q (q (w 0x76c2fa824f1196 0x7a2589c3f7097a 0x11b400489b112b6 0xfdc1388a3302aa) (w 0x26c446541558bf6 0xfcc5a3830d1467 0x236425e8a6508a2 0x67402785469643)) (q (w 0x131c5dd84708a8f 0x17ec138884f02ce 0xa245a04b2b8512 0x2cfe5eb8ada9663) (w 0xe0c19986cd0a95 0x2d163af86e50c76 0x2d3632482310c61 0x2d3e14f829d033a))) (q (q (w 0xa40db842d0265 0x2cdc11380ef170e 0x70c0ed82170436 0x22144674b5b8de6) (w 0x238c1ea4b6d8f62 0xec445e4b75836e 0x245e0cf8916917b 0x1c00580d30449)) (q (w 0x1c3c0278634970f 0x15bc51a85c2973b 0x20043ea4a358b12 0x24cc1394b9f958a) (w 0x16144f84bb18bea 0x123c19e83c09773 0x104c4c4858e9777 0x215c3ff848307a6)))) (q (q (q (w 0x67c14f85750aee 0xee42c3458f8662 0xdac5dd49898776 0x6d4427846f1662) (w 0x2f0613e85149777 0x142a5e2c32d0f6d 0xc741d683a900da 0x2432036c05300a2)) (q (w 0x256c34f431d86fa 0x213c18b8bd71362 0x243638b84f709ea 0x19f25a0c28f1681) (w 0x25925e3c7330142 0x26c44ad496586f6 0x2f361d987b69797 0x13525e7c10915e1))) (q (q (w 0xa725e9c3f107da 0xcbc2b88989138e 0x271e3da87ad119e 0x114404f89750685) (w 0x11e44e94bd988c2 0xecc2c249d388aa 0x10a42744bdb876a 0x2f8609a818897bf)) (q (w 0x24ca5f1c1091321 0x17d24fbc26d13ee 0x17e641489f70bf2 0x118404f81b515c1) (w 0x17e44c58ae093ef 0xdec1e1823e9317 0x17e62fc84f8847f 0x17e22d2c9150b49)))))) (q (q (q (q (q (w 0x256c4c545f99386 0x258a570c829136a 0xeb24b1c82d072e 0x187c2d485ab05fa) (w 0x3645d642fd876a 0x2da06cc1e116a6 0x2d245b24b538092 0x340074be58016)) (q (w 0xa245d8400f800e 0x80c2fa4bb1850a 0x5e613a817897cf 0x2d1c005899f0add) (w 0x13922b7c007001a 0x2c1c4d8802b0996 0x2c1e0da894e8997 0xa3426583bf09ed))) (q (q (w 0x2d4a265c24d0992 0x10cc2744b53851e 0x13a25f4c9b10572 0xefc2064beb886a) (w 0x49c578440d851e 0x2e1a5f6c4e9105a 0xa3405a4b878bea 0x26e41504bef80fa)) (q (w 0x10c02f49b98a12 0x21c6438878097e3 0x25625f9c24f1265 0x2edc5dd49598826) (w 0xb144bb80369777 0x2fd65b9877692ef 0x2fde234828f1551 0x19c024802916dd)))) (q (q (q (w 0x67c5c84bf980ca 0xf5c5444bfb8a06 0x2ffe20682b897fb 0x300609781230815) (w 0x24ea601c98514b5 0x70c10d493b935e 0x156c520813504da 0x21c3514c058a7a)) (q (w 0x429680a68d47 0x14b604387fc8003 0x1d6a603c9851611 0x1154589846f122e) (w 0x142425e8aa9151e 0x10a410e875a9813 0x30241ef840b0826 0x17bc07780f70eae))) (q (q (w 0x300c28487ad180a 0xc7c1e64c03810a 0x1ffc18fc3b106ee 0xec2ac80b70b46) (w 0x9c40e18a5b042e 0x26e405f868104de 0x300c3af83830462 0x1ccc00b85090e86)) (q (w 0x15344f3827094b7 0x9b24f3c5090a7a 0x2994234844b1626 0x268c4ad4c039552) (w 0x296c4f349a3959e 0x103a4f3c0170dca 0x18aa4f4c37b13d2 0x2c4a52dc0bf018e))))) (q (q (q (q (w 0x12f40428a8f0bf6 0x7c53e4a8f9552 0x9ba602c4111627 0x24a41d884f902aa) (w 0x7a2604c7751096 0x2141378155159e 0x54404380d482ab 0x2a3c1388155010a)) (q (w 0xbb45168a7c82ab 0x8c43a087810ef6 0x23b444380ef01ee 0x142404384fd1482) (w 0x9bc13881c3026a 0x9bc04388f2945b 0x279c0aa8a2d04e2 0x112c59448f3802e))) (q (q (w 0x37a605c4f509ee 0x21413781e9010e 0x28b6516827102a2 0x28b2522ca4514e9) (w 0x279c00b815511e6 0xec44e181e882ab 0x1424376892904de 0x23ce37888db0dc2)) (q (w 0x21447981510d2d 0x5544f38a8f04e2 0x115418f84f88d2f 0x9c409a8185088e) (w 0x168c3ff854d110e 0xbb43ec853d09fa 0x301c376431f8dc2 0x1b8c34b8821063e)))) (q (q (w 0x5c28489e702aa 0x110c338892882ab 0x2aa457a84550762 0x11d218fc2ed097a) (w 0x5dc18c869b17ae 0x13dc27c80b70992 0xd2449483b11536 0x13f4443831f0e12)) (q (w 0x5de37e87010e0a 0x119c4d8895b12e5 0x12f45548a6508d2 0x118448b87068633) (w 0x23ac50908aa 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,8412526040113757683728),(9,3925385817382702776456505317245334546639101966),(11,1425454),(12,1523798),(16,128106460790951),(17,132506923532469),(19,576522881690370096),(26,134156727894228),(27,72846488535441069550313617),(28,1017913033534357568),(49,576519582752784426),(54,64640729236572871077548868048787881999),(65,65289816507438526236926088),(78,136123914197565872093375521786938611949574),(79,132506923434160),(85,12483739734),(86,4722884455657577725994),(105,91819019944070),(106,94018043199622),(107,98416089710726),(108,8965959894120512241802),(109,14905419600110310195234),(110,95117554827398),(111,99515601338502),(118,194621209362531),(126,85771571306524),(127,10847144907794660253702),(128,277331515718200797126260490274),(133,828762948495360138),(136,819750800968704134),(137,599232499111751435999570624679),(138,1035927981128999046),(140,122105197364106410166902818),(149,8855373999772133367948),(158,1094503917570941109),(159,1504253408134668358),(169,837765199746654346),(170,56826413423921938544730160),(171,1053944578930204810),(174,576523978181902391),(176,97311141593120),(187,5050899404074027893335627095728186),(188,8707655931444491026493),(208,95665095319569),(210,96718788228417418722279441),(222,131953275027600),(223,12550750259),(229,1085497267870728368),(233,14352080331592878678034),(236,103366643851411),(241,487304290122605574901487157182466651111458),(242,133603213525139),(243,837769598330101906),(244,1089971177462849682),(245,16175112368),(246,576510785451458589),(252,511805949951477851509452113648690531991618),(270,13577380161131920351280),(282,11437526291494759424041),(287,911199131335289234997948129328),(298,136351858475160),(299,96718788228417968880746513),(329,9187559541273404022956),(340,29922832695026112912244742),(341,14794739153262386675778),(353,827042477460455760500823244872),(354,1085494517279621265),(358,891425031574052344718489354278),(359,75264634858629970587516960),(362,1062974870412394684),(365,127008761258150),(371,1049431082355728518),(377,454634856505781752285016908601761049657410),(382,576510785250131994),(386,8892357585753643548848),(388,126034501605920164077453324),(391,129207784546474),(396,75264598447101758343135385),(398,1010189298486272972870457557058),(399,896343853040850696621804707919),(417,114912589840528),(423,11843327642267988451354),(427,35738154827808),(428,112443752355270242096021554),(430,13651694059682269716535),(434,133605831123122),(458,2434136767347830231678982132613144),(462,16644776088),(463,819754099772031030),(493,194620672491619),(494,194621209395299),(495,16242262243),(497,15705358563),(498,16242229475),(499,100949254004974105169363023),(515,1020137854792402699188802551856),(518,13758734493),(524,508942496047685664),(525,2454431560583041301546289728946210),(526,1053945129088696458),(529,13282160193960348811304),(530,2434149150677748454006948261855266),(531,13282196226605859799080),(541,1080992019110232232),(542,74962293209726508034818248),(543,9150666051479267508390),(557,1639371844329750572),(558,8966176081197418266670),(559,103916131229862),(565,1058458625931321514),(568,75264524628591471362441389),(570,911195506439659476713608790063),(572,109411771653779054783848495),(573,38690090848689112069111840),(578,1099010815867715793),(580,8597218681173656813736),(595,15533207919153485086776),(602,8929061902373466046503),(604,1675403390463148084),(605,1675405039931916340),(613,9187505468938736836753),(615,1117027414004367540),(637,1099008064873668765),(638,3473536),(645,14351864145614343323654),(646,1053944579265749130),(647,14315123789751604543522),(648,14942159955973048975366),(649,15089733908562725388294),(650,15089887040847405711394),(651,34155991790799201449361446),(652,11843386218203491139632),(653,1932159147697733664),(654,3547451),(655,1860111448459337810),(656,3350793),(658,3186959),(660,3481873),(661,3514641),(662,84122438549590),(663,3350811),(664,12987084355170455912521),(665,3350817),(666,14499591230488700059682),(667,14647165183078376472610),(668,14794739135668052885538),(669,14499591248083033849922),(670,3539072),(671,103366643802285),(672,3186983),(673,1121530463808970936),(674,75264487762133718606119112),(675,316936528740341710701602275345),(676,6715317470896962609180),(677,792320315233275874122244816913),(678,3547439),(679,136903694680245),(680,3383607),(681,163354646046384696539016463816118745096239),(682,3449143),(683,8486322025807343845510),(685,3547447),(687,3383611),(688,3416379),(692,1693419988129865753),(693,103366643802251),(694,3350845),(695,5050916747323688632475662165540966),(700,3547457),(701,576527276448301081),(702,2028448957264014187361744988487686),(703,3187043),(704,14647165200672710262850),(705,3187015),(706,14942313105852063088706),(707,15052993570294320398402),(708,1089951383434608754),(709,125359158263965),(710,1121528813199106224),(711,186344749547099629929592493563953644698300127862186016),(712,3383631),(713,4722848401019082522671),(714,3481935),(715,3514703),(716,9187573055373639614641),(717,8670987639222433071242),(719,38689869393186286190911520),(721,3514711),(722,188569935560742),(723,129206173704365),(724,70374918848544),(725,3416411),(728,3514715),(730,9150611980242568675448),(734,106394364515147184406659104),(735,576493741612089370),(737,1053922586415644778),(740,2941281),(741,34760417784597621097512998),(742,3449191),(743,3481959),(749,3416427),(750,287236849716500806075570118703),(751,32342381650910976496230442),(754,122407428963142850071593026),(756,1121523315976298665),(758,102266997989522),(760,129758144512075),(761,14764908605),(762,1026919683100868776),(763,1094503917570900114),(764,1121517266112307368),(765,15906332845),(766,136349642858551),(767,1089970077414260850),(774,96718788228419618752167965),(776,1040455771153162409),(777,103367400792108542938767439),(778,1085489020191482032),(779,2629760),(780,1121528813869989997),(781,70374918914128),(782,4464634540574997348384),(783,3408000),(784,3440768),(785,950361788171845811),(786,38689869442725882091987023),(787,901329760518984575619112189995),(790,15235211402),(791,7545972555181855351556413193879634),(807,684627416971264024),(825,792728652710289544),(840,188022327492633),(841,129756131057852),(845,837768498281513018),(847,98967590600768),(849,84122438549582),(851,98967590600790),(853,80273610948698),(855,1630433372470599754),(857,133605495333045),(860,75264192600716640590872729),(862,576496490189815840),(863,1121529912375042229),(864,1121526614914212056),(866,8892393620597372199057),(870,1445725855036342304),(871,38690090862202111517982752),(874,121509726724252),(876,4722875425365424463904),(945,1035926881885814886),(964,1639370194860736556),(965,1080959577744613423),(966,1504264403250921542),(967,12323542065895017365574),(968,125359158403281),(969,1085497266327126161),(970,13761568335255637671942),(971,75264229273503114548084790),(972,3449209),(973,3088705),(974,316949224343213728106459562016),(975,129758144512204),(976,1094503917638443206),(977,22951944259),(978,136905506963666),(979,123616834470152191827386402),(980,36574175471417936736157721),(981,3288653839),(982,3383424),(983,129758143471691),(984,576527280542253112),(985,1026942225639629000),(986,70374650413088),(987,2028448957264014187371642338213922),(988,8006301294893818314784),(989,4722884455657577693222),(990,576527279736946744),(991,247606446115881701997610811420),(992,15200693644017212915768),(993,74962256293719262832951494),(994,1026940026280878283),(995,108202661326189092844003375),(996,9187573052623585460403),(997,9187577552374452387993),(998,129205167055014),(999,11142297321521979711530),(1000,12617998379),(1001,1094478076094898346),(1002,96718788444595699400957984),(1003,131951865233501),(1004,3506304),(1005,74960116007457874774556704),(1006,8855139778499468304443),(1007,133603280773267),(1008,11142315338119512449038),(1009,124523824041323385426673696),(1010,1094477525801844870),(1011,11437526296992653131814),(1012,109962371203209),(1013,132502896615594),(1014,132506923163821),(1015,837771247731761298),(1016,16375980203),(1017,1121528813870096557),(1018,132506923630800),(1019,75260355155455327177465906),(1020,136905506832562),(1021,103914385440826),(1022,80273610948694),(1023,3514721),(1024,2892097),(1025,1445725855304777760),(1026,3383643),(1027,38688983931451398062055450),(1028,27808651491857247890653210),(1029,38689020788901404492562464),(1030,1040432131049119914),(1031,3481903),(1032,176475374805042),(1033,2810167),(1034,1876188),(1035,3449175),(1036,3383639),(1037,4722830383871055749134),(1038,26599578134329822517215302),(1039,136351656362041),(1040,136351656386614),(1041,2892119),(1042,2810177),(1043,14315123807345938333762),(1044,1876156),(1045,576511335945879578),(1046,136905506881720),(1047,13873068506513700331576),(1048,3394597262067920928800),(1049,1058448728581857446),(1050,2213875031463086571546),(1051,136905506963634),(1052,1094504467595583658),(1053,34760011924706101771681818),(1054,1121524407836917846),(1055,136905507012824),(1056,132504909906065),(1057,2031745),(1058,1044962120432017583),(1059,127005875364010),(1060,1035891143059628115),(1061,1089997560506671187),(1062,576496490458251296),(1063,134156593365165),(1064,74962293209726508034556072),(1065,16711983288),(1066,132505715417264),(1067,3481969),(1068,38689020824930201511591968),(1069,129206173802669),(1070,3449203),(1071,792727552393306248),(1072,3383667),(1073,16107307089),(1074,12550873269),(1075,16616688732438838669006218255830958086),(1076,2028404384168011861222355525255174),(1077,133605428469948),(1078,1121523314097201318),(1079,3416435),(1080,9150639005139001606187),(1081,13023977812529401757728),(1082,1094503917570801798),(1083,1085497266260017296),(1084,83568857112640),(1085,132506923581610),(1086,132506990280809),(1087,134156593750236),(1088,14765433011),(1089,14764908653),(1090,12617424989),(1091,3481963),(1092,15839494325),(1093,12685009069),(1094,11745444009),(1095,11585073225236054728730),(1096,6040461329),(1097,52178486817342868605389232924977979442),(1098,15839232117),(1099,111228111956840479816548400),(1100,1085497268072218825),(1101,4722780864068108902429),(1102,9150675064173530349741),(1103,1121530462466408600),(1104,1044949474571321408),(1105,1080965627274182828),(1106,1121530463808970968),(1107,1085496717980688557),(1108,1121529913046376658),(1109,134704738697353),(1110,851282596235452572),(1111,833265998635532440),(1112,70372502724646),(1113,129204361674891),(1114,1914089222441615402),(1115,134156727500899),(1116,133603213631658),(1117,1085497268138287153),(1118,15838453821),(1119,15839469781),(1120,1035875196986581031),(1121,1121528812326428817),(1122,14564253830),(1123,1585329197147226129),(1124,134156726722611),(1125,136905573990569),(1126,1094498968359362743),(1127,70374918914080),(1128,12322934004626561294410),(1129,576511335945879626),(1130,2028466290842674116885172300431366),(1131,127007620407462),(1132,136905507045596),(1133,100063276326966),(1134,1121528813870252208),(1135,391857152744497177),(1136,2028466291749516060052333485178886),(1137,132502963167313),(1138,7626978365443625745080110658355225),(1139,69823878608786598065922194),(1140,134702725243050),(1141,1121523865061089449),(1142,70372502724658),(1143,1121528814205984976),(1144,1116992773347090489),(1146,117570471157442691406618630),(1147,1094504467595583709),(1148,79170877661263),(1149,1657386792527921231),(1150,576510785988329501),(1151,1085494518957400233),(1152,96718234826095207838384153),(1153,12987084355169583439904),(1154,3394597262067920928797),(1155,70374650470470),(1156,576517383058546767),(1157,576523980329648215),(1158,9187577559520203972672),(1159,95660598894617),(1160,576493191252230170),(1161,50583440990233),(1162,238047958810662),(1163,111225898279994890541080623),(1164,8486331036855090659496),(1165,9187573052624927580329),(1166,16376365229),(1167,1121523865060974759),(1168,1121523315976634537),(1169,100617126535337),(1170,100617059377297),(1171,1121529913046130869),(1172,4722848418613416312911),(1173,1855553421395558480),(1174,1094503917638443208),(1175,127558852821192),(1176,1085496718115152076),(1177,1026919682631098536),(1178,1121529911972389045),(1179,1094504467058360499),(1180,69955552220664109067963232467118645286),(1181,75264524646616316440330393),(1182,1089973926376104075),(1183,576496490458316832),(1184,16617195862012337906097615151594356742),(1185,1121523315305275561),(1186,9187564044323275612333),(1187,132506923581644),(1188,103673506144330821719752736),(1189,2271889873848535090615370251567138),(1190,284758853980834210783664201807),(1191,1085496718383251629),(1192,316946806048744554688024018976),(1193,13208337187768711700559),(1194,1121528814205984944),(1195,1062978719844114637),(1196,132506989699153),(1197,136903694655641),(1198,1062974869808316573),(1199,62128581705807),(1200,1540287703248683087),(1201,9187573026783250055321),(1202,1932163545744146464),(1203,13208337187767973437478),(1204,1441187618913452057),(1205,1540279456911450119),(1206,1540294300586934359),(1207,1666456664482406450),(1208,4169450606598625550368),(1210,132506990485680),(1211,596756922814306201434680696977),(1212,4243192539750364536882),(1213,4722884429816101527578),(1214,1044962120432017577),(1215,12618090917005437362255),(1216,170436315250743),(1217,133605830910133),(1218,129205234262155),(1219,12618036865563303231567),(1220,15052993575241854238749),(1221,8670996638725173575848),(1222,1666456664482406482),(1223,1103452285570842680),(1224,1094477526137757862),(1225,792348120785633647347479543840),(1226,289712427268365146958739079202),(1227,13282196222757367775281),(1228,11806749443478283321376),(1229,1414224295265525810),(1230,297137346941367964621597106216),(1231,75264524642109965081100456),(1232,134156593627341),(1233,9187537019976665178265),(1234,136905572950073),(1235,8892357580804700209309),(1236,851283145991192662),(1237,9187564044322738634838),(1238,1085492868750647441),(1239,127558852821209),(1240,1121521666105114777),(1241,1121528814138753193),(1242,1121523315305160857),(1243,4722848418062922276878),(1244,56823978030305914017677344),(1245,136904768413877),(1246,1117023007769755754),(1247,129207381745837),(1248,134155184070837),(1249,136903963140277),(1250,576524531696156754),(1251,11693362429859304327132347453563554128553830514717),(1252,12618090910408166268998),(1253,102816619602077),(1254,930969599633414123439564136481),(1255,129207381631133),(1256,1094478076094529670),(1257,7342819103625987950389369139224592),(1258,136903963148469),(1259,9187577556774378307793),(1260,133606502006965),(1261,576493741612023834),(1262,9187564037178396377293),(1263,134153036505261),(1264,75264524628591469214933137),(1265,1612413468148555814),(1266,12765561280206010277917),(1268,846821113092110890963269541975),(1269,129205167079599),(1270,129205167079563),(1271,96718788228419618550841369),(1272,122105197422654854925770786),(1273,12550840490),(1274,1121529913046163637),(1275,72846451628431127596040337),(1276,133605831155925),(1277,129205234262191),(1278,1094503917571219669),(1279,8892380109250009637039),(1280,14564352146),(1281,113643749955257344492838937),(1282,1053944579131490442),(1283,134155184021661),(1284,132502896558225),(1285,1044962122311000233),(1286,1777875),(1287,133603213615274),(1288,16376103005),(1289,129207784259722),(1290,1040428282691272873),(1291,1085497266528559277),(1292,11585037196439035723823),(1293,1630433364417462314),(1294,1020133624216305994072532320304),(1295,1117025214175502509),(1296,103366643802246),(1297,8966135548799832473746),(1298,96217066455174),(1299,8523413684433464967302),(1300,83568924041249),(1301,1085466478122246230),(1303,765675163806523443),(1304,1040450824424702118),(1305,9187577552374452265113),(1306,40213893525837508601815144717242458150),(1307,111829918476942290041921591),(1308,12549775403),(1309,15369437304),(1310,136904767873113),(1311,1878064824006098994),(1312,576487143736950822),(1313,11437499272096421175334),(1314,1117025764334076083),(1315,94902890714777104454901799),(1316,6369444156507045711141828766867503),(1317,129757137445035),(1318,463043376614364317047404625934),(1319,12282052694),(1320,12215058571),(1321,13356433604645011144746),(1322,9187573048773751275677),(1323,101167352037514),(1324,1121528813870399654),(1325,85771571175457),(1326,1053905541636317274),(1327,13651113095330943262770),(1328,1121528814205796553),(1329,136905506963668),(1330,1121529913650462902),(1331,134156190703789),(1332,12322888959833724805134),(1333,111225898279992691517825041),(1334,1121530463204548777),(1335,1085496717980573866),(1336,8412526042313250930856),(1337,15839232093),(1338,1117025764334076084),(1339,132502896615590),(1340,8120901696),(1341,12550815917),(1342,127008760971398),(1343,1094503917571063974),(1344,126449139376192),(1345,1094503917638443174),(1346,6912794688),(1347,101716571013289),(1348,127008760971335),(1349,12550774954),(1350,14832787602),(1351,1121529910496026777),(1352,1876124),(1353,129207784399021),(1354,129207784300717),(1355,12550791341),(1356,316947410622438421332469669935),(1357,837755298839748666),(1358,12617359453),(1359,1860030631871332366),(1360,132506923630768),(1361,12322906976431257542726),(1362,12987485179384709775377),(1363,1121529910495944877),(1364,136905507045564),(1365,6494028618853308776584),(1366,2028466291749516073564784185065478),(1367,1099010266178748588),(1368,936845490858958993),(1369,1058470169796796554),(1370,15504023778),(1371,1098993769745629248),(1372,1058448729185837225),(1373,127005405601927),(1374,15906709713),(1375,11812593799),(1376,1085496717980590253),(1377,130303873360038),(1378,1585329197416046624),(1379,101716638163113),(1380,12416573609),(1381,111225898316026438285582384),(1382,134705611301043),(1383,136905036882101),(1384,576508586428203033),(1385,114907555790880),(1386,35738154893344),(1387,134156593750204),(1388,12765628834750780792858),(1389,1121528814205477009),(1390,13355929156955920621615),(1391,1094503917571219657),(1392,75264303281175583411101849),(1393,35737819283481),(1394,136349643120727),(1395,10201538649),(1396,16644243545),(1397,10201276494),(1398,1053925882802675799),(1399,1089954680358510679),(1400,8929061902373466046630),(1401,129204428857483),(1402,136905506914492),(1403,15637799081),(1404,127555698098265),(1405,70730536080009972552138919),(1406,124526295972601400738316336),(1407,846738858258849840),(1408,7969822201690302128264),(1409,1103507266723184821),(1410,127005875372207),(1411,1085496718383227025),(1412,10268786742),(1413,14564303000),(1414,4722659249284238802973),(1415,12322888959833657434129),(1416,1067482316517802038),(1417,127008761241766),(1418,13208386729564038815782),(1419,14027415690),(1420,15772459234),(1421,1925349),(1422,136905507012792),(1423,9187573055373639614631),(1424,5050921701503652777108331113562265),(1425,85766202204185),(1426,1040432130981437511),(1427,100616790687878),(1428,134156727894237),(1429,1121528813668753581),(1430,8707921672960638042284),(1431,129204898619563),(1432,132505916629165),(1433,1121523863249158325),(1434,68915413334124902462079110),(1435,1116991675178483832),(1436,13355924648408021327914),(1437,8892389116999019921579),(1438,132506721845421),(1439,9187564041573221212305),(1440,132505916514461),(1441,13651113095330339184727),(1442,41209759624445676925258154443335393312),(1443,124806650757288),(1444,8412557571359201657000),(1445,68915413320611904489603206),(1446,9150404794861318774800),(1447,6490985146439458115534816635379744),(1448,132502896590993),(1449,120957890175121),(1450,18777373889419200718953653516160606242),(1451,136904030462136),(1452,136903225057464),(1453,3456953106260421053619679114130149177088213039),(1454,1040432681274720431),(1455,1040455771018829958),(1456,1396179110363332663),(1457,1121521114201645228),(1458,12550840498),(1459,100615515619352),(1460,810742502202212376),(1461,1053941280395296874),(1462,6936552298993454350368),(1463,98967590600782),(1464,9187564043773586899120),(1465,1121529913650503862),(1466,871582631673192084172347998240),(1467,75264635327079107953885337),(1468,2434166482744992868098160277864488),(1469,9187582063123052830896),(1470,66526628151328),(1471,66526627758105),(1472,8928908745346887942176),(1473,66526359715872),(1474,170435509944375),(1475,68915560944110687472648338),(1476,96718788444595699669393440),(1477,16443154561),(1478,16711983320),(1479,827014676888993628745944915982),(1480,4722911454162376327200),(1481,1121498023584800846),(1482,1099011913835569335),(1483,1067480117562171565),(1484,130306087952529),(1485,96768768680071),(1486,79169132552207),(1487,316946805606018193319367401504),(1488,810745251450986582),(1489,9150666051479267565734),(1490,282280555275775397087943393307),(1491,15839207605),(1492,13208337187768711438383),(1493,1085466478122491990),(1494,133605830836370),(1495,96768768688167),(1496,125357010673832),(1497,1085496718316142761),(1498,13651108587333000773682),(1499,8892357567608949940381),(1500,16617053857906804223007045228454862882),(1501,72846193193858565427011729),(1502,13577380161132188532753),(1503,18777373889420711876228171802628988962),(1504,1012665177679282903948303024157),(1505,1121529913448669351),(1506,16617053870288320457410606062308229154),(1507,85767141941275),(1508,1558295504352665629),(1509,1121521665232511129),(1510,16617236436732647413787316113671258146),(1511,73148535320217816925634729),(1512,12987084338676909056032),(1513,1693423836756484184),(1514,9187523509178923942041),(1515,9187564046524983091353),(1516,1085496714625106064),(1517,14942313110800872046658),(1518,170435509936178),(1519,1121528813870317752),(1520,1360181098864492558),(1521,8966158054153451397289),(1522,8412557571358731862155),(1523,1103507265045233832),(1524,75264524628591471094071449),(1525,1121528812863422633),(1526,75263602102221206694822057),(1527,120958427046041),(1528,792719855811911816),(1529,75264044819573176335163545),(1530,75264598469623604367458406),(1531,1121529913650028701),(1532,62870784240547108872134734),(1533,4464621008333423632416),(1534,127004733890631),(1535,1026937276696207517),(1536,127008761127081),(1537,75264598447079768043471001),(1538,15503999142),(1540,186346028561807060388890535836667759849867220559257679),(1541,1099011915513299115)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076050,get4 s2076050 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076050 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec424e87af0751 0x11d427a84f90966 0x18842d885ef10ba 0x1c241a487d90f5a) (w 0x1c0428481770632 0x4ec00041778dfa 0x24a41d684470696 0x13dc27a83b108aa)) (q (w 0x16c444384b312d6 0x13f43d882ed0b46 0x1bdc34c87050fb2 0x13d2338c6f90dfa) (w 0x1ec42f784b308ea 0x2fc33885090f5a 0x1c2c11883831372 0x6436d86f902ee))) (q (q (w 0x22400b850902aa 0xf144c784f682ab 0xcbc29844758762 0x136c47183cc8a63) (w 0x2db43ff860f08ea 0xe0c338c7d90f5a 0x93c5f546978462 0x93426084e48f5f)) (q (w 0x1e4e231879291e7 0xf9a4b9c0f712cd 0x294a4c7c97311c6 0x13f449488870762) (w 0x1d6c3c182ed0692 0x279e3be874d0e7a 0x17e45c98b5717d1 0x18dc59f8bbb1082)))) (q (q (q (w 0x267c3ab45f99052 0x18ec3ae8b3f1532 0x2daa516c3df0eb2 0x2cfc5dd88411796) (w 0x3022529c8290c86 0xbb44c784470c32 0x1f642cb8829145a 0x186627e88870b9e)) (q (w 0xbb44cf80ad0e91 0x1d0c31c874f167e 0x111c54e8928945b 0x1b9437882ed11b6) (w 0x28b427e88870c32 0x4d44f385f914a6 0x20a4547827107be 0x6740cf81950a12))) (q (q (w 0x5dc37c45f9802e 0x5c0aa85f90032 0x8c41c184da82ef 0x17ec55745f98a12) (w 0xe0c26c84b309ea 0x1bbc3c2874d0462 0x17ee28487ad0c1e 0x111a30cc5090d2d)) (q (w 0x2d6c52284550fa2 0x19241768bbb04de 0x18643a0875f0f02 0x221c29e855b1052) (w 0x27c234bc50909fa 0x8ec467890317b6 0x208437986710532 0x1a5436f86e50dc2))))) (q (q (q (q (w 0x1f643ff81950dce 0x2ff43a446718a12 0x60407b84490652 0x70c3f380ef02fa) (w 0x1d2c3a882ed04de 0x19c434b87430e62 0x165c2ad88870bf6 0x14243ec853d09fa)) (q (w 0x5c0ce819f032a 0x1c1c30c870a8303 0x5dc0c080190db6 0x5c0aa819f032a) (w 0x60615f840282ef 0x17d22fdc9730ead 0x1e7c1b2846503b6 0xd9649683e1085a))) (q (q (w 0x1a5e4b985f90ef5 0x7ac16283650571 0x2fcc27443658f26 0x25cc1bd841312b6) (w 0x268c4c549e78c26 0x1272516c8290862 0x10241eb844b112a 0xdec4e482bb145a)) (q (w 0x21744f3877715c2 0x13f431085a30b9e 0x1d6c3c183490fb2 0x20a4377874d0e7a) (w 0x24ca44ac1491806 0x2a842308435159e 0x20a41388149112a 0x3dc2058776912b)))) (q (q (q (w 0x70c22587e701de 0x13d4209826f04e2 0x156c30784b30bf2 0x142429e87ad0f62) (w 0x1e143a683830462 0x6540cf88950dde 0xb7c16a48958a12 0x279e550809f08c2)) (q (w 0x65400b8829112a 0x1c1a44ac17702aa 0x5dc44a870113ce 0x5c0aa819f032a) (w 0x28e410d41558112 0x5de29e855b1482 0x213244acb471425 0x28e62848a2d818e))) (q (q (w 0x202a529c2830d4d 0x202e24780bf0656 0x2256499800b1129 0x1d7a2a4c5490d1d) (w 0x1d02547c6e50462 0x2cda54cc6e10462 0x213254ec39f0462 0x25942bb4b5b817e)) (q (w 0xcc405f829f0b1e 0x1424399875b0d02 0x1a341bd896c92cb 0x120c2098b1d09d2) (w 0x1a2c33e82270662 0x15e42f780bf0536 0x14f43d6884d0b46 0x163a5ddc5090fb2)))))) (q (q (q (q (q (w 0x19fc05f83b70f72 0x25945dd87310e9a 0xa141448a910a12 0x2fea2c7c28b04ea) (w 0x1d6c340875f017e 0xe0c41849658dca 0x2f2e33e8741017e 0xe0c14d88010799)) (q (w 0x1a2c34785490662 0x2b143c248018a12 0x20c42bb83830ffe 0x2f2c40080bf053e) (w 0x220c48b48018a12 0x15d43cc885709b2 0x15241c1829b0ae6 0x1f5c1db868f0cfa))) (q (q (w 0x200628488010762 0x207c05f83b7173d 0x2004398874d0cfe 0x9d4284858f12ca) (w 0x2a9431d458f8516 0x1ffc5d88b3f0f5e 0x1a0405f829f0aee 0xa2c13a85090e66)) (q (w 0x3dc41b8a349107 0x2c003800d07f6 0x15bc44a8b470bea 0x2b6c516862a92cb) (w 0x10d412784e309de 0x142433a867d12ca 0xa24145828504ea 0xe7c4b28b6e946b)))) (q (q (q (w 0xedc418837b0f5e 0x9d42848a35017e 0x1eba418c289050a 0x1a9c05f83b70f72) (w 0x2a4444188310cfe 0x9d41458289050a 0x20c630b829a8f73 0x17e2441c5090a92)) (q (w 0x2ec45a2838316ea 0x142439986e50ebe 0x14245ad8882946b 0x163c3dc828b04ea) (w 0x8a428a458f802e 0x15e4196829d0b0e 0xe041be853d0b52 0x1da435a86ef0a12))) (q (q (w 0x1ee634580bf0e56 0x233a441c7c70eed 0x1a2c05f85090f72 0xe0c42c47b98fae) (w 0x1d343dc873c90b3 0x1ee60cd8197033e 0x2a965b78b3f0c6d 0x2dc24b2c965073d)) (q (w 0x1a9a5a2c435049e 0x6745528b4512ca 0x21625adc19503d6 0x1d0454c83b7017e) (w 0x216628487330cfa 0x15dc3cc87ff1469 0x2a3c05f829d0ae6 0xa2c13a85090d02))))) (q (q (q (q (w 0xf3447185f8946b 0x1f643d687ff0c1e 0xc925b8c3830a12 0x2dd6176844702fe) (w 0x21fc279868908aa 0x1ec42cb88870966 0xf1c5cfc7d909fa 0xe0c56a8b710762)) (q (w 0x142434786750a92 0x1a5a42cc859032a 0x2f2e5508bb30826 0x19240148ad300cd) (w 0x16d628483830b6a 0x2b4e1188bcb0f01 0x2fc1db85b5119d 0xa242848a3510b2))) (q (q (w 0xa2c0ca819d03d6 0x19a2dac275050a 0xa7401485770a36 0x1a9c31c80bf076e) (w 0x16d43a1867f103e 0x6540ce87b916b6 0xa1414582890b1e 0x146e13a80170a12)) (q (w 0xcc43d6840712bd 0x23644e48708880f 0x245c2418455133a 0xec41da83b3078a) (w 0x1eb420385a30bde 0x134412784190fb2 0x45c19886fd0a12 0x1c2c11888308b1f)))) (q (q (q (w 0xa3434d858f0b6b 0x1b6c13a8509051e 0x163c5dd88008b1f 0x1bf437c82750e0e) (w 0x19dc54d880a8b1f 0x1424147816f02ea 0x2a6c48247b984ea 0x256c146837b0cee)) (q (w 0x9d42848b3f12ca 0x1bf43dc86f90e02 0x163c51c86330b6a 0x163e36d82750a12) (w 0x104c1e985c912e5 0x123438180bf0656 0x1fcc33b8a9b091e 0x256c34d828f02ea))) (q (q (w 0x1c042848b451362 0x11545ba87048b6b 0x221c25984f310fe 0x1f6427e87b10b2e) (w 0x2dc41d8893f078e 0x16d438582310706 0x67438386331082 0x1bf42c78195033e)) (q (w 0x146c00c86db0df2 0x55413a80170a12 0x146e21884e282ab 0x5522c7c4bd049e) (w 0xa3434d41558112 0xac4ae45b5851e 0x172602480611732 0xdd23dcc0bf1619))))))) (q (q (q (q (q (q (w 0x108428a8587068e 0xce419b827904ee 0x183c1e6829b0bf2 0x11d42d187ff0af2) (w 0x1ccc3ec853d0f5a 0x8c41c189b90a12 0x202e09c8b389003 0x20c655183711251)) (q (w 0x1fe4f0807f0161 0x21664298049036a 0xe04482c32f0f69 0x7ac024807e92bb) (w 0x26e605f867c80ff 0x108420f83b51799 0xd24251442192be 0x12ec51b4a35839a))) (q (q (w 0x233c39f860706fa 0x8b414a8a550a72 0x188442e84d1044e 0x1cdc39a86a10a12) (w 0x1cfa25dc27704f2 0x2aa4586c4b3146e 0x1204209845509c2 0x2d161bd83cb0906)) (q (w 0x4ac096804b17a9 0x17245fc88a316de 0x132c5a283cd0656 0x12ec3ea80c70c6e) (w 0x14f42bc87d90ffe 0x188442e87ad0bde 0x1cf439b87330a12 0x17262598a368257)))) (q (q (q (w 0x2d1657a8b0d09ed 0x31c5c981b50c6d 0x4ac150858d17d2 0xec429e85790976) (w 0x2d142c583bf077a 0x1424310885d0e66 0x2c34272412b8e6e 0x4ac14d822714aa)) (q (w 0x14f42bc83bf1362 0x21743998b450e6e 0x1ee2095c5090c42 0x4ac33e44bb8a12) (w 0x1d72095c4bb0dc2 0x89c22a8aa916c2 0x14f42ad8407122e 0x1ee628487ad0bde))) (q (q (w 0x233c2d4895d0639 0x142411682950a2a 0x1fe0da807e863b 0x18ec59f84cb12ca) (w 0x1d6c18e82a1018e 0x142429e85790f72 0x1aa43a9827704f2 0x2592393c7550e4e)) (q (w 0x245c3ad846f17ae 0x13dc27c84c908aa 0x17bc3aa87270762 0xc72393c5090f5a) (w 0x101c35a87690e56 0x8523dcc509044e 0x14f42ad8a4104ba 0xfbc1c08424961b))))) (q (q (q (q (w 0xcc448b8aff0906 0xc40204b758a12 0x116c1758309075a 0xe041be88310b0e) (w 0x97c1d540318796 0x1b42c38185068e 0xf34196832f0083 0x145429185e70062)) (q (w 0x1da4395850f0a6e 0x32c07b80f116ea 0x1ee415080c7161a 0x16c42cb861f09a2) (w 0x15342bc87d90ffe 0x14243d685ef0a7a 0xc2613b82790976 0x2594263840d17d1))) (q (q (w 0xdec4ad87af09ca 0x89c14a8853119e 0xa94191445b8a12 0x187c1e580310546) (w 0xc63ec85b10b2e 0x10415182a706e5 0xc41e6832d065e 0x14dc28a85230bce)) (q (w 0x1ffc2d885a30a1e 0x10629e854d0fb2 0xdc3b2846912c9 0x1d8456e8b3f0996) (w 0xfa41f583ef0c7a 0x32c07b80f10082 0x116c1508b0d018e 0x14f42bc830908ee)))) (q (q (q (w 0x142425d84fd110e 0xa96393827704f2 0x1e0c153c4610efd 0x115451b8479122e) (w 0x2bd427b84f90966 0x17bc39382a50762 0x217427e88870f5a 0x2592152c5090c42)) (q (w 0xfa659f84cb10b2 0x18f6429863b0eb6 0x1c9e0e683490fed 0x1c9c3c183e90c8d) (w 0xfa64298a550c7a 0xfa420383c515fd 0x213414d80c7044e 0x142429e8579054a))) (q (q (w 0x31c0788040854b 0xc7423b82a1161a 0x142429e85790612 0xc2613b82790976) (w 0x2bd427b85c90d19 0x258c393868c8b93 0xec4184829b044e 0x1a0c337867b0b92)) (q (w 0x14f42bc82a50d02 0x12ec284862110ba 0x116c20386ee854b 0x2632184c509044e) (w 0x12cc378879f11b6 0x13d455486ed081a 0x93c22a8831073e 0x101c198891715fe)))))) (q (q (q (q (q (w 0x1eb42f787d90b2e 0x116e284862110ba 0x1bbc59f807f073d 0x31c31884cb08b6) (w 0x14f42bc83090542 0x1bb203fc6e90a12 0x115423c89171622 0x89c5f443098a12)) (q (w 0x116c03f86ef0536 0x132426383b1077e 0x19d418484f509f2 0x4ac15286e90dca) (w 0x14f42bc81550976 0x13f444387ad0bde 0xb3a03fc509002e 0x19f426380bf04f6))) (q (q (w 0x21041d8858b0782 0x1cf431b8b450b1a 0x217439987370dc2 0x1eda095c5090c42) (w 0xa9635a87690e56 0x1ebc247846f12c9 0xcb45c6895b054a 0x25741bd837d0656)) (q (w 0x9dc14b88cf0b52 0x65c0cf81950a12 0x131c4f042a58336 0x26c44ad8965109e) (w 0x18ec3ad8b3f1082 0xc7c3be42cf8eaa 0x116e3c1876b0632 0x132e126824f12c9)))) (q (q (q (w 0x116c0f58bb707d2 0xfa627e8887059e 0x1cb43b6837d1789 0x233c2d4895d0d6e) (w 0x1424113829912c6 0xc6418f86888b1b 0x8a42c6431f8d1a 0xfa418f80bf053a)) (q (w 0xa94393845b03d6 0x13f4443853d0af2 0x4ac167819b032e 0x14240ca819f033a) (w 0x11e4153845a854b 0x13e42598455146e 0xa941d88af509ee 0x188442e84fd110e))) (q (q (w 0x67c0ce812b059e 0x1bba152c509032a 0xa9418486e90396 0x67c0ce812b059e) (w 0x17bc443807f032a 0x5c28487ad09fa 0x55412d801902aa 0x3dc078894a80ff)) (q (w 0x2c34400827904ee 0xb4429e85790536 0xe0c5b68475079a 0x183c2fc87d90ffe) (w 0x1cf2095c5090f5a 0x4ac0ca819f0c32 0x1cd437087411532 0x1dea095c7230d42))))) (q (q (q (q (w 0x1e7c47b83d70f8e 0xefc51b87810f0e 0x1a3c25983b11062 0xe0c27a84f90ebe) (w 0xcc448b8aff08aa 0x1eb42f787d90b2e 0x188442e84fd0b9e 0x252a152c4bb0a12)) (q (w 0x9dc07b80f10a62 0xa6c586847504f2 0x1d7c54785f91722 0x1f643ff87530d52) (w 0x1eb4307853d0af2 0x1aec18e42a78a12 0xb3e118872f0ee2 0x3c402083f1105d))) (q (q (w 0xa8458680c70196 0x183c29e8579059e 0x9e425d85090f5a 0xe0c26c404184ee) (w 0x115423c89bd0462 0x142427b84f90966 0xdc3f089bc81e3 0x109c1e6869700da)) (q (w 0x148c2f385d50062 0x143c29b85350a2a 0x15343ec87ff0b62 0x8b442684bb0b9e) (w 0x1aec3b8872f0452 0xb1c51c86490f0a 0x8c41138a3b0b16 0x3c41d880410536)))) (q (q (q (w 0x1eb430784fd110e 0xc6284853d0af2 0xde520821304c5 0xa6c2a48031026e) (w 0xa9c07883b10082 0x14f428e8579054a 0x13f444387ad0c1e 0xc625d812b0a12)) (q (w 0xec426a89590799 0x13d427c86ef0966 0x2084379830915fe 0x1f643ff80310dca) (w 0x221c3d6860f0bde 0xc6095850909fa 0x1063af86190eb5 0x1cbc3b886bb1771))) (q (q (w 0xe0c152c37d065a 0xa5c46785a912ba 0xa92153c50904ee 0x8a446785a912ba) (w 0xa6628482990462 0x25dc16384270d2d 0x14d41de858b0baa 0x1aec3c286490d1e)) (q (w 0x261a152c7730ee2 0x17542c28423068e 0x1cac4f88535065a 0x14c45e983cd0d6a) (w 0xa941c185f90c32 0x183c3ec87ff0b46 0x142427e85cf0f5a 0x6740cb819f032a)))))))) (q (q (q (q (q (q (q (w 0x2922152c3b10336 0xa7405f82a5038a 0x3c41d882a70532 0x14742ad85790082) (w 0x221c3d6860f0a7a 0x67c0ca850909fa 0x10433886ee8083 0x1fc0958031033e)) (q (w 0x55412d8019002e 0xcc421084828063 0xc604480308083 0x90c36f85110ab9) (w 0x7c403582130236 0x29040288053019e 0x4e43f0859313b6 0x1dd203fc53d0a9a))) (q (q (w 0x84c52040f192e6 0x271a095c1390b26 0x1f2a121c509017e 0xa6642984ef08ce) (w 0x2c842cc885f02a5 0x28d439f82a596e6 0xa414c8b2d07ae 0xa3439d8b6f154a)) (q (w 0x19f431b812b051e 0x9d412d87330dc2 0x89c429862110ba 0x23644e4877e854f) (w 0xecc1da8455133a 0x245c24183b1047e 0x2cfc3be8331080e 0x8b4147828d16d6)))) (q (q (q (w 0x1bb43ac86430d12 0x17bc3ec85a309a2 0x214c42680c70f5a 0x14f42bc829b044e) (w 0x191a163c50904ea 0x120c51a8413163a 0x18ec43186450c62 0x13cc1ae875c859f)) (q (w 0x101c3ab83b116e6 0x173c372875b0f8e 0xc76310885d09fa 0xc7e19183a106e5) (w 0x8fc1d983b5133a 0x134419884070906 0x17bc3ec85a30b2e 0x28d43c1423f8f5a))) (q (q (w 0xc74152823f0dde 0x1eb42f782cf0052 0x2cb41eb862110ba 0x191a11fc11704b6) (w 0x18ec3188b1d146a 0xf5c11f8adb086a 0xa3c1468b2d112a 0xa64429862110ba)) (q (w 0x2d5c46c423f84b6 0x1fcc4f08a6f07ca 0xa96429816f02d2 0xf5c2a187c70d0d) (w 0xa941488b2d0992 0x1a0433a862b1776 0x1fc1638299047e 0x31c14d8227054e))))) (q (q (q (q (w 0x12ec42685790b9e 0x1424048853d09fa 0x134413a825b002e 0xa3c5b7407f8112) (w 0x26c44ed895b178e 0x1cec4208b3f0272 0x9d439b86370e7a 0x1df423c875a847f)) (q (w 0x11b426587ca854b 0x11540ba84ef054a 0xf5c41b42a587ee 0x70c0e684490f06) (w 0x1bbc09c859305da 0x1b92153c77d0eb6 0x3c437642c78bf6 0xfbc43386ea81e3))) (q (q (w 0x1e8c078847907ce 0x1440298263019e 0xcac1638b8f02fe 0x123424789550826) (w 0x9d411f82a5054e 0x1f642d18597032a 0x221c2e7853d0a3a 0xba444d40f189fa)) (q (w 0xa3c42d83b10d0e 0x256c1f28b5b11b2 0x19043c989b10f3e 0x6544aa81eb033a) (w 0x1eac200423f88c2 0xb1c11f82bf14d2 0x27c4aa84130656 0xa960ca84611542)))) (q (q (q (w 0x28d43e38bf50f05 0x5a459642a78dde 0x5f452142c7889e 0x73414c8263044e) (w 0xf5c5328783058e 0xa943ad86ef054e 0x165c0cf827504b6 0x14f428e855b0fb2)) (q (w 0x188442e84fd0b9e 0x1e7c20989e28533 0x1e4c2308aa101ee 0x1b8431b873d047e) (w 0x173c07882990e66 0x65c0cf819509fa 0x224284819b033a 0x5c12d801900fe))) (q (q (w 0x1e042fc86ec80ff 0x171c0e480ec81e3 0xb0405285130552 0x33c03584490546) (w 0xbb41f38aa313b6 0xcac07881390b26 0x654246848f0826 0x1f642cb819b032e)) (q (w 0x13f444387ad0c1e 0x2e14099423f8a12 0x7345238a428533 0x12b403b87ee8547) (w 0xaec18f42a58956 0x1dfc15283e3081e 0xa414c81230546 0xf1c5cf828d16d6)))))) (q (q (q (q (q (w 0x8c42098243127e 0x1ac4078838316e2 0x11e43c087290eca 0x13bc278830913a6) (w 0x96c11f845502ea 0x6740cb819f04ea 0x1f642d185970336 0x17bc29e851d0ab6)) (q (w 0x13f444387ad0c1e 0x265211fc1950a12 0xa8c2c9835f038a 0x1d641c18b710f62) (w 0x1d4c354875f151e 0x66c0cb81950dca 0x142429e851d0ab6 0xe9408084468533))) (q (q (w 0x2dc44ed81c5076a 0x1cec3a081390b26 0x8fc35087350dc2 0x67c0ca82750532) (w 0x13f4443819b032e 0x22dc3c141c58a12 0xa8c0e184490966 0x4e42c982ed0f62)) (q (w 0x1d6c37783830462 0x7143c2873d0efa 0x14742ad819f04ea 0x142427e88870a7a) (w 0x28d41f08786838b 0x8fe1eb85f90d2e 0x208437989cd0f69 0xa6628487ad0c1e)))) (q (q (q (w 0x17e43af823f0e81 0xb1c209832b0532 0x96c2308aa1013e 0x173c3d6860f032a) (w 0x1424310885d09fa 0x12ac31184ac847f 0xf5c1f088828533 0x12cc3c1828d0532)) (q (w 0x90c3d882a30d16 0x1da439583830462 0x1e1439e86ef0d6a 0x9d412d81c5047e) (w 0x156c0cd8197033e 0x13f42e7853d0a3a 0x96c00c80890a12 0x554018807f002e))) (q (q (w 0x1a5c1f386ea838b 0x104c216832b01e2 0x2b4a078c48d091e 0x3c422a830908f2) (w 0x3c40db8b4c81e3 0x1524147828d153a 0x1baa078ca8f1532 0x2b4c5d9841312a6)) (q (w 0xb1a11fc4411542 0x6dc230823f07ae 0x2a7454c825b01e2 0x2d342a4828f051a) (w 0x8c4095878081e3 0x4ae29e85790536 0x8ec0208459122d 0x208437986ef0dda))))) (q (q (q (q (w 0x4ac37386950dbe 0x15e414d87ad0bde 0x1dea095c5090a7a 0x28d43e387871072) (w 0x245c22a82c707ae 0x96c28482310f0a 0x8fc09a8036847f 0x173c3d685ef0a3a)) (q (w 0xa6c310885d09fa 0x142413a853d0af2 0x294029857c806f 0x276c0c2841f0146) (w 0xecc1da81370906 0x257c11d80410662 0x1b7c41086f30dde 0x4ac01b86e70d2a))) (q (q (w 0x2245478a9901e2 0x173c44380c70536 0x15e42a685ef0c1e 0x13f425d884d0b2e) (w 0x14243ec853d0f5a 0xc403f81c504ea 0x55412d80170032 0x26c4022805e8063)) (q (w 0x29428840378132 0x1e7c349844c8083 0x10a449d4045858e 0x114413a899a80ff) (w 0x13a45ac87c505aa 0x2e1a078c9d7098e 0x10d458e412b8116 0x115449b826c826f)))) (q (q (q (w 0xf7c2248443026a 0xf642e5415587ae 0x263c38e41c5857e 0x165c2e781950f1a) (w 0xbb43ec84fd1482 0x7340e2423b81ee 0x7fc14c41c58692 0x210c25e8837121a)) (q (w 0x141438e81c50e3e 0x3dc37a81390476 0x5fc0bb41c58dba 0x1f6411d85970652) (w 0x1c3c38982ed0e22 0xf24309417781ee 0x17442cb85a307ce 0x28ca0bfc3d90f8e))) (q (q (w 0x243401a8bb10566 0x1c740bf871f097a 0x7140bb88430a0a 0x1c5c38c8a8107c6) (w 0x1c4c38787110dba 0x21c51341778e36 0x5fe176878d0576 0x8d425b81650139)) (q (w 0x73451b83af0b26 0x156c3ec85b10692 0x276310885d0a7a 0x21c1bb82bb144d) (w 0x1060518040838b 0x7cc0b283b70501 0x1044ed83ad04d2 0x3b42e285c70ada))))))) (q (q (q (q (q (q (w 0x1c8453c896b013a 0xf5c0bf871d00fe 0x147444384790892 0x13f42cb85a30b62) (w 0x1a7438a87d90a7a 0xbb438886dd0e1a 0x4e41fd870f0e26 0x1fcc34f409d8d86)) (q (w 0x12f4126824f121a 0x1fc21483df163a 0x8d642185050e3a 0x1c4c03f817f0e39) (w 0x163c5a3417f8e1e 0xf7c56781550512 0x5fc1eb844308aa 0x1c3c389871b05da))) (q (q (w 0x8ee0e2871082ff 0x8fe53c87d90b46 0x24a41e6832d11c1 0xa2c0aa42438a62) (w 0x4ec12183b70cf2 0x25ac11f83d70892 0x1bd40bf872114f2 0x165c2d187ff110e)) (q (w 0x8d43ec84fd013a 0x1c5438d82ed02ee 0x1c3c38886c30d3a 0x28da04ec0310e26) (w 0x1c7a09dc625147a 0x217409d815594ca 0x104c3e383d70c42 0x1b7427e85cf12e6)))) (q (q (q (w 0x1c8453c83768277 0x1c443ec85a30276 0x1c4c3878a810e32 0xcb419788e08277) (w 0xc8c1d4805100a6 0x65401b41778652 0x54c5a3818312b6 0xba4228885b026a)) (q (w 0x2c3c31a8b3f02ee 0xec42a685970b62 0xc6446c85d30ba2 0x1141eb83e50f8e) (w 0x210c282871d08c2 0x1c5438b86f50276 0x27438987110d3a 0x1c6407b870f1502))) (q (q (w 0xde01886c30dba 0x1f642d1834906f1 0x173c3e383d702aa 0x1c3c38886dd09fa) (w 0x29e4483413b8e26 0x1c64388813b0e42 0x1eba09dc70f1502 0xc2c186889513ba)) (q (w 0x21ec226879f0292 0x2cfc31a415388c2 0xa242cb8b47161e 0xf943e38c030ba2) (w 0x268c38e815307ae 0xdc09d88430a0a 0x1b7436187170e32 0x274018870f0e22))))) (q (q (q (q (w 0x26c420986b8806f 0x11422a846711f6 0x1c3c38b807f0e3a 0xf8451a871e8277) (w 0x14cc2c3415387ae 0xed420f81a10192 0x2e0c24083b70766 0x1c74198895f11f6)) (q (w 0x1c54022845508c2 0x1eb42f7870f0e1a 0x4ec3908a790e26 0x18842f7885d02a6) (w 0x1b7404886f50f5a 0x2252022c7130e22 0xdec57089210512 0x1c4438b89a3038a))) (q (q (w 0x3263ec85a3008a 0x10a423089d70fe9 0x13dc3fd86788277 0x2ec20a9c3b1076e) (w 0x257c1bd8ae1136a 0x1c5c09d871d02a6 0xd244e284b304b6 0x3241eb83e10e3e)) (q (w 0x114389870f0e22 0x1c8453c823a808b 0x168c04e8037008a 0x1c7a064c0310fb2) (w 0x1c4406483e112da 0x1143908a790e26 0x1f642d1809d006e 0x235c1a140458062)))) (q (q (q (w 0x15bc0778b070b4e 0x3c4113824f1486 0x255421483fb039a 0x262a064c46111de) (w 0x3c61fd856f0512 0x3c43d7812113d1 0x14742d180c90dea 0x127430286030ab6)) (q (w 0xd241eb84b31716 0x10a4230813b12aa 0x2dcc38e871f00fe 0xdc02288430a0a) (w 0x1c5c3888713013a 0x18d2018c0310dba 0xcac199848f036a 0x11626084e2806f))) (q (q (w 0xc203fc0ef1511 0xedc33c40318112 0x1c742378036813b 0x205c4b640378662) (w 0x3c60b389328193 0x3dc58a413b825a 0x17d40068bac82a7 0x7fc10584ac82ab)) (q (w 0x5565a3815482ef 0x5fe26286b309ed 0x6864c485210025 0x71644a8b471631) (w 0x2aba11ac3d915b9 0x13da11dc0e7098a 0xa3434f423f913e 0x2c00386aa8487)))))) (q (q (q (q (q (w 0xcc43da4281801a 0xa063aa82808533 0xa8e19583311141 0x3a153c2470a9d) (w 0xa3c121400f8c7e 0xaa647e86788487 0xb1e05b83b10c35 0xb3e3888ad10cad)) (q (w 0x5fe0bf890b0e3d 0x1c3c16780370d3e 0x1c4432b83850e26 0xdc02482c6859f) (w 0x1c441c2870f0d3e 0x30c31a80bb0cf2 0x1c4c0bf8657059e 0x1263888657070a))) (q (q (w 0xdc14781ed0cf1 0x1a7c14682a8806f 0x90c33c4037806e 0x1c3c02480370176) (w 0xc432b83850e26 0x24aa01bc71102f6 0xe143da87ad08ea 0xf8438f40498e22)) (q (w 0x1c642108611096e 0x1c7424084150332 0x115423c871b1542 0xf3426d83b109e6) (w 0x17bc30788870966 0x1eb427e87b10b6e 0x1ed405d86790ff6 0x4bc39082a30092)))) (q (q (q (w 0x1c3c11382490252 0x1c4c38a870d0d3a 0x5ec0188657070a 0x19a024c0370e22) (w 0x18d40db82a30262 0xcac19883330e3a 0x25f4540412f8e1e 0x168c38883770576)) (q (w 0x2fc452b417f8fb2 0x5fc09681270262 0x2ec06186790c6a 0x4bc3d685b707aa) (w 0xe1438780370092 0x1c440bd80310cae 0x12606485b8806f 0x202064c3850cc9))) (q (q (w 0x20605880b706da 0xe6a097c5f5106d 0x2c7441689f90872 0x6662308b2c82ff) (w 0xcdc19c838d0b0d 0xa8e0718bce8487 0xaa62db8333153d 0xb1e00580071695)) (q (w 0x1ef2167c9df155d 0x2a6c37e4309882a 0xc7600f88c48633 0x2bc218fc3310cb5) (w 0x102a089c9190226 0x1d321a1c109025a 0x1d2a1aec669070a 0xe1437d436d95da))))) (q (q (q (q (w 0xe1433f43a58caa 0xe1432f43bf8c96 0x194170802e8793 0x4c417342e180be) (w 0xb9e0bd878a8263 0x7621f4c08916cd 0xa2c2da41d98506 0x107e2838a6a880f)) (q (w 0x2b2a210c5070fa9 0x7ac428442389fe 0x10961f68424888f 0x2caa22cc0e71139) (w 0x9245f6445b81d2 0x4061f7810088eb 0x27821f7c0e908e1 0x3842ab447181d2))) (q (q (w 0x13560748bb68997 0x240a0fccbd303f1 0x38c23a44f18a02 0x143e281854a88eb) (w 0xc12288c5031721 0x6d4238430583d6 0x135614784d488e3 0x24ca289c08d164d)) (q (w 0x284403452382da 0x14ce2598aae8a63 0x25e229ac0a10d11 0xafc3ab453787b2) (w 0x1c922a5c37712da 0x34c53e45578f46 0x1576003800b001a 0x15be34380a10ead)))) (q (q (q (w 0x35a2bec1031065 0x43421f40d783be 0x163e1c186fa8b1b 0x201413288c913c9) (w 0x163c38542658abe 0x163e1db875e8abf 0xb822dac1411265 0x18d22dcc18f02d6)) (q (w 0x31432a45c78186 0xcc455145c98dea 0x9c41448be48b97 0x17ee1db859e8ba7) (w 0x51e2e9814717c9 0x2b122e3c5c70cad 0x27438945d3876e 0x180e13a8998813b))) (q (q (w 0xce41aa81f116a9 0xa7446782fd0b7e 0x12ec05081ed1792 0x1eb42b8827b076e) (w 0x95a17ec7d90b62 0x4d450d43558c2e 0x16fe1a48bb48977 0x632302c1b11245)) (q (w 0x264a308c1b10206 0x662309c7ad0ae2 0x1c3a30cc87b02d2 0x224431d46239502) (w 0x1bd411a871e8c7b 0x18a211ac71b0e32 0x2ce2338c0c7018a 0x1c6c387869387b2))))))))) (q (q (q (q (q (q (q (q (w 0x18d234ac71f0e26 0x1a5e52d8679017a 0x6440c981290b69 0x1aa60ca818c8b6b) (w 0x18ae05c80c10c55 0x12b2355c0fb10d1 0x1ace27288cb115e 0x1b84318841f0ddd)) (q (w 0x1ae62fe86dc8d6b 0x18da17bc30d05ed 0x1c4a36fc70f018e 0x190a373c63b018e) (w 0x28a438946fb818e 0x1c6c06286668e47 0x18ec09c85468e4f 0x13c15483d28e53))) (q (q (w 0x130445242a98666 0x6dc0da82808e57 0x185618886148ecb 0x10f618883170879) (w 0x1dce18685a70c29 0x17b23c5c43511d5 0xcc43ad45ed80e6 0x16c45e447938e66)) (q (w 0x1e8e13383450ace 0x1ede35c88ed0db9 0x1ee638980bf0d01 0x25d23e2c1b30589) (w 0xab436a47c788c2 0x171e33885c68dab 0x1c723e5c19f0535 0x177a3eac5050a12)))) (q (q (q (w 0x26e438745df8272 0x1c7405f868a8fdf 0x1fde46787ef12be 0x9923eec7dd0e39) (w 0x5042fa42658142 0x15ac4e847fb83b6 0x9c43fd826e9003 0x10763f2841c8ff7)) (q (w 0x352402c10710d9 0x9d413848078296 0x8c449c482f853a 0x1ddc07b86ee9063) (w 0x20e62ad89809067 0x1662428c1351671 0x2d1c09748598252 0x219e21a848a825f))) (q (q (w 0x5a434c46f12a9 0xb32436c04f031e 0x594212488381de 0x2ca212c4830902) (w 0x131c45248918086 0xe341c88586912b 0x227610482509137 0x63453e814507bd)) (q (w 0x1202450c1ab1576 0x16dc2f783d3060e 0x83444f4307866e 0x20405b80b1048e) (w 0x22de2378a16915f 0x2326477817311b9 0x186a366c6cd04ad 0x162230dc5010706))))) (q (q (q (q (w 0x1e1a46bc087010a 0xb9401748f78c36 0x314018866a805f 0x141405f82fc91fb) (w 0xe0c4ad878685fb 0x1c4a481c37b15de 0xf6438c490b92da 0x18d40d9871c921b)) (q (w 0x2a5c446800a922f 0x43420849378296 0x24e61a4882a8823 0x24ee3ea85431085) (w 0x205c10d807f06f1 0x6b4089407f8aaa 0x122c21a84df0d3e 0x254e264848f11de))) (q (q (w 0x6b400b8b9d0fc1 0x25d43c581950d3e 0x254c4d682d50f22 0x132427c87d50e2e) (w 0x1bd442184f5098e 0x9440d680308fc3 0x25d45ac81290d3e 0x13d4264871705aa)) (q (w 0x8ac119810092b3 0x154c11a822b8cae 0x6b438d80170062 0x1a7c17d877302b2) (w 0x298438c84350572 0x256424788ef0916 0x1c5438b84d10dba 0x141438f870d0d3a)))) (q (q (q (w 0x131c26484f90faa 0x8ce37a884309ea 0x102409c86950e31 0xb5c37a83df0e36) (w 0x1a7c0d6801705be 0x132427c87910f16 0x8cc4a982d512ea 0x1f5438b884309ea)) (q (w 0xf94110840e846b 0x1a7c0b3823510f6 0x25d416f8b590f16 0x254c16a82d70f22) (w 0x13243ea87170466 0x8ce27c884309ea 0x5c1748b9d0649 0x1a7c38d81ad0b4e))) (q (q (w 0x25d4387878b0fc2 0xb543c8854d0b2e 0x178c2f0832b135a 0x1f5438b823312a6) (w 0x131c26484f91552 0x1a7a119c84309ea 0x122c21a823588b6 0x1f5411984f50992)) (q (w 0x1e2c11a445b9086 0x1c5c119845b0f22 0x13d426484f90faa 0x8ac2ee42339086) (w 0xc438d86f50aa6 0x6b43b98271002e 0x1a7c17d815902ce 0x298438c84350572)))))) (q (q (q (q (q (w 0x256424788ef0916 0x132426382330dba 0x13d427c871f0966 0x1c5c42184d11552) (w 0x1414386869d0e2a 0xbc43ca422b8faa 0xeb41ac80fb069a 0x16c442e83ff1792)) (q (w 0x15942b385630b9e 0x1c7c0e6888f07b2 0x134438d83e302ee 0x9d4386869d1086) (w 0x19e405081ef0e32 0x1e8c2574233851a 0x113422883e5026a 0x1ecc38980a10466))) (q (q (w 0x222427286790762 0x82c102828d03fe 0x22dc20984350d3e 0x210c477848b14c2) (w 0x8ac13a87d50e2e 0x22243c884e48467 0xe6a11ac20b040a 0x131c01884e916b2)) (q (w 0x12344eb81b10252 0x1f5438b8843086a 0xd36542832685e3 0xf6424f86010b2a) (w 0x2f640e6886d0e36 0x26b438f86350e1e 0x210c25984c7097a 0x116e19587d50e2e)))) (q (q (q (w 0x139412887eb0061 0x84422d84f30f22 0x5a40708717046a 0x1c6414486f502de) (w 0x8ac42187d50fe6 0x1c7c13285b688b7 0x1c441c2883b079e 0x195c05d80a1150a)) (q (w 0x1e4438984e50496 0x9d438b84f30762 0x1c6414486f50656 0x19e442187d50fe6) (w 0x116c36e822b051e 0x17442cb834c8177 0x21b438d83d907fe 0x18d43878bd901de))) (q (q (w 0x137c4d6871f15e2 0x1b7405d84c7097a 0x123438c841308b6 0x5a40b782890fe6) (w 0x8ac11a832b0faa 0x1a7a05dc8430e2e 0x210c11a80bb05e2 0x227a05dc22b0e2e)) (q (w 0x1bd411986dd0112 0xa1410582051112 0x122c45b84350d3e 0x210c3ea822b0176) (w 0x29b424840bb8a12 0xf5c01c422b886a 0x221c40b844312da 0x2ada01cc5af0b5a))))) (q (q (q (q (w 0xe41d483450692 0x1c4c387838505da 0x195c27b83b10e22 0x210c126820503fa) (w 0x1f54230871b08aa 0xe65c585090176 0x1c7c389894d0e1d 0xf8c38882b913f2)) (q (w 0x24ec1bd84330e32 0x2e2c01c84e509c6 0x11b422a83f71086 0x2ec3ea84610e36) (w 0x102454040398a12 0x204c1bb41fd8576 0x103c0e182bb042e 0x27e41b083e3095e))) (q (q (w 0x232c36e88550572 0x89c09481230492 0x11b41fb8b1d097a 0xe434f843508c2) (w 0x1f5428480bb08de 0x1c3a119c3851086 0x118438d832b1546 0x16842ca80bb0faa)) (q (w 0x1424119871f1392 0x102c4864235870a 0x12442598121093a 0x167443782350456) (w 0x1a7c21a871b1392 0xe14421846f0072 0x2ec3ea846107be 0x1424119871f0692)))) (q (q (q (w 0x8d40fe870e846b 0x1184389823307be 0x11bc01c869f086a 0x1c4442187d50176) (w 0x26c43d741fd8a12 0x8cc0fe86568467 0x11bc23680390d3e 0x2ec1fb87d50a12)) (q (w 0xd241d740399086 0x7f610284f68177 0x139211ac4c909ca 0x1a9a132c4c9174e) (w 0xbe2178c0191386 0x1c59a430d861a 0x934499434d8016 0x286429a43cf849e))) (q (q (w 0x23c435c445b8eb2 0x14d600482f8893b 0x124a2a9c429125d 0x26cc1ef45638d82) (w 0x159621a883f1242 0xf4a242c48509d5 0x95c2bb87ff14e6 0x18dc36f81ad0d8e)) (q (w 0x11c43f989550656 0x1c3c5b7846f1192 0x13242b288950072 0x159e5ef8227114a) (w 0xd522cec46105a9 0xc2c3cf40c18182 0x2bac489430b889a 0x13e401883b10cb6))))))) (q (q (q (q (q (q (w 0x9945b788b7035a 0x24fa2d0c78b091e 0x2e442785af84ea 0x92c27d865b0cfa) (w 0x13842728433044e 0x1e2c1538b6f08de 0x1b1c06086368ba3 0x29022eecac108e2)) (q (w 0xc04080819b01e6 0x176c09c8add0892 0x18ac30640f38c3e 0x6b423884d50cfa) (w 0x127c0e480f30d8e 0x21742ee873b07b2 0x11dc3d686210ae2 0x24620e4c1590d42))) (q (q (w 0x127c2b181c309be 0x18dc42e81b5135a 0x1cec1ec80c10c42 0x11bc27c87370bba) (w 0x1be4144853f0d8e 0x12f41f2873f0392 0x1ce42e884b3098e 0x3063c582a716de)) (q (w 0x11bc43d87731495 0x11bc16a85a08393 0x1cdc3c582a716de 0x30411384e90866) (w 0xc0601c85670e1e 0x1b1c2e688830321 0xa2437c80f30c42 0x1cec1ec830102de)))) (q (q (q (w 0x10cc2ec82b90392 0x8f411c84e90a2a 0x11dc26880c1044e 0x1ce439b86a10e6a) (w 0xf9439f84c702b2 0xe438785d1097a 0x159c3c582a716de 0x173425a83fe8183)) (q (w 0x3ce39f83d90c42 0xc0624f885d0c41 0xa2429f89190386 0x72439d83d901e6) (w 0x13a420984330572 0x1cdc060865b0496 0x1e2c1538b6f0e72 0x1cfc1f284c70966))) (q (q (w 0x159c38785d1097a 0x89c47640c18072 0x73424f84b309ca 0x304370862110ba) (w 0x2e432d40f38072 0x13ac1138b93053a 0xa2c5b7867d086a 0x13dc4e182750512)) (q (w 0x1ccc1a487308173 0x1cfc01c84b3138a 0x20bc25d84f48893 0x162c3f7829d04ea) (w 0x13842728433044e 0x3cc37c84490172 0x187c2ed87370e7e 0xe438787ad0ae2))))) (q (q (q (q (w 0x213c14481e68173 0x12b44ad8b9300ee 0x20b425e86b30956 0xf6405c40778182) (w 0x11041f180770e7e 0x21fa03bc5670e72 0x1184226803d061a 0x2e603b873b10f6)) (q (w 0x26b40ca86df1099 0x2dbc21a88671542 0xc3427c827502d2 0xf405c84c9098e) (w 0x1c3c39b887b089a 0x1dc39d84610072 0x2d1c27d87ee807b 0x2e9c2198275053a))) (q (q (w 0x20fc25e8aa9044e 0xf41f289b3105a 0x15c403b873b08c2 0xe42b3870f0f5a) (w 0x1de0cf8950807b 0x2e649782d70811 0xde2060ca990e1d 0x28fc30f40f38b46)) (q (w 0x12ba224c3490883 0x1a9a0ffc20b03fe 0x63450a8405129e 0x19a105c14d1756) (w 0x2fc38844b5804a 0x13ae45a84fc8977 0x1ff45108283126d 0x19740188085010e)))) (q (q (q (w 0x1c4425d867f018a 0x294a25dc7470032 0xdec3da4563850e 0x52c3fe80790136) (w 0x63c5cd832b0246 0xa425d80670322 0xc45d080ab0072 0x10b4248407981c6)) (q (w 0x15ac042852c8acf 0x2ac03c85630062 0x14b61028b3280f3 0x158e22a82891551) (w 0x89c2b185190541 0x138427286a70826 0xf5228cc4bb1196 0x20fc115837b0656))) (q (q (w 0x12ec59884bd05e2 0x15ae018839a8ac7 0x10c4490840905b2 0x138444e84e88b43) (w 0x17763f9853e8ba3 0x13040738477155d 0xa1405589f507c2 0x16d458e45e18156)) (q (w 0x1d1c4d48431020e 0x16822f1c5e10156 0x1c422d0c92113f2 0x178c36486018832) (w 0x2aba2f1c4bb04ea 0xf842d0462b897a 0x38423b817b0c56 0x5c48d862a8b43)))))) (q (q (q (q (q (w 0x178c07084770b42 0x20b44d8889e8b43 0x1a5625e87470c57 0x1a5428c89b104a1) (w 0x12f457a8aa9062e 0x1b2401c8711033e 0x16842f187470156 0x178c2d087fb0bc2)) (q (w 0x35228cc0ab0e8e 0x6540a58abb0fbe 0x12ec5fd8511002e 0x15e414e882f04ea) (w 0x1d4427f84bb0a7a 0x2ac3718711103e 0x1aa421145198a32 0x15d4418885701de))) (q (q (w 0x207c20a882f0ae6 0x29943a880390e22 0x12ec0a6844f08aa 0x14643a480ab0dc6) (w 0x105419d89508847 0xe425d8751103e 0x18e42cc844f8e22 0x11dc0ca8ba10252)) (q (w 0x2c7c0c645998e92 0x20dc557826b150e 0x113a2d0c0e1097a 0x14ca227c7110352) (w 0x1e6414e84d704ea 0x105429e86210af2 0x1c442d08751103e 0x38421185990072)))) (q (q (q (w 0x14643a484770976 0x20c2211c0ab1306 0x18e42b98ba1175e 0x207c2278415105e) (w 0x1d2437184bb0ea2 0x1c4401c81410a32 0x2ac4c184230d4e 0x63c0b78aa68a67)) (q (w 0x108c35381410a66 0x299a211c0ab1306 0x5340b7826d159a 0x283a299c0ab07c6) (w 0x1a9a2ccc0ab029a 0x2c7422745338a66 0x18e42998a87025a 0x5343a485991742))) (q (q (w 0x2ac28c842307c6 0x108c1f1814d031e 0x2b8a211c5190156 0xc432e8711033e) (w 0xf4a227c6c90dc6 0x9d430042438486 0xcec1e945198976 0x166628386d88a67)) (q (w 0xdec2d0c33107a9 0x108c3a745e18976 0xe43d64423889e 0x17862f087308bc7) (w 0xbc43dd89b50e91 0x13e42f582890f12 0x120c22a81630f4e 0xe5416982cb11f6))))) (q (q (q (q (w 0xeec398833107aa 0x1d1405583b10772 0x8c425d87250d4a 0x16dc2f085ef0452) (w 0x8bc32e84230bc6 0xe440f87110dc6 0x58c562873082c7 0x19fc2f185b70976)) (q (w 0x1efc0b28bbc82c7 0x1e431c81a9053e 0x15c42f781630152 0x8b4114865d0bc6) (w 0x12ec3528745045e 0xe4055825b0dc6 0x70c13741638e22 0x9d43108555042a))) (q (q (w 0x58c25d8571053a 0x2ac37180390e22 0x1d0a0b1c0390f5a 0x59625d87310ba6) (w 0x1d3c3a483d906b1 0x1784353882d136a 0x19743058289050a 0x8c411482130f4e)) (q (w 0xa7c113881f045e 0x1d140558275053a 0x58c37184bb0d4a 0x21742db85710e22) (w 0x6421dcc0390c42 0xa4a1ddc95b1742 0xeec227429381ce 0xe42f0816301de)))) (q (q (q (w 0x262419b8b7c8777 0x9f406d85150b0a 0x69c0d1838b071e 0x207c288847b053a) (w 0x1c9435287450ea2 0x1c4401c86e30976 0x90e1218912866f 0x262419c839107a9)) (q (w 0x68c13e85150486 0x8bc571829d034e 0x1d1419b83bb0cba 0x1b8c25d87250d4a) (w 0x16dc2b887110072 0x1efc0f988ec8487 0x2b8c14e81a70346 0x19fc03c865d045e))) (q (q (w 0x12ec35287450486 0xe4055825b0dc6 0x14ca0d1c5710e22 0x18e40d4833b112e) (w 0x1c4401c84bb0346 0x1eb41dc85ef0b6e 0x1f3405541a38072 0x68c3a5816301de)) (q (w 0x12ec2884163889e 0xa1447484f48347 0x68e0d186e2834f 0x1c42121c14d10f5) (w 0x4744a541a38346 0x161408c87e6823b 0x16a4222832d0932 0x13dc27a83b108aa)))))))) (q (q (q (q (q (w 0x1ef426b838b0966 0x1d140f784f1023a 0x16dc1fd87250d4a 0x221c29e855b0c1e) (w 0xa740af827509fa 0x9f625d87ad0ae2 0x1a9a19bc1070321 0x4d40a0833704fa)) (q (w 0x1cc43d68571105e 0x1d2c3a786e30976 0x2ac0b1874d0486 0x1c4428081a3032a) (w 0x72a13ec4d1103e 0x9d409a844508aa 0x15c4443829d105e 0x1d241ec87ad09fa))) (q (q (w 0x654388881f04fa 0x12ec26885010346 0x90c3a5874f0e8e 0x68e05581630e9a) (w 0x115456789ab0919 0x72e09a8141088a 0x63a13ecb770cb9 0x13f444380ab0396)) (q (w 0x72e0b1874d0072 0x8bc236848704f9 0xa842648acf044e 0x15c40e581951756) (w 0x2ac3a483d90f5a 0x1d2c3a386e30976 0x58c3a687110072 0xb641b3839a8397)))) (q (q (q (w 0x132427188a5049a 0x177420482f10d4e 0x1d440e585e90852 0x2ac3a782430346) (w 0x1f020d1c1630e9a 0x72e268881f0f5a 0x1f62121c2130599 0x11840d3427d8b2e)) (q (w 0xf7c1f2820b029a 0x58c3a680ab0346 0x16f40df849e8347 0x15c42bb88610ffe) (w 0xe4388832b053e 0x2ecc13a87f5032a 0x2a2c3538271085a 0xf5c3a784bb034e))) (q (q (w 0xf7c23080ab07ca 0x1f1a0d3c1630e9a 0x6e616a89ad0372 0x122c0ca84130f39) (w 0x207c0dc81bf891e 0x12ec35384c90ea2 0x12cc38880390e8e 0x118427a84f906d6)) (q (w 0x15920dcc1630e9a 0x118427c8a750f22 0xf9421687f501c6 0x151c398420b87be) (w 0x6dc31c820b04ea 0x1c4401c87470976 0x1a9c14281b8859b 0xb345d941b98156))))) (q (q (w 0x1d340d186c90372 0x52409a83e502c6 0x69e1ef80ab034e 0x1212166c4a70ae5) (w 0xbc626384f70c06 0x1e433f8bc11311 0x207c57484f1053a 0x66c0cb82f10ea2)) (w 0x12ec39286a50e8a 0x1d343a389ad0d92 0x1e61bd83b102c6 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,810742502202146832),(9,3925385817382702776456505317245334546639101966),(11,1425454),(12,1523798),(16,128106460790951),(17,132506923532469),(19,576522881690370096),(23,977373488317800582),(24,1425561),(26,134156727894228),(27,100613904400431),(28,129),(30,136905372663886),(32,122407096840672632358789126),(34,1121529913448792245),(36,1589833896488009815),(49,576519582752784426),(54,64640729236572871077548868048787881999),(59,316946806048744554688024010784),(60,32156604425017931312490686662012720573888250519601),(63,127247965928063124495589426),(64,6936786505969582620812),(65,65289816507438526236926088),(78,10469744704),(79,132506923434160),(85,12483739734),(86,4722884455657577725994),(92,127558852821201),(93,12765664862997775466522),(96,136351656296505),(100,1035911484024758359),(105,91819019944070),(106,94018043199622),(107,842273747645841542),(108,8965959894120512241802),(109,14905419600110310195234),(110,95117554827398),(111,99515601338502),(118,194621209362531),(120,1026919682966642856),(121,235851083300934),(126,85771571306524),(127,10847144907794660253702),(128,33853944681719847509622818),(133,828762948495360138),(136,819750800968704134),(137,599232499111769452597506064552),(138,1035927981128999046),(140,122105197364106410166902818),(142,2271889873848535090615370587144226),(149,8412544060560386654376),(151,9187573048773214306472),(152,128103306305670),(155,1121529914052772009),(157,1049464069583937707),(158,1094503917570941109),(159,1504253408134668358),(163,1026923531659968651),(169,108203104088588605979025455),(170,1094500065857601704),(171,1053944578930204810),(174,576523978181902391),(176,97311141593120),(177,12214739030),(178,193521630494749),(187,133605830926517),(188,8707655931444491026493),(191,9187573047673971089560),(192,13208332681419566997542),(204,8892389113697733558444),(208,17678366104437747007989719086057356938170941851829477191065614),(209,133053122207830),(210,96718788228417418722279441),(211,133056142164054),(220,8670789465444726407254),(222,131953275027600),(223,4888645085047460803103957625274400),(226,129204697268392),(228,1085496717980836013),(229,6715191370110819172438),(233,14352080331592878678034),(236,102816485187731),(241,487304290122605574901487157182466651111458),(242,133603213525139),(243,837769598330101906),(244,1089971177462849682),(245,16175112368),(246,576510785451458589),(252,62476312249936261170533370821792563266),(254,134155184054453),(255,133604757184693),(261,8929309624545180090537),(270,13577380161131920351280),(277,1121530463808782505),(281,9187564041575570153625),(282,136903963377845),(285,1094506666551378101),(287,1121530460251816088),(289,59822521210098784730594229708680224808),(298,136351858475160),(299,96718788228417968880746513),(306,136905037119669),(318,2744448),(320,98967590600794),(329,1121528264315601077),(332,576522880616620064),(337,8929264565456276480169),(338,9003105606937009922230),(339,136903694672053),(340,38689020784402751794970641),(341,14794739153262386675778),(353,827042477460455760500823244872),(354,1085494517279621265),(355,1026919682631073959),(358,11843859104411574763576),(359,1099010266178748593),(362,1062974870412394684),(365,127008761258150),(368,6494010602255776055430),(371,131951059410991),(376,53174170748141542007672763853482500128),(377,454634856505781752285016908601761049657410),(379,15705284811),(382,279804675381591002585202180125),(384,576524531696156722),(386,1085489020795486384),(387,15200693639616548700192),(388,4722911480553876947000),(389,129758144512209),(390,14832722058),(391,129207784546474),(396,102265051127866),(398,1777863),(399,83570467676184),(411,127005405601961),(417,1040455771018895529),(422,1026919682832433320),(423,11843327642267988451354),(426,4722659247634904252433),(427,35738154827808),(428,112443752355270242096021554),(430,131951596798041),(434,73451135930705168943153297),(438,128653061865561),(458,2434136767347830231678982132613144),(462,16644776088),(463,819754099772031030),(466,102264782659642),(479,85772108242972),(484,83568924237911),(487,9187505471138766872729),(493,194620672491619),(494,194621209395299),(495,16242262243),(497,15705358563),(498,16242229475),(499,100949254004974105169363023),(500,12282052632),(503,9187564032779745624237),(515,103915124400186),(518,13758734493),(520,1040455772025577647),(524,508942496047685664),(525,2454431560583041301546289728946210),(526,8966171564951662051462),(527,13577312602188029632529),(528,11806425149669892284448),(530,4103511361042210280158765329497078970909524002),(531,13282196226605859799080),(541,1080992019110232232),(542,74962293182703810289180872),(543,9150666051479267508390),(544,576524531696025650),(547,9150670557827942449320),(548,4722888963654446407730),(556,1117025764669620397),(557,6369256018637028016050670523506715),(558,8966176081197418266670),(559,103916131229862),(565,1058458625931321514),(568,1121528812594897041),(570,1121515066954801321),(572,109411771653779054783848495),(573,38690090848689112069111840),(580,8597218681173656813736),(590,136351656902713),(602,936845489785151623),(604,1675403390463148084),(605,704545),(613,8486322025807343886470),(615,1117027414004367540),(618,132502963724445),(629,576520133112578090),(632,1585333594590093344),(637,1099008064873668765),(638,3473536),(645,14351864145614343323654),(646,1053944579265749130),(647,96718529974000387191210001),(648,544971292731113504),(649,12282323082),(650,15089887040847405711394),(651,34155991790799201449361446),(652,103911432831023),(653,1121530463137497257),(654,3547451),(655,1860111448459337810),(656,3350793),(657,1067478468093370536),(658,3186959),(660,3481873),(661,3514641),(662,136904768463029),(663,3350811),(664,38688983931451399874019357),(666,13691871379),(667,34760565381073157921366066),(668,14794739135668052885538),(669,14499591248083033849922),(670,3539072),(671,103366643802285),(672,3186983),(673,1121530463808970936),(674,75264487762133718606119112),(676,9150404801458388541468),(677,12618608837559453409359),(678,3547439),(679,136903694680245),(680,3383607),(681,1121528813870399688),(682,3449143),(683,2801731),(685,3547447),(686,8523422707025748263080),(687,136351924822074),(688,3416379),(689,7140024748076088025794654963236950),(690,1121528813870317737),(691,1085494517749383337),(692,1693419988129865753),(693,119311240331438),(694,3350845),(695,1035913683047768091),(700,3547457),(701,576527276448301081),(702,8670811988390934077609),(703,3187043),(704,14647165200672710262850),(705,3187015),(706,14942313105852063088706),(707,15052993570294320398402),(708,1089951383434608754),(709,125359158263965),(710,74962256293718160435437736),(711,136347495669789),(712,3383631),(713,4722848401019082522671),(714,3481935),(715,3514703),(716,508942495779250208),(717,8670987639222433071242),(718,8892389114798788903100),(719,38689869393186286190911520),(720,12987084350772140957728),(721,3514711),(722,188569935560742),(723,129206173704365),(724,70374918848544),(725,3416411),(727,851250702679736352),(728,3514715),(730,8412557572458780418214),(732,53199193202684586743701638),(735,111829881547431942942285874),(737,1053922586415644778),(739,10201727009),(740,102264782405665),(741,12322934006825852985414),(742,3449191),(743,3481959),(744,9187523502580377649304),(749,3416427),(751,264948790484262719457119920175),(753,413),(754,122407428963142850071593026),(758,12483764403),(760,129758144512075),(761,14764908605),(762,1026919683100868776),(763,1094503917570900114),(764,13872496536164938293303),(765,38689869388681037228539933),(766,136349642858551),(767,1089970077414260850),(770,132503433502889),(774,96718788228419618752167965),(776,1085468127255675049),(777,66495642990271412040040480),(778,132505983885488),(779,2629760),(780,8892389113697934983342),(781,66526628208720),(782,4464634540574997348384),(783,3408000),(784,3440768),(785,15435620416),(786,38689869442725882091987023),(787,901329760518984575619112189995),(789,75264635376618704995975352),(790,15235211402),(791,7545972555181855351556413193879634),(798,9664413777),(807,684627416971264024),(824,83572547919905),(825,792728652710289544),(840,188022327492633),(841,109412029908202684592807978),(843,10470162465),(845,837768498281513018),(847,98967590600768),(849,84122438549582),(851,98967590600790),(853,140212951860149181358312424294993061101578),(855,1630433372470599754),(858,111230030661435568656228406),(862,576496490189815840),(863,1121529912375042229),(866,8892393620597372199057),(870,316939249376860688774806634513),(871,38690090862202111517982752),(874,14832705692),(876,4722875425365424463904),(879,9664315425),(883,9664413729),(893,1053921484755968033),(913,10201284641),(915,128653061865505),(916,23928700337504125278973830929251164192),(917,9187573055923462799541),(945,1035926881885814886),(946,1085466478122246234),(953,1085496717645291693),(965,1121528812863414441),(966,1504264403250921542),(967,12323542065895017365574),(968,125359158403281),(969,16106864721),(971,75264229273503114548084790),(972,3449209),(973,3088705),(975,129758144512204),(976,1094503917638443206),(978,136905506963666),(979,123616834470152191827386402),(980,36574175471417936736157721),(981,3288653839),(982,3383424),(983,1121528812863299737),(984,576527280542253112),(985,1026942225639629000),(986,70374650413088),(987,9150404799263593201714),(988,10469720097),(989,4722884455657577693222),(990,576527279736946744),(991,247606446115881701997610811420),(993,74962256293719262832951494),(994,1085494517279613073),(996,9187573052623585460403),(997,96718788444595699669467183),(998,129205167055014),(999,11142297321521979711530),(1000,12617998379),(1001,1094478076094898346),(1003,131951865233501),(1004,3506304),(1005,74960116007457874774556704),(1006,1080949679992578107),(1007,133603280773267),(1009,124523824041323385426673696),(1010,1094477525801844870),(1012,109962371203209),(1013,132502896615594),(1014,132506923163821),(1015,10469621793),(1016,16375980203),(1017,1121528813870096557),(1018,132506923630800),(1019,1080949681066573912),(1020,136905506832562),(1021,8966144543904526360744),(1022,80273610948694),(1023,3514721),(1024,1094478076094832774),(1025,1445725855304777760),(1026,1121523314097250473),(1027,842269349062525062),(1028,27808651491857247890653210),(1029,109411734719758510718410799),(1030,1040432131049119914),(1031,3481903),(1032,176475374805042),(1034,1876188),(1035,3449175),(1036,3383639),(1037,4722830383871055749134),(1038,26599578134329822517215302),(1039,136351656362041),(1040,136351656386614),(1041,2892119),(1042,2810177),(1043,14315123807345938333762),(1044,1876156),(1045,576511335945879578),(1046,136905506881720),(1049,8855473083357954695207),(1050,2213875031463086571546),(1052,238056280358967),(1054,1121524407836917846),(1055,136905507012824),(1056,132504909906065),(1058,1044962120432017583),(1059,127005875364010),(1060,1035891143059628115),(1061,1089997560506671187),(1062,576496490458251296),(1063,134156593365165),(1064,13356212883732445225039),(1065,16711983288),(1066,132505715417264),(1067,3481969),(1068,9187573055373639557289),(1069,129206173802669),(1070,3449203),(1071,792727552393306248),(1073,16107307089),(1074,12550873269),(1076,1121528813869990061),(1077,133605428469948),(1079,3416435),(1080,9150639005139001606187),(1081,13023977812529401757728),(1082,1094503917570801798),(1083,1085497266260017296),(1084,83568857112640),(1085,132506923581610),(1086,132506990280809),(1088,14765433011),(1090,12617424989),(1091,3481963),(1092,15839494325),(1093,12685009069),(1094,11745444009),(1095,11585073225236054728730),(1096,990878239617589387),(1097,52178486817342868605389232924977979442),(1100,1085497268072218825),(1101,15052993573043099418649),(1103,1121530462466408600),(1104,8929264559408224190609),(1105,1080965627274182828),(1106,1121530463808970968),(1107,1085496717980688557),(1108,1121529913046376658),(1109,134704738697353),(1110,851282596235452572),(1111,75262569071027434590191756),(1112,70372502724646),(1113,129204361674891),(1115,132505111339181),(1116,133603213631658),(1117,1085497268138287153),(1118,15838453821),(1119,15839469781),(1120,1035875196986581031),(1121,1121528812326428817),(1122,14564253830),(1123,1585329197147226129),(1124,1121528813870252205),(1125,136905573990569),(1126,1094498968359362743),(1127,70374918914080),(1128,12322934004626561294410),(1129,576511335945879626),(1130,2028466290842674116885172300431366),(1131,133051175747698),(1132,136905507045596),(1133,100063276326966),(1134,1121528813870252208),(1135,391857152744497177),(1136,2028466291749516060052333485178886),(1137,132502963167313),(1138,7626978365443625745080110658355225),(1139,69823878608786598065922194),(1141,1121523865061089449),(1142,70372502724658),(1144,1116992773347090489),(1145,1121529912375025817),(1146,117570471157442691406618630),(1147,9150674994348098773072),(1148,79170877661263),(1149,1657386792527921231),(1150,1089966774986219553),(1151,1085494518957400233),(1152,96718234826095207838384153),(1153,1089970623277113431),(1154,576509136117243936),(1155,70374650470470),(1156,576517383058546767),(1157,1540294300385599552),(1159,95660598894617),(1160,576493191252230170),(1161,50583440990233),(1162,238047958810662),(1163,797233348828725264),(1166,16376365229),(1167,1121523865060974759),(1169,100617126535337),(1170,100617059377297),(1171,1121529913046130869),(1172,4722848418613416312911),(1173,1855553421395558480),(1174,1094503917638443208),(1175,127558852821192),(1176,1085496718115152076),(1177,1026919682631098536),(1178,1121529911972389045),(1179,1026923531458699403),(1180,4722884447410435317786),(1182,1089973926376104075),(1183,576496490458316832),(1184,16617195862012337906097615151594356742),(1185,1121523315305275561),(1186,9187564044323275612333),(1187,132506923581644),(1188,103673506144330821719752736),(1194,1121528814205984944),(1195,1062978719844114637),(1197,136903694655641),(1199,62128581705807),(1200,1540287703248683087),(1203,13208337187767973437478),(1204,1441187618913452057),(1206,1540294300586934359),(1207,1666456664482406450),(1208,4169450606598625550368),(1209,108202698242195238399959087),(1210,132506990485680),(1212,4243192539750364536882),(1213,4722884429816101527578),(1215,12618090917005437362255),(1217,133605830910133),(1218,129205234262155),(1219,12618036865563303231567),(1224,1094477526137757862),(1227,13282196222757367775281),(1231,75264524642109965081100456),(1232,134156593627341),(1234,136905572950073),(1235,8892357580804700209309),(1238,1085492868750647441),(1239,127558852821209),(1240,1121521666105114777),(1243,4722848418062922276878),(1245,136904768413877),(1247,129207381745837),(1248,134155184070837),(1249,136903963140277),(1250,576524531696156754),(1252,12618090910408166268998),(1253,102816619602077),(1255,129207381631133),(1258,136903963148469),(1260,133606502006965),(1261,576493741612023834),(1267,1085496718114914480),(1269,129205167079599),(1270,129205167079563),(1271,96718788228419618550841369),(1272,122105197422654854925770786),(1273,12550840490),(1275,72846451628431127596040337),(1276,133605831155925),(1277,129205234262191),(1278,1094503917571219669),(1279,8892380109250009637039),(1280,14564352146),(1281,113643749955257344492838937),(1282,1053944579131490442),(1283,134155184021661),(1284,132502896558225),(1285,1044962122311000233),(1286,1777875),(1288,16376103005),(1289,129207784259722),(1290,1040428282691272873),(1294,1020133624216305994072532320304),(1295,1117025214175502509),(1296,103366643802246),(1297,8966135548799832473746),(1298,96217066455174),(1299,8523413684433464967302),(1301,1085466478122246230),(1302,576496490458251281),(1303,765675163806523443),(1304,1040450824424702118),(1306,111829881506892948957519927),(1307,111829918476942290041921591),(1308,35738154827793),(1312,576487143736950822),(1313,11437499272096421175334),(1314,1117025764334076083),(1318,463043376614364317047404625934),(1319,12282052694),(1320,12215058571),(1323,101167352037514),(1324,1121528813870399654),(1326,1053905541636317274),(1327,13651113095330943262770),(1328,1121528814205796553),(1329,136905506963668),(1330,1121529913650462902),(1332,12322888959833724805134),(1336,8412526042313250930856),(1337,15839232093),(1338,1117025764334076084),(1339,132502896615590),(1341,12550815917),(1342,127008760971398),(1343,1094503917571063974),(1345,1094503917638443174),(1347,101716571013289),(1350,14832787602),(1352,1876124),(1353,129207784399021),(1354,129207784300717),(1355,12550791341),(1357,837755298839748666),(1360,132506923630768),(1361,12322906976431257542726),(1364,136905507045564),(1365,6494028618853308776584),(1366,2028466291749516073564784185065478),(1367,1099010266178748588),(1368,936845490858958993),(1369,1058470169796796554),(1370,15504023778),(1372,1058448729185837225),(1373,127005405601927),(1374,15906709713),(1375,11812593799),(1377,130303873360038),(1378,1585329197416046624),(1379,101716638163113),(1380,12416573609),(1383,136905036882101),(1386,35738154893344),(1387,134156593750204),(1388,12765628834750780792858),(1391,1094503917571219657),(1393,35737819283481),(1394,136349643120727),(1395,10201538649),(1396,16644243545),(1397,10201276494),(1398,1053925882802675799),(1399,1089954680358510679),(1401,129204428857483),(1402,136905506914492),(1403,15637799081),(1404,127555698098265),(1405,70730536080009972552138919),(1406,124526295972601400738316336),(1407,846738858258849840),(1408,7969822201690302128264),(1409,1103507266723184821),(1410,127005875372207),(1412,10268786742),(1413,14564303000),(1417,127008761241766),(1419,14027415690),(1421,1925349),(1422,136905507012792),(1423,9187573055373639614631),(1425,85766202204185),(1426,1040432130981437511),(1428,134156727894237),(1431,129204898619563),(1432,132505916629165),(1435,1116991675178483832),(1436,13355924648408021327914),(1437,8892389116999019921579),(1438,132506721845421),(1440,132505916514461),(1441,13651113095330339184727),(1443,124806650757288),(1444,8412557571359201657000),(1446,9150404794861318774800),(1447,6490985146439458115534816635379744),(1448,132502896590993),(1449,120957890175121),(1452,136903225057464),(1454,1040432681274720431),(1455,1040455771018829958),(1456,1396179110363332663),(1457,1121521114201645228),(1458,12550840498),(1460,810742502202212376),(1461,1053941280395296874),(1463,98967590600782),(1465,1121529913650503862),(1467,75264635327079107953885337),(1468,2434166482744992868098160277864488),(1469,9187582063123052830896),(1471,66526627758105),(1472,8928908745346887942176),(1476,96718788444595699669393440),(1478,16711983320),(1481,1121498023584800846),(1482,1099011913835569335),(1483,1067480117562171565),(1485,96768768680071),(1489,9150666051479267565734),(1490,282280555275775397087943393307),(1491,15839207605),(1492,13208337187768711438383),(1493,1085466478122491990),(1494,133605830836370),(1496,125357010673832),(1497,1085496718316142761),(1503,18777373889420711876228171802628988962),(1504,1012665177679282903948303024157),(1505,1121529913448669351),(1507,85767141941275),(1508,1558295504352665629),(1512,12987084338676909056032),(1513,1693423836756484184),(1514,9187523509178923942041),(1518,170435509936178),(1519,1121528813870317752),(1520,1360181098864492558),(1521,8966158054153451397289),(1523,1103507265045233832),(1527,120958427046041),(1528,792719855811911816),(1531,1121529913650028701),(1535,1026937276696207517),(1536,127008761127081),(1538,15503999142),(1541,1099011915513299115)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076050 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e428882f10ea1 0x1eb42db85710dc6 0x16a41d88747135a 0x58c3a687b506f6) (w 0x1c440d1832b0976 0x694571801280f3 0x161c3888521033a 0x1ed41ad82ff0596)) (q (w 0x13c19283270b52 0x16dc2cb80790c72 0x1eb43ec85710a4e 0x12ec39287450e62) (w 0xcac0d186c90dc6 0x52409681b88027 0x2ac43d809f0fea 0x68c0d381630e9a))) (q (q (w 0x121c5bb40798026 0x270c2648acf062e 0x1d2441e840a8373 0x13c0c3881b01de) (w 0x19740dc8a2b0c72 0x1af43a88227045e 0x1d1c25d81950a22 0x61e29e854d0e9a)) (q (w 0xbb449484970885 0x133427b87430762 0x1a9c15c81cb050a 0x20f42b3842b0ea2) (w 0x11b423781530e92 0x1244247841308aa 0x1d1c37180ab030e 0x69c3a781630e9a)))) (q (q (q (w 0x221c2e7874b0026 0x1b24398807909fa 0x4e01c87110346 0x13aa03cc0e30ff5) (w 0x2e6c3fe415385da 0x1a9c5d582710296 0x4c3a387df00f2 0x61e0b1874d0156)) (q (w 0x68e46587910455 0x68c11388730ac5 0x1d1c25d8435163a 0x4c3ed87110072) (w 0xe405581630e9a 0x69e38884bb04ea 0x207c24682cd0539 0x12cc25e84ef0ea2))) (q (q (w 0xa143538bab034e 0x12ec055818704ea 0xe400981630e9a 0x15a40d041878e22) (w 0x13c278819d07a6 0x14a43ff87310c72 0xcac4d685910f32 0x15c42b985750aee)) (q (w 0x13bc14e867f037e 0x1c943a282750516 0x68625987470976 0x26b431c88030a1d) (w 0x13e40df83b10656 0x12420d3c7470976 0xa8431c8195135a 0x10dc30b81b98a1e))))) (q (q (q (q (w 0x6840d3846d0572 0x12f42618751103e 0x1d1c37184bb0966 0x2ac00981630e9a) (w 0x61c36487110072 0x12ec0dc4117822e 0xae421b86170e8e 0x13d427b83170e8e)) (q (w 0x159c46041a18d92 0x156c1958195042a 0x70c29e85a90a22 0x12ec0d08363095e) (w 0x68636484f70762 0x68e3a381a30ea1 0x13dc0d182310341 0x1d3400980390b5e))) (q (q (w 0x1c4425d86e302c6 0x89c09b881e8343 0x1d3435381170342 0x45e0c3801302c6) (w 0x4c08b81db16c9 0x207c0d341178156 0x12cc26186c90ea2 0x11bc427853f1552)) (q (w 0x1d3437181170512 0xe4055801302c6 0x1ad436e40138e22 0xdf41c085868157) (w 0x4de13e83e6822f 0x58e2b8860f11c9 0x1261c2804907a9 0x61e0c9888d0229)))) (q (q (q (w 0x3e61ee80f90805 0x1bd20d0c3e11425 0x14f20d1c70b0462 0x125422c41a7922a) (w 0x38423784468373 0x72e0e68910837f 0x1c22165c19f0305 0xb3637e86550092)) (q (w 0xbc604f812d0fe9 0x1f3217fc19f0905 0xc5e0a6818f0242 0x1c7a1adc28b04e1) (w 0xa2c137438b818a 0xee619887a8871f 0x1e7a1ddc8190d21 0xf76230809f067a))) (q (q (w 0x17d2182c7910609 0x18440c683e7835a 0xf64180442383aa 0x1ce42df87308603) (w 0x10de399873f0e76 0x35a222c3850c51 0x242c38840d7811a 0x124a22cc71f089f)) (q (w 0x22ac016846d067a 0xb609982e50132 0x1a2204cc14b0845 0x14dc365442394be) (w 0x1b5c36486d30da2 0x19044848638890b 0x24244258374892f 0x12ec14f87108933)))))) (q (q (q (q (q (w 0x21742b884370932 0xe431087ad102e 0x103c1f2887b0933 0xdec1388275063a) (w 0x10dc0278496894f 0x14f442e854d030a 0x82c47f84850c42 0x129c09a826b02a2)) (q (w 0xdec0168195036e 0x10d43c5803909c6 0x70c4298099028e 0xc111821f03c2) (w 0xe43da402d81ae 0x54601c87d88133 0xf6442541858b46 0x9ae577849f0942))) (q (q (w 0x6540968af90931 0xda4172839a892f 0x4ce27484e30266 0x15ac44f82b30a89) (w 0x67c3eb44a189ba 0x121424c87f7006e 0x217413544998072 0xd7400b86210a32)) (q (w 0x1394259849906da 0x125c09984390942 0x4ce01c82750516 0x17c21b82e70439) (w 0x4c4096885d0bde 0x5c31087ad0826 0x87601c835d15f2 0x67c42e8aff086d)))) (q (q (q (w 0x1fdc01b86210fae 0xec040821d090a 0x29f401c813304e2 0x24dc0a383df0006) (w 0x77c0f081c30112 0xb4111821f03aa 0xe6c273408181ae 0xac41fc82b707ea)) (q (w 0x206044821f0102 0x67c01c84bb1099 0x756062831e8267 0x25b4241841315f1) (w 0x168c47e872303aa 0x10643d681510bde 0x9d400b819f0266 0x1162099c039130a))) (q (q (w 0x1c440a885a3070a 0x25b2099c1330cae 0x1d340a885a306ba 0x4cc3c181df8eb6) (w 0x87c0f080811166 0x35c044802d0446 0x20617a8450805b 0x1b3a01bc039006d)) (q (w 0xcc457540d78a02 0x2f8a10ec35d0267 0xcd4193421f8492 0x91c260854284d7) (w 0xda442a839a8563 0xdda173c54317be 0x248c53842f5870a 0x1c64180871e863f))))) (q (q (q (q (w 0xf42180c0390e36 0xb411243358706 0x116621a84908873 0x2e22242c3f70a45) (w 0x50c3f544978a0e 0x128628285a08933 0xc1a119c0e50465 0x7ac18243078a0a)) (q (w 0xb5641482d4860b 0x10f2178c2f113ed 0xfb408e443d855a 0xcde0d88336823b) (w 0x11ea105c3f30415 0x3842dc447b8a12 0x130e01c87b6894f 0x1fda03bc50700ed))) (q (q (w 0x140c30944cd8072 0xa7e01c829e89d7 0x10f2184c4ff0611 0x141414c443d856a) (w 0x129e0d584a68533 0xdd2277c43107c5 0xe0c06b44f19292 0xa241428b4681af)) (q (w 0xffa281c4f709ff 0x5b422343ed87da 0x111e077843887ff 0x2362283c2990d15) (w 0xa24089882d060a 0x1fcc0b780e101ce 0xc160b487eb02ea 0x1d6439987290e25)))) (q (q (q (w 0x17b4257450f8072 0x148644085f48a33 0x148e1f08a950389 0xc2c247813b0915) (w 0x4ee4a3830f08c6 0x2002185c2370f61 0x4b450a430f8516 0x5140c744639416)) (q (w 0x64a0e2c1c50a4f 0x4aa294ca050286 0x68c36d412b84b2 0x195c1dc871c8347) (w 0xee638787190e42 0x14ce3a082990f09 0x5d657a817511b1 0x2642221c2ed0885))) (q (q (w 0x40e081857d0252 0x14de247812d0915 0x281a2a3c2990eb5 0x106c08e4563898a) (w 0x7f610481fc8837 0xa821f3c1b107cd 0x161c06d87a7047a 0x114a06dc3950b0a)) (q (w 0x1ed21cac44d090a 0x4f45b944538186 0x1c74198870e827b 0x11a442d8aa88ad3) (w 0x16860c780308afb 0x299222cc1b108b1 0x19ca1cac395124e 0x16541944025804a))))))) (q (q (q (q (q (q (w 0xbb419245af89fa 0x8ec605826c864b 0x1142136c28503b6 0x12f4465430d861a) (w 0x19f413d870e8b73 0x223c2f98a368b7b 0x1c4a2dfc86f0ac2 0x4ba2e9c65f045e)) (q (w 0x107c32345dd8b72 0x1cfa2f0c71f0f06 0x112639887330892 0x1c4c3af8a030cbd) (w 0x19222f4c0390e86 0xedc31e45eb818e 0x17b646787b501fa 0x16e45c68205025d))) (q (q (w 0x21aa097caf5105a 0xa9427245f3877a 0x18064898b22854b 0x180e32580bf0cad) (w 0x180c30080c50139 0x1c141ec87028c03 0x18461c187b48c17 0x1a7a309c1390f9d)) (q (w 0x5d40974617848a 0x11844ab8946825f 0x18ae25e862a8c7b 0x1a564fe8adf0571) (w 0x20222cec59d0fe9 0xec430d46a585da 0x114e19984528d53 0x1d4c3b68b430e89)))) (q (q (q (w 0x2c21f5c3f107d6 0x168c1ba405d80ba 0xa740ca817887e3 0x231c38e41798542) (w 0x247414846b38c6a 0x1d45d646b589ee 0x114203ac1e1119a 0x43c5d1445188ca)) (q (w 0x1e0443886a488cb 0x2d1c52c46a58e16 0x164419146b9858e 0x146427345918b6e) (w 0x1046589841089cf 0xc76204831d0ba1 0x3340688b390d61 0xffe1ff818e8a33))) (q (q (w 0x21c409a8195031d 0x4340d386f28d63 0x3bc19881370ef6 0x1d040c9875f0032) (w 0x1e043248b510f0a 0x21c43858261026a 0x1ac451641a78072 0x97c01c8721034e)) (q (w 0xcb420d41a78e16 0x7ec0af835f05a2 0x1af43d887bd0f6a 0x1cb435b893f1702) (w 0x1c7c12080c50072 0x54a0fdc66b0726 0x7cc10a873f02fa 0x24fc0cb819b0f7e))))) (q (q (q (q (w 0x1dfc29e855b15c6 0xa2c27c845508c2 0xec43b686b704b6 0x1b643c183b70d1a) (w 0x1c7c06286d7045e 0x226c482425f8072 0x9dc4f885150b0a 0x2b8c49f81970336)) (q (w 0x1c2439f822f018a 0x1adc1d983b504be 0x1c7c36b876d0e5a 0x7cc10a425f8072) (w 0x161c3bc851501ee 0x6540cb819b11ba 0xe442aa832b065a 0x2b8c49f8787071a))) (q (q (w 0x7ec46786210b52 0x1e0c3b6872d0d6e 0x31436b822f0db2 0x85601c871f0cd6) (w 0x233c3c3837b0079 0x8bc36c87831702 0xe438f80c50dae 0x19ac3ae825f042a)) (q (w 0x1c2422382ca842b 0xc1c06d827902b6 0x89c11c880f0ae2 0x1b6420c84fd0f5a) (w 0x1db439686b7033e 0x1c7c06280390dae 0xe4c3c38391071a 0x11bc4a2849281b7)))) (q (q (q (w 0x16a42638a1084bf 0x9d412f832b135a 0xa844b485ff032a 0x1dbc11382470492) (w 0x1eb42b8871f018a 0xe445d2425f8072 0x24a456c838d15de 0x229c1d8877f07a2)) (q (w 0x11bc1f2811309f2 0x16c43b685ff10d2 0x11dc0fd878704be 0x3143ec87ff17a2) (w 0x1bc439f80390e3e 0x44e335875d042a 0x1d3c213817d12cd 0x14ec22a85d502a6))) (q (q (w 0xecc19787790926 0x233c3da88ff135a 0xdec1ef877f098e 0x10d43c58aa109c6) (w 0x17343b7876d0e5a 0x1f643ff8bd10c42 0x6543c384770072 0x5f638f86d70336)) (q (w 0x1dfc1db84790f7d 0x4041bd8ad7119e 0x44c0f782a70992 0x1db435b827502fa) (w 0x1e1c12f84fd110e 0x1ffc5e8847703f6 0x1cfc01c80c50fb2 0x19ac3ae82150de2)))))) (q (q (q (q (q (w 0x1b5c0cd8197032a 0xecc2f241018e3e 0x145444d88cf0f6a 0x40414e823913e2) (w 0x1cb435b81970336 0x2f443d685710eda 0x31436b87d90ffe 0x1cfc3ae871f0cd6)) (q (w 0x111c0c141018072 0x1b5c13c815b0e12 0xcbc2c341138e3e 0x226c46787b50766) (w 0x56e3ec87ff17a2 0x1b5c0cb81131099 0xe427e880f0e3e 0x8e408082a08227))) (q (q (w 0x1eb42b886b70a2a 0x44c396876d02b6 0x1e1c3ae803904be 0x1bc439f847703f6) (w 0x1c7c33580c5042a 0x66c11e86bc8203 0xa6457780da8227 0x1cfc08981010f06)) (q (w 0xe436b82150de2 0x36e38f866b018a 0x31412083930d99 0x24c29580588203) (w 0x31422983550fb2 0x1660278333033a 0x191c38f80390dae 0x24e33580db0e7e)))) (q (q (q (w 0x36e3c385f90de1 0x47c16984d316f1 0x24e01880928227 0xe42d487ad15f9) (w 0x2f5208fc1a90676 0xb54247417d849a 0x47c38f418392ea 0x65e01c8910823f)) (q (w 0x1c7a0f7c3a10645 0x7ee27482270d7a 0x24c0d581af0bfd 0x1a34147811e842b) (w 0xe43ae85a9076e 0x2e208fc73f0666 0x1de211cc8c90852 0xf7c3bf8239026e))) (q (q (w 0x1d7439f80930fda 0x1c7a11ec0390e9e 0x47e08f825f818e 0x1e0c11e86110f0d) (w 0xe43a7825f023e 0x17fa08fc73f0666 0xe0c3c387af1206 0x47c3a7837b15de)) (q (w 0x1cfc19980390f6a 0xdec0fd411f84be 0x1f8c20982990f0e 0x1c7c2f081a9018e) (w 0x1eb42f7833300ae 0xe439f811f0f06 0x1cfc1c5829880af 0x47e3a78aef0cd6))))) (q (q (q (q (w 0x27c22a81530efd 0x1cfc3da832b091e 0x1d3c57780390eba 0x24c5a881350366) (w 0x1c7c06280570c8e 0x27e335811f0f06 0x47e04f8af311ad 0x1de4086895501b5)) (q (w 0x12341958413026e 0x188422a8799091e 0x1d7439f877f02a6 0x28240d980390e9e) (w 0x191c0498b51026a 0xf7206dc71f00ae 0x2bcc2c4810f07ca 0x6cc504808501b6))) (q (q (w 0x15c323809f0126 0x47e08f809281b7 0x1de41f285f111a1 0x115427e85950e9e) (w 0xcc408f81950902 0x1e0c01c87ad0bde 0x23da0fdc73f01b6 0x224404083b102fa)) (q (w 0x1dbc042807d0b12 0x191c10a809f0e9e 0x1154241841300ae 0x17bc19881950902) (w 0x36c3c180390f5a 0x43c08f818b0e7e 0x7b202bc1fb0126 0x22cc46b4081817e)))) (q (q (q (w 0x1c7c040868d00ae 0xcc404f80930eba 0xe439f80db0f06 0xdf41d9895e80af) (w 0x2ce407685c50b0a 0x115c0ca818f026a 0x102420988fb0906 0x2a8c3bc82bb057a)) (q (w 0x15c1ef877f026e 0x13f42f78595110e 0x36c3c183310f5a 0x1cfc3ae874f0072) (w 0x15e049876d0e5a 0x2372049c28313f5 0xe24275409f8656 0x2cbc42340db8482))) (q (q (w 0x5f613e826a823f 0x104208fc11f0d85 0x1b0c086811f07be 0x7ee592837683db) (w 0x2d7458281d707cd 0xaec01c817c842b 0x70409688450e1e 0x211c0b386350e3a)) (q (w 0x5f6361810d0322 0xccc06186110e21 0x1c8431a870f0072 0x85412286570562) (w 0x5f40d8869f0e2e 0x4340c8884702ce 0x185a061c6c303da 0xc841bb417d8252)))))))) (q (q (q (q (q (q (q (w 0x1f641eb85a300c6 0x195c1c4870f14fa 0x4d438d80390112 0x211c08685130006) (w 0x1c4408f86c30186 0x1a7c15881c08187 0x12a446284e6823f 0x4a44028b5d094a)) (q (w 0x1c8408f8343025a 0x144c001814b0186 0x644423816703da 0x7ea061c6c3021a) (w 0xe243ec87bd0b46 0x91c32b87210e22 0x75c5ae822702fa 0xe40d581af0d3e))) (q (q (w 0x2c1406181ed0d86 0x28433c40c38d86 0x52e1c284a0823f 0x59e1b58363095d) (w 0x10e20bec27d1545 0x8c5b441ed821a 0x26b40da81b7077a 0x7ee33187f51542)) (q (w 0x85655e89ff0f3d 0x85610a8b3b125d 0x288211ec7e900ce 0x2da410a81570506) (w 0x19cc19e8abb020e 0x282419f87e910be 0x199a10acb510366 0x104c0fd425f826e)))) (q (q (q (w 0x97c27e85cf0802 0xcac10a8665057e 0x197439186030a12 0x19c450480ef0cb6) (w 0x19c00d813083f7 0x6cc50481fb0922 0x17f445841fb8ce2 0x4c404586530ba2)) (q (w 0x6c021864f005e 0x19c03280ef024a 0x19c430185090322 0x97e14680b0842b) (w 0x105428b407b80f6 0x88427486650cda 0xfc1748a51108e 0xbc098807b0c9e))) (q (q (w 0x196c32e805b0036 0x3bc0d581af16d2 0x11402b401b8316 0x734113849d0826) (w 0x17bc10d82190906 0x194c29e87ad0ab6 0x193c4f9808b0b92 0x7ec33481d50a12)) (q (w 0x6ac0d78b69032a 0xbe0c580ef0ce2 0x4dc33387ad1439 0xbe4017810f0cca) (w 0x6c030804b0086 0x1c8c30185090316 0x754338865b0cba 0x8540ca81fb0cd2))))) (q (q (q (q (w 0x105c55683788037 0x103c33282bf11a2 0x165c2d184830826 0x19343d687d90bde) (w 0x4400f80458cc2 0x196c32e87230a12 0x6540fd866903aa 0x2b9203dc01b042a)) (q (w 0x15a098c37b0ba2 0x25b433282bb14fe 0x104c098890906ee 0x1f642f785a30906) (w 0x23c0ec850d0f5a 0x1c8c301850914a2 0x19740ca81d50cb6 0x2dc354866c84d7))) (q (q (w 0x22c22f803b115e 0x64c03d826b07d2 0x6ac0d78b690036 0x19c432e8603042a) (w 0x6e0fd866903aa 0x117c02e820d155d 0x2be4484405d9166 0x884244807b8cca)) (q (w 0x2da402e818b021a 0x23c021892505c2 0x197430185090c9e 0x129c00d81fb0cb6) (w 0x25b402b405d8ce2 0xb7c2d187a10262 0x55c1a087d905ae 0x45417081d90096)))) (q (q (q (w 0x1c8c301850916d2 0x22c253801b03f6 0x24017818f0cba 0x1ea00dc67100ba) (w 0x6c57b81070246 0x6e32d865d0a12 0x6440d7826b16d1 0x174045801b0326)) (q (w 0x19c425381fb0cd2 0x7c0ca80448037 0x6c0088abf003a 0x14240fd866903aa) (w 0x6e32d865d0e46 0xe041e58aad0645 0x165c15f890906f2 0xbfa017c7d90b46))) (q (q (w 0x19b4214866903aa 0x199420784130bf2 0x1eb401785ef0c1e 0x23400e801f0ca6) (w 0x1c8c28486610c9a 0x6c328865b0cba 0x202c33340118022 0x2ec2fb8056803b)) (q (w 0x4e401f866705d2 0xb840ca8a41026a 0x10c04781090446 0x1f642d8865d0c9e) (w 0x684333401f81de 0x2902022c1350272 0x25b202ec9db052e 0x11402b8939078a)))))) (q (q (q (q (q (w 0x1c8c00f800900ba 0x14243ec85a30cba 0x2f841ad401f81de 0x24e41e289c90642) (w 0x29443f240458176 0x107202ec2731172 0xb141b287e910be 0xb2c5208669032a)) (q (w 0x11402b805d026a 0x1c8c077801f0b92 0x1534328865b0cba 0x1f642d885a30a7a) (w 0x2144333401f8a12 0x11632d887500ba 0xd2425181c3071d 0x221c32e804500ae))) (q (q (w 0x1ee310885d09fa 0xecc0e889411391 0x2ec49c84a3078a 0x1f642d885a30692) (w 0x7205dc62110ba 0x172405d805710ea 0x7c53e83d700f6 0x197439186610c9a)) (q (w 0x221c00886510cb6 0x19c4301801b09fa 0xf2c1bb401d8a12 0x7402982c1064e) (w 0x14243ec85970b46 0x6c328865b0cba 0x87c53d8154803b 0x11200fc9cb03c2)))) (q (q (q (w 0x2f0a022ca7d07ae 0x221c0228111024e 0x7e331801f09fa 0x144000834b06e9) (w 0x114077818900a6 0x13f42a685a3110e 0x7c572853d0fb2 0x1964326805d026a)) (q (w 0x194432d865d0a12 0x1ac251400184b6 0x14bc2bf80a707b6 0xbac1778117104e) (w 0xdf41e289290752 0xd2405f85090702 0x16c442e896d003f 0x15c3ec86210b46))) (q (q (w 0x198432c825b0002 0x1c8c30180bf0a12 0x4400d865b0cba 0xc9a000c665003a) (w 0xea446a80530582 0xe041e5837d078a 0x168c2d8896d008b 0x15c1a487d90b2e)) (q (w 0x197428486610c9a 0x209a028c0a30cb6 0x19b202ec3b3076a 0xba418d83950c36) (w 0xf845138b5f11a6 0x196c32e85df0cce 0x24aa03dc2bb0ca2 0x1ec47087ad065a))))) (q (q (q (q (w 0x142c2e280ed00ba 0x193415e82c10082 0x196c32e86610cb2 0x125405280a30cca) (w 0x1ee2c883cc8083 0xcb447080530b5d 0xe9c1d1807b065e 0x1c8c28486610c9a)) (q (w 0xdca03dc65b0cba 0x29e1d485ad102e 0x245d6822314a1 0x199c43a83e10b36) (w 0x2ee32d82e905da 0x1ec05383c71039 0x196c32e85090082 0x194402880bb014a))) (q (q (w 0x234a020c7230cca 0xf1413e832306e2 0x14405d80410796 0x199400e80010b92) (w 0x196c32e87230a12 0x6008801b0ca2 0xf2c5348053005d 0xf32008c7d90b2e)) (q (w 0x3e4556401d83de 0x15fc036832905da 0xcbc19683c7104e 0xd1c0088041803a) (w 0x16c42e789610692 0x13f42db85970b46 0x415f87ad0fb2 0x197432d801b0ca2)))) (q (q (q (w 0x198432c864d0e46 0x173c02040018a12 0x54427e85b10ffe 0x6e15f83470692) (w 0x1061da832d0799 0x168c2d8804506e9 0x11628487d90b2e 0x142402280a31055)) (q (w 0x1465328056808b 0x9a029c0010cad 0x14041ea40278a0a 0x1ee1fc8be680db) (w 0x15a051c4b100ad 0x125453a40a7898a 0x3e61a283f08177 0x14f2084c7f900ad))) (q (q (w 0x86c2ad81398072 0x1e044db875e8313 0x79402b41a18072 0x232439586b883a3) (w 0xacc243879e83ab 0x2a0c3e4835308ca 0x2aec0878bad1446 0x63a002c3e1000a)) (q (w 0x53c3e1879f090e 0xd406f82af0566 0x2c6c291820303ba 0x21d4010810707c2) (w 0x18ac01882508043 0x140c27a84730a7e 0x7761f98b4709fe 0x7960d781ab0699))))))) (q (q (q (q (q (q (w 0x2d1a0f7c0390f95 0xe40ae41fb8506 0x85601c88ec82bb 0x15a0ebc1d700ad) (w 0x130402b41db83b6 0x8862568056843f 0x15a111c4ab00ad 0xf8402b426b895e)) (q (w 0xa0e24a84ce84fb 0x15a14bc49507bd 0xe415042b1894a 0xa6e01c829a8543) (w 0xf520f4c49503d1 0xe41e842b38072 0xb4e25e80568597 0x136a16bc03909b1))) (q (q (w 0xe426b42df8072 0xbbe1a8805685d7 0x11f217fc0390901 0xe423f43078072) (w 0xc8601c83d28637 0x15a193c0390799 0x12fc02b41e183c2 0xa7601c829c8677)) (q (w 0x233a19ec49507c9 0xe42bd43438072 0xd4649a8056868f 0x18821b2c0390f61) (w 0xe430f43738072 0xde601c84fc86ef 0x15a1c4c0391251 0xd402b438b88ba)))) (q (q (q (w 0xe4e35f8056806b 0x15a1cac0390c49 0xe44f743a393f2 0xef624a893c874f) (w 0x1eea0fcc03903f1 0xe44e243cb8072 0xf464968056879b 0x15a1e9c0390b51)) (q (w 0x2aa402b43d58fa6 0xf765ca805687b7 0x15a1efcb1d00ad 0xe42c943e19306) (w 0xfa657a805687cb 0x15a1f8c82d00ad 0x2dcc02b4401975a 0x2b601c80ac8823))) (q (q (w 0x2f4a06cc0d900ad 0xe412b44158072 0x105e01c881a84af 0x167a0d2c0390349) (w 0x5dc02b441b8072 0x107624a8a4482ef 0x15a213c03912f5 0x8ec02b415582aa)) (q (w 0x111e01c85308477 0x15a0bfc17f00ad 0xe43de4457963e 0xa8e24a82a288bb) (w 0x29321aac03906a9 0xe42fd44618072 0xaa601c82a888cb 0x15a239c7fb00ad))))) (q (q (q (q (w 0x216402b447997ee 0x11fe01c8bd088fb 0x1092240c0391271 0xe435e44258072) (w 0x122653180568907 0x15a251c7a500ad 0x125445044a5907e 0x72e01c81ca8953)) (q (w 0xb3601c84950599 0x2d3a255c0390c19 0xe402444ad8072 0x12be01c89088093) (w 0x15a031c03900c5 0xe40a9407980f2 0x7fe0ff805682a7 0x4da105c4950415))) (q (q (w 0xe419a41378072 0x12c601c8906866b 0x10da25ecb2900ad 0x12541804437892a) (w 0x110601c84408603 0x15a25fc8a900ad 0x9b402b417582ea 0x130601c85ec84db)) (q (w 0x15a187c30f00ad 0x177402b44c58afa 0x134e2b18056899f 0xc2a26bc52300ad) (w 0x1254224430b8072 0x16e402b44498072 0x40e081805689b3 0x15a26dc5f300ad)))) (q (q (q (w 0x1a5402b44e78c56 0x40601c810089fb 0xfaa02cc03900b1 0xe40ad43eb892a) (w 0x4be097805682b7 0x15a0bcc03902f1 0xe422942a5854a 0x1d603a805688a7)) (q (w 0x1842040c0390101 0x21d402b44958072 0x59e0b380568a03 0xba0bec03902f9) (w 0xe4008402f8072 0x7601c801c8023 0x10200dc0390035 0x276402b40398072))) (q (q (w 0x7560ea80568083 0x15a281c8f300ad 0x8402b4005800a 0x7760ee80568043) (w 0x18d202bc13d00ad 0x1ec112413d969a 0x1ee07380e30412 0x17d45a383f50815)) (q (w 0x14263ee87068a0b 0x1a3a285c1a90905 0x16ac1bb450d8b1e 0x145e1178ad48a27) (w 0x61a291c33307a5 0x1c3a295c003029e 0x239c0c7452f8a46 0x14ee14b8a7c8a63)))))) (q (q (q (q (q (w 0x211c086853d829e 0x2bec20045638006 0x5a41cf440183ce 0xec419b84f91112) (w 0x54c1c486eb08aa 0x236c37082ed015a 0x2c0a056c6ed026a 0x3ac27c84f708da)) (q (w 0x1bb40a986e088db 0xecc19c8bbe8af7 0x244c5718099074e 0xce609c8579018a) (w 0x22bec3b10685 0xc022c3c69f018a 0xd0a180c6dd039a 0x19ec19c45898632))) (q (q (w 0x192c33786750d06 0x1be219cc3b70fae 0x1b822c8c7070532 0x164e37686ef0b96) (w 0x1b722cdc0a10901 0xedc1a1459f817e 0x16b61bd83428b53 0x16be37082990ddd)) (q (w 0x6422dcc18512d9 0x1b722e5c107035e 0x1b722eac653018a 0x10c58445dd818e) (w 0x256c379406180c2 0x10c02f81e50c36 0xcac3c886e91612 0xec4009803100c2)))) (q (q (q (w 0x18c4374858b0056 0x17542cf86750bba 0x2d4c5f7839e80c3 0x2fc4584439f8052) (w 0xe7c0188bef03ca 0x19d2030c6e900c2 0x1862ea80610b3e 0x18603085dd0c61)) (q (w 0x9aa1cfc8e70995 0x9f425e459f8386 0x104c21480aa8bab 0xa7c0d28bc08157) (w 0x1a3c3908649022e 0xe0c39787710d76 0x1a5c2f183430ae2 0x304199813c853f))) (q (q (w 0x104c1c180d70c3a 0xcac1e9413d8916 0x177e1c183428bbb 0x25cc2e7c5cf06f1) (w 0x18d411381788bc3 0x6d4078817109d2 0xf4c19583330926 0x10cc07480e101ce)) (q (w 0x105a0b8c1390af2 0x6540d68017009e 0xcfe19f86c482f3 0x2ea20bc28f0371) (w 0x1802249c0e70512 0x1a5c5a8803115d2 0x60a2f2c28f02d2 0x1c822f6c46f036a))))) (q (q (q (q (w 0x14c57486710616 0x103443b81ad0062 0x13d425985ed0d2e 0x1c82185c46f0bca) (w 0x2fc33b45e58bd6 0x4400d45eb8dea 0x19ec34380450023 0x6e05f866f0d06)) (q (w 0x19e438c80111791 0x6c38a870d0d3a 0x5d41d880130f72 0x16ac1bc85950422) (w 0x116a008c7ef06ee 0x734213861907ca 0x14742f58011067a 0x1a5c5a880170272))) (q (q (w 0x5a414787f304ea 0x2d62008c30b0512 0x6b4530803104a2 0x39c20684d50572) (w 0x13d426380e901c2 0x6d4420401b88de 0x131c00d86970782 0x11bc10884f909ea)) (q (w 0x267a008c0110616 0x6e0708955035a 0x162c01e846f02e1 0x2d041d8801101d2) (w 0x5c61d883d2808b 0x2d041d885ad0089 0xc2e20b80458022 0x178c2db83350025)))) (q (q (q (w 0xa3c23784f90762 0x4a19ac2110022 0xcfc3a0841312e6 0x184c3df433f8422) (w 0x95c0ce81a50452 0x173419f84ad0c92 0x4e41b985790a9a 0x1c843c0877b134e)) (q (w 0x5c19a87710d76 0x5640748211143e 0x136c02280a90022 0x2a6147846f0616) (w 0x3a44d385dd1131 0x11bc27c83b109b6 0xc2c00880a9051e 0x144429786348153))) (q (q (w 0x192415487408617 0x6b417480170616 0x279c2d38195036a 0x11400880e90152) (w 0x11bc14784f90762 0xf4c24a850c808b 0x12ac13d834e8153 0x1a2438d87050142)) (q (w 0x90c1ac42a98eb2 0x14e428a86070bb2 0x60a121c229045a 0x90c0b08ad504ea) (w 0x56423b86ff0d32 0x21742e6801108de 0x66c0f1430b86e6 0x5040c7419b81ee))))))))) (q (q (q (q (q (q (q (q (w 0x3dc1f6819a83c7 0x120c0b081e3002e 0xdcc2e6815908ee 0x90c10983ec81ef) (w 0x127c06781c701ee 0xc2c14484f50966 0x44237815908ee 0x3de1b9885d0b9a)) (q (w 0x190a0cdc1c9128d 0x11bc0c1847102f2 0xa2427a84c70e76 0x11bc07b83d90c16) (w 0x3de19e819b09a2 0x1c3c38d87d11671 0x1bd438d828907b2 0xcf40cd80f70e26))) (q (q (w 0x1bd207bc379110e 0x124c0d1827515aa 0x4a0bcc46f0372 0x1ce43ab83891092) (w 0x1dd414484f90762 0x5e40cd80f70e06 0xcf4008846f0422 0x1c6413d842681ef)) (q (w 0x90a0bcc56f0d0e 0x4d43a9887b14ba 0x98c11880a1019a 0x11dc13d84ab111e) (w 0x73419e801102b2 0x173409c851d0af2 0x3dc0bc837310ba 0x12cc18040cd808a)))) (q (q (q (w 0x4d413a887b09ea 0x1c4c05081cb084e 0xcf42378211019a 0xf6434440cd81ee) (w 0x12cc0cd84228393 0x90a0cdc46f09ea 0x2b5443d82310392 0x1a0c0cd827502d2)) (q (w 0x5e4066866f0cf2 0x7341b985cd10ba 0x56423b833d01ee 0x2552066c0450022) (w 0x2b541ab8549032a 0x12cc4b7801a81ef 0x5e623784f50372 0x127c259817109e5))) (q (q (w 0xcac1b9885d07ae 0x47e08f87128337 0x247425982eb0462 0x66c43d81a702e2) (w 0x98c246832b0826 0x5bc0b488b7111e 0x7340bc82750fe6 0x44237821104b6)) (q (w 0x4e428e80cd008a 0x5e61b9885d0f32 0xa5c2ce86d509f1 0x3a400d84290fe6) (w 0xec4190401b88de 0x1ffc17584b309e6 0xa742b985770f32 0x104c38581a30dea))))) (q (q (q (q (w 0x2843af419b891a 0xbac3cd829c834f 0x3043a0870f0393 0xcac0bc819a8183) (w 0x124c13a816f116e 0x844066801b0372 0x6e022801108de 0x1a3a066c2310391)) (q (w 0x123a0bcc0cd034e 0x5d40cdc3b10bba 0x163c07b41a788de 0x8441e9809d019a) (w 0x123420980450022 0x11bc0df848f0656 0x11bc45b83da81ef 0x131429a81e6837f))) (q (q (w 0xa941e083e302ce 0xb4c0df87910622 0x84407b895502ea 0x11423780e901ce) (w 0x1a9207bc25b0036 0x96c060850f027a 0x442458413002e 0x1dcc1d881ad036a)) (q (w 0x6c1ed83110026 0x13e427a836b0782 0x11423780f702de 0x5e408f40c18422) (w 0x4424584130182 0xf04188801b07b6 0x13e402284f506d6 0x30623780f702de)))) (q (q (q (w 0x33207bc19506ad 0x13e4385816f10fa 0x4f6008846f1662 0x68c066816110f9) (w 0x1852066c2110e16 0x13d41b583c101ee 0x4423780cd0512 0x336060813d008a)) (q (w 0xbec07bc29f0025 0xdac0ca81b50782 0xa2427c84f50306 0x84406686f5013a) (w 0x304022846f02b2 0xf6c0b781a68183 0x6c008846f0182 0x13cc0b7819a8183))) (q (q (w 0x304259884f08de 0x56407b40118022 0x8440ca82fb0762 0xf04188848f036a) (w 0x11427c84f506d6 0x11bc008827507b6 0xa344ea40118036 0x30621784a4808b)) (q (w 0x28c2066c3830611 0x73437e40f785b2 0xe1409ec2150b72 0x586062844e82b3) (w 0x59e25d838500a5 0x5e60b3818502c1 0x314591418380a6 0x2bcc088418580a6)))))) (q (q (q (q (q (w 0x1a1a06fc0df01c6 0x14a088c719017e 0x16541bc419b8062 0x15d442b831a8347) (w 0x167a0d3c497033e 0x4fc17941bf8966 0x72615783d0827f 0x4a0e5c32b0131)) (q (w 0x78e372837b0b72 0x12d4032804301a5 0x1be20f3c1b31412 0x8460e181cd071e) (w 0x2d4100807103d1 0x15841bb407184de 0x7340c9813504c6 0xd2400f83aa8403))) (q (q (w 0x1bdc37e86f5078a 0x644012839e803f 0x153c1a681e5031e 0xc42748af7010a) (w 0x25410680828427 0xb54032408386de 0x222c0c7816b090a 0x2bdc429834d03ca)) (q (w 0x20c04d802b09d2 0xae2a784e50062 0xd0a041c331004d 0x148a04ac3d3043a) (w 0x1ccc340863b017a 0x2f603085ae8137 0x197c32a83b70b35 0x4f405e416b8c96)))) (q (q (q (w 0xec40c18342827b 0x2bfa121cae9041b 0x1bd437f8483003e 0xddc2d5837310ba) (w 0x2141cf818e803f 0x6a43198abb0952 0x19dc203801f032a 0x6c38383310102)) (q (w 0x1c0400c83fb0d36 0xc437c86f50dfa 0x2b5c383401f8db6 0xec41c4895f0e0a) (w 0x8140fe82090abe 0x22400f429f849a 0x1be41138ac9053e 0xc400c86fd0692))) (q (q (w 0x6ac298401f8caa 0xa7e01880850952 0x279c46e82970171 0x1e9c08b40b98852) (w 0x11fc05c86690532 0x16dc13a8277032a 0x19842f18ad50906 0x198c32f86590c9a)) (q (w 0x6411380530cae 0x28dc12e857a822f 0x12cc22a84690882 0x217413a84f709f2) (w 0x18212ec34906e6 0xec419883d302ba 0x2d84372427784ba 0x9de1b9855504ee))))) (q (q (q (q (w 0x162c07783d705b5 0x142412e8a43146a 0x217413b875b0dde 0x20a400c83730aaa) (w 0x31c322425d84ea 0x9de38e8483053e 0x20a4018825d14e1 0x184562425d84ea)) (q (w 0x9dc2aa85b71486 0x9d441483730bc6 0x9dc077819284ef 0xc40b984f90762) (w 0x92c12e80f1032a 0x20a4127824d044e 0x9d4414834d04ea 0x976127824d0062))) (q (q (w 0x15c414d815d0db9 0x224a13bc1950bc6 0x18456a429b839a 0x15542b0829b0dba) (w 0x97413b837306ee 0x9761258031044e 0x7ac05c87f30d71 0x1ae45a38ab48173)) (q (w 0x93c12e80b9035a 0x7c08b8031049a 0x3c0638482822f 0x290c410400f8d3e) (w 0xaec1b984b10aaa 0xa5c205840901de 0x8245d38ad7090e 0x6cc0078245040a)))) (q (q (q (w 0x6540188227035a 0x208405e400f8252 0x976113824502ba 0x97413bc08904a5) (w 0x94a007c129001e 0x94e0448031158e 0x9760c6844b1745 0x974087808501bd)) (q (w 0x37e0738031155e 0xd241c482a90159 0xec058809b0d2e 0x25c0c7815710be) (w 0x81c1d880df13ce 0x8140fe8209174e 0x94c07380eb048a 0x641138031001e))) (q (q (w 0x25e2be84ea801f 0x14c32b8ae90cda 0x7c1138117001e 0x2c402186a2801f) (w 0x7e1028207010a 0x172c00f829f0699 0xec42ef86df0fde 0x9da00fc0310e6e)) (q (w 0x7c0fe82530252 0x18da00fc0190e82 0x1cdc14f86df0a16 0x1b8400d873d0e1e) (w 0x7c5c9824b049a 0x3e113800f0cb6 0x300450a814d052d 0x2a5c5b7401f8252))))))) (q (q (q (q (q (q (w 0x196c018801f10ca 0x2a445d8409b801e 0x2b6018801f04e2 0xa1c5a38ab50019) (w 0xc400f81e9015a 0x36138827310ca 0x434406816f0a09 0x7c1398271001a)) (q (w 0x24ca006c8650062 0x340a08b47156a 0x36018801f10ca 0x19442cc8bb30cd1) (w 0x4a4600801f052e 0x114200fc657044e 0xa5c4c28149162e 0x2b646482390fe6))) (q (q (w 0x2b541e98b971179 0x19a41988599002e 0x9445b48259015a 0x14c32b8865003e) (w 0x89c007809b001a 0x26fc2068544801b 0x2be41d8864b085e 0xa641e9808115d2)) (q (w 0x3e33483310cc6 0x3c05682890371 0x196c32b8053001a 0x10c45b4400f8cbe) (w 0xdec57c801f8a9e 0x7e00f84e88137 0x26bc10582990cd1 0x8fc26484dd16d2)))) (q (q (q (w 0x196c029809b003e 0xa5c2258270815b 0x2ec14182af125e 0x25c433440bb8406) (w 0x148405d8413085a 0x115420d83b109ee 0x2b4574826f083a 0x3c32e865f0cc6)) (q (w 0x2b600680530cb6 0x19740298ae908c9 0x16dc259851e8177 0x10c416584e3135e) (w 0xedc05d809b003e 0xa2c142864b16d2 0x19741a4800f015a 0x3e00680530cbe))) (q (q (w 0x7e42982130055 0x1d6c31d81a9004d 0xe3c04e40278e26 0x43c53b402b8386) (w 0x5043f54007800e 0x2ee5d88270815b 0xc41de808501a5 0xa5c6028031021e)) (q (w 0xc43e680df8112 0x45c08380ba822f 0xc406f8b1b029a 0x104c01340bb801e) (w 0x1d7c1bd84e917be 0xccc37384950132 0x2f7450440278c76 0x37e1b98555039a))))) (q (q (q (q (w 0x12541bd801f0ebd 0x80208bc7330532 0x86c5b080ef052a 0x37c3ad8793022e) (w 0x1c4c00c83730aaa 0x1b9405d86fd039a 0x24400680310112 0x640068733004e)) (q (w 0x1b72013c0910176 0x9a413381cd04f6 0x2845e485b30a3a 0x10945ef87d681bf) (w 0xdec1c08229045a 0xd5c1e980a90bde 0x178c26085110906 0x12cc220411787f6))) (q (q (w 0x64c077818883d3 0x806199809883fb 0x7f601881cd03f9 0x20844b6882300d9) (w 0x2aa036c0610de6 0x1b427485e30bde 0x78c01380bb0032 0x22431886e10666)) (q (w 0x2ae0fe8091001a 0x1b6c34c8195022d 0x18cc06386f90666 0x148c37c41178dea) (w 0x7f637a8633018e 0x2fbc27c8173058d 0x22340fe83b1080e 0x2ac38081170326)))) (q (q (q (w 0x3401880890032 0x2892055c0910176 0x21404381178a7a 0x2ae01880ab0316) (w 0x50c005807d04bd 0x21c04280d30076 0xc40558191020e 0x25b40e685a48017)) (q (w 0x2ad20fec37b03c6 0x7340c4420787e6 0xd2406f86750313 0xcac0f340df826a) (w 0x624410806d017a 0x7f406f800b003e 0x2ec0138019040e 0x3bc048800d0112))) (q (q (w 0xc40428087022e 0xdec4ad855e8017 0x45c00588e70b72 0xc41038085010e) (w 0x24405d8019004e 0x1b608781928017 0x2a6c1db85bf0ce9 0x37e1bb84810762)) (q (w 0x28bc5e385bd1069 0x5720c4c6f90dc2 0x28408f86750a92 0xf4a050c1fd003e) (w 0x1c1c2f583190662 0x62400c80df0142 0x37e1bd85b88143 0xba41d885130751)))))) (q (q (q (q (q (w 0x16c512803f0166 0x641a480df1602 0x28403e8031031e 0x2ac0f281b3010a) (w 0x81c0c9818f01de 0x2ec013800d0112 0xc4005806d0122 0x111c283867c8017)) (q (w 0xefc1db8094804f 0x9e0098349004e 0x56202dc3a50b21 0x9c372865f0ba6) (w 0x25a2013c01300b6 0x1a040e6827b1022 0x1b94389865f0ba6 0x192c07e80488123))) (q (q (w 0x171c0488349088e 0x159409840918026 0x2560098ae90852 0x1be431983330599) (w 0x171c01380950122 0x171c26040918026 0x24400783850143 0x2e2048c00b0026)) (q (w 0x2ae4a18bdf048e 0x120c209822715f1 0x178c2f781a9083e 0x2e601b80c28167) (w 0xd7457580b30889 0x2e42e38ae90156 0x24400580a10187 0x2c1421086c88143)))) (q (q (q (w 0x107c20984e9044e 0x1cc431c80ab0e9a 0x1d4408086c881bf 0x15e442b80df160a) (w 0xccc19085c10b76 0x197431c8731076e 0x2e4050867f0e86 0x24600585c70122)) (q (w 0x404230802d0ea1 0x2c14364804f033a 0x6431c87310666 0x2e400585c70cba) (w 0x159c5a0812a805b 0xd0c19588630762 0x262027c5c70132 0x10ac23640a190c6))) (q (q (w 0xcac1d88491051a 0x2ac02780990686 0x30c2e382070142 0xb6048800b005a) (w 0x41c2e884290141 0xb400585c70322 0xd740598656809f 0x2545758445070a)) (q (w 0x18a2048c0130b8e 0xec427840958402 0x18d4050c3490836 0x254229863b0c92) (w 0x1d0204ac49d0026 0x254399870f0142 0x171c048804f093a 0x13e01680130016))))) (q (q (q (q (w 0x18a432480db0c69 0x218c19983b111ba 0x171c04c83430656 0x25b44128256812b) (w 0x196c3708637045e 0x24404a87330e1e 0xb4009804f002e 0x218a016c00b0b8e)) (q (w 0x262027c32b11ba 0xe74027837b0b8e 0x18ea016c00b005a 0x16e4399865f00b2) (w 0x2b8c32f404f8172 0x16e4048c6e50e26 0x164398404f809e 0x4c01b865d0c72))) (q (q (w 0xdc2e840598016 0x10a4113812906aa 0xdec574844517be 0x5ec0de8059009e) (w 0xb40ca800b0b8e 0x229410486b8809f 0x1660d881ad17be 0x171c22280b310f1)) (q (w 0x7040b7853e812b 0x25400980191286 0x2ba4575805906ba 0xb4005820706f6) (w 0x1d3202cc04f002e 0x2c2e387310532 0x171c14c409580b2 0x1d6c02486688143)))) (q (q (q (w 0x1ccc024865a8157 0x218c04a80ab0142 0x16602c800b0b8e 0x1ec56b808d0a75) (w 0xa8203dc10d08be 0x1b841178691104a 0x196c5b7834900f6 0x2c2e387330e1e)) (q (w 0x1640d681b1032a 0x1ee016804f002e 0x12742a184c90d71 0x122046c483044e) (w 0x1c4c32b86350666 0x1262e38207011a 0x236086856314ad 0x2e404682270905))) (q (q (w 0x2c2e3807b0092 0x1640d681b1032a 0x126016804f002e 0x4345a4845f04dd) (w 0x12400980191756 0x5c02c81b1035a 0xb60168207009e 0x1260098ae90279)) (q (w 0x16a013c185004d 0xab43f4404f8b92 0x129c1708aab009a 0x3012026cabb0322) (w 0x62c0a68059852e 0x7940d9802713e6 0xb42e58207009a 0x162013c00b14a2)))))))) (q (q (q (q (q (q (w 0x1c8c2a3404d8126 0x78c0e689790e66 0xaca02cc01306f6 0x25e43ff87230f26) (w 0x2f45b081cd0ab2 0x13c0098ae9093a 0x194c1c280bc80b7 0x164132805a80f7)) (q (w 0x16e02783d70896 0xa34046c58b13a9 0x55c02d8ba305b6 0x2c5288193009a) (w 0x6cc10381e5004e 0x1742026c02d0356 0x284c21783d700b2 0x132427b82930b16))) (q (q (w 0x7945288207051a 0x1660c581b3040e 0x13c02c849d0091 0x6cc026818b13e6) (w 0xb42e5820703ca 0x83a024c0270016 0x113414680b509da 0xbe4039806f00b6)) (q (w 0x7640ab82e10096 0x9c10385cb1266 0x63c55d84a7011e 0x954528802d0092) (w 0x1f1411e404d8016 0x23202cc191031e 0x13418e828d085e 0x7640ab805900b6)))) (q (q (q (w 0x129c17089330096 0x12455d818f011e 0x81c2e58a51004e 0x1fa013c02d0016) (w 0x174c1a48a3507ae 0x217402781cd042a 0x2c009807b06e6 0x12e1a486908093)) (q (w 0x12c389404d8ba6 0x9d41d880708097 0x24040f783a9030a 0xe1c1bf835d11aa) (w 0x16c41a485b915d6 0x33c09c857902a2 0x86407a8215039e 0x4c03d83730aaa))) (q (q (w 0x1c8c0a5875a809f 0x134025804f0e66 0xfac03d8049001e 0xdcc2d187ff10ba) (w 0x5c009800b02a2 0x27c04c400f804e 0x1c8c0488385032a 0xe142dc40278026)) (q (w 0x9e01380130093 0x150c1a481cd03d1 0x3405d865f0caa 0x3c009800b004e) (w 0x78c2b285d0804f 0x2c0078429004e 0x9e2be80da801f 0x12e36e80610de6))))) (q (q (q (q (w 0x1e642f4849b0d21 0xdcc2dc82150b46 0x12e0258ae902a2 0x2ec329815d0ca9) (w 0x12c005800f093a 0x4c0078ae9093a 0x314013400f8016 0x23fc59b40278e82)) (q (w 0xb144f3846d052e 0x36c13a81950372 0x8340628ad50906 0x31406d85328097) (w 0x1d7a025c04b041a 0x81c02582410b72 0xcac0b1404b95d2 0xa643a685e30132))) (q (q (w 0x12c25d87310ea2 0x28ac248404b95d2 0x1d3441e832b1386 0xd0c14c80990762) (w 0x1ae2026c0190976 0x8744648bdf048e 0x18ba027c37b0656 0xf4c16183a105da)) (q (w 0x181c2bf8583009e 0xe344a182ab104e 0x11fc026837b0722 0xdcc2cb87ff10ba) (w 0x134410383fb02a2 0x1cc425d87450e4a 0x11a418689be809b 0xa9c0a386a70292)))) (q (q (q (w 0x1343a140598032 0xb400780b90096 0x23243c9404d8016 0xe1406280990656) (w 0x2c016804b0092 0x126026800f0172 0x228c09084390545 0x26ec35c405b8376)) (q (w 0x81c02d8429036e 0x3c05c804b02f6 0x16e024800b005a 0xb9c1628b630aa5) (w 0x91c5b1855c80df 0x1e4a038c2070492 0xe140b080990b72 0x16c03781510b46))) (q (q (w 0x2e40258049009a 0x126007800b005a 0x1c40858003022d 0x4340c984a90116) (w 0xa5a001c02d001e 0x64c001858d165e 0xb408685cb1412 0x2ffc04d4003801e)) (q (w 0x2be4272842f098e 0x5ac2dc837b15d2 0x3405d865f0cba 0x2c10380170092) (w 0xd2422040038006 0x1e7c09b87668017 0xfdc15a83f30e6e 0x224331400d8eaa)))))) (q (q (q (q (q (w 0xd5c0e680c50dd2 0x3ac072869f07ca 0x7ac0ca801701d2 0x3a41f981990ece) (w 0x28e431f400f84b6 0x3c0f581950366 0x3a407580e50d3e 0x3c13a8828801f)) (q (w 0xadc1fc83f3006a 0xd5c45d83d2801f 0xec413a83f707ea 0xa2c34280bf102a) (w 0x1a7c00787011052 0x3e07480eb01ca 0xadc1fc83f30069 0x8c41c1847a805b))) (q (q (w 0x1cdc198800c8093 0x39407580030ec6 0x1d1c007876b01d2 0x3cc0a8400d805a) (w 0x7c413081d2801f 0x86410d806b00ba 0x16c42ad83af0752 0xb60a8813900c6)) (q (w 0xae2025c3b1025d 0x34473404d801a 0x1ae006854480b7 0x26c2037c00d1261) (w 0x342c54071801a 0x1ee00687b280e7 0xbc203fc00d14e1 0x34499408d801a)))) (q (q (q (w 0x2460068154811f 0x11ca049c00d0b69 0x341e74095801a 0x27e00689ac8137) (w 0x3c2050c00d126d 0x3403c40ab801a 0x2ce006831e80f3 0x133a05ac00d058d)) (q (w 0x341f340bb801a 0x33e006813a8187 0x13f206fc00d09cd 0x340f240e5801a) (w 0x3ae00681d481d3 0x13a003c00d000d 0x3402c404f801a 0xdd41a28108801b))) (q (q (w 0x54410a85a30386 0x3c61d884d280b3 0x2a4c23180b5087d 0x9f40a6841107c2) (w 0x5442d1855681e7 0x3f61f184a281eb 0xf8c080c3a30069 0x42e25282d300de)) (q (w 0x8542dc84b31349 0x7ec04a41178882 0xb5c25b811c823f 0xbbc026411d85be) (w 0x7fc27284331402 0x13610f82050a5a 0x13641bd82990e65 0x4a6169822a8243))))) (q (q (w 0xcac01883c90131 0x4843ad87430252 0xaec402810a8253 0xc4c119865f11be) (w 0x6c422c848d0656 0x1d6c21a87130252 0x27a085c7430242 0x1c8c37387af072e)) (w 0x17c18a8340813f 0x2d6437381af0052 0x14c09f049e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,83567246057496),(1,1892467),(2,71032915135891115821031538),(3,8892371074009718390919),(5,522480784801194034),(6,9187537013379326869590),(7,5839142982),(8,16174653495),(9,1491030),(11,1425454),(12,1523798),(13,132502761922615),(14,871610736320549318882520326214),(15,9187451427394153554065),(16,5030619483952530601935874364063858),(17,132506923532469),(18,6494033123003228889223),(19,9149981425161137037337),(20,75263343798256330508812321),(21,102810578845747),(22,155186539768875186708053881903784275664934),(23,255045874595977980374298140678),(24,1425561),(26,134155586928754),(27,12281446447),(28,1585317102519705677),(30,136905372663886),(32,129754990026866),(34,136903963091101),(36,4464621020428722692128),(37,136903694106717),(38,9187564028380424085618),(39,75264155491023820925116497),(40,1121525514999611506),(41,10200817688),(43,1121525515335147634),(44,9186992007449227493431),(45,8523206506205483950226),(46,14315123812294747291714),(48,12214255649),(49,58830449360938),(53,9187559541275551695048),(54,127005338452103),(55,132506923507916),(56,136903761952921),(57,14832697501),(58,124257364795506),(59,34155991687204313848209440),(60,846779546430988402),(61,121510599155912),(63,810744701695393960),(64,50033148305437),(65,62129386938416),(70,1085496716772671633),(71,98967590625448),(72,98967590600818),(73,842274847224881318),(74,846779546028277874),(75,544983937785987104),(76,5906235424),(77,1121498023584948377),(78,10469744704),(80,102816418226315),(81,124258908258418),(83,16443154546),(84,1116978475333976096),(85,98967926169768),(86,132503701938349),(89,824257699667894444),(90,98967590600871),(92,15503646784),(93,1121515066552057970),(94,131953609867318),(96,1121523315305422962),(97,1085466478256726191),(100,1035911484024758359),(102,544997684231725112),(103,132506923581620),(105,91819019944070),(106,94018043199622),(107,4464634533977860276256),(108,6899911046513921441906),(109,8117112375820232687641),(110,95117554827398),(111,1121517816941838450),(114,1058472920589369458),(116,98967926202513),(117,75264524642104469267742834),(118,194621209362531),(120,99516339339357),(121,72544220187026724446658674),(122,67),(123,127008157278374),(124,235859404849239),(126,1121524965512462450),(127,10847144907794660253702),(128,134155586969714),(129,8670811988390866919538),(132,136903291977842),(133,1121489223598948384),(136,126454307012641),(137,277330306792439746886575341625),(138,1035927981128999046),(139,75259875432023019672231986),(140,122105197364106410166902818),(142,511804786755282129721090455014657052999714),(143,68613440133638277102280818),(151,136903963377778),(153,83570467741777),(155,3948067152569081397327),(156,432),(159,454634856505789181738788928763192777687106),(168,428),(169,486447589735653418),(171,1053944578930204810),(173,123314123359377918959812633),(178,193521630494749),(179,10201276449),(184,14831714336),(186,136903963025522),(187,124257498996850),(188,83570601500697),(190,481935193277063238),(191,9187496463389554835570),(192,13208332681419566997542),(193,10201489441),(194,10470228001),(195,1035927981598785670),(203,32438948806682),(205,11677212696),(208,9150638968848809320462),(209,335),(210,11806208971389213605905),(211,34156139369243294849949728),(223,115456573587507),(226,1058444880291160232),(228,1058473471284781170),(229,14026473504),(232,102815746908274),(235,100617462112370),(237,102816485367922),(238,616567892414779951941514756210),(239,131951596822640),(240,102816619585650),(246,9187518983037966016687),(252,7626485626920758319577906935300162),(255,115461405974642),(264,707128368650706995),(266,3758546994),(271,136905640812658),(272,134155586650226),(273,134155586912370),(277,1121530463808782505),(282,136903963377845),(285,1080992566047318130),(287,1121530460251816088),(289,136354274148467),(309,134154512908402),(310,1099010263024574578),(318,129208120270962),(320,98967590600794),(329,1121528264315601077),(332,62128313196576),(334,1441187618913452064),(336,1441187618644951072),(344,134705409581170),(345,193519952724000),(357,193520221224992),(359,1099010266178748593),(361,16712114290),(363,1693419988130136120),(378,188022327394329),(379,15705284811),(382,279804675381591002585202180125),(383,1657386792527724592),(386,9187564020133751349421),(387,1657386792527921232),(391,842269348122902642),(395,129205167055017),(402,12322906976431257542670),(403,193520221225040),(411,132506654728361),(412,4868228962204415974221148137726011),(413,136905641074802),(414,15436898419),(417,6174736416),(419,66524144877593),(424,1121511768218574962),(429,12550750365),(430,131951596798041),(434,66528238829624),(438,128653061865561),(441,420),(443,416),(444,424),(452,481935743771099215),(453,8670915580528077717550),(455,12550815901),(457,1121515066753458290),(458,4243215057748501389391),(465,124259378307186),(467,11806208973589042167833),(476,74962256289173870890909728),(477,227054990278681),(478,842273197621600371),(479,85772108242972),(485,517972787932479526),(486,63779392733266),(489,6174670880),(490,846779546565165170),(493,136905036890226),(494,1098993770350174322),(495,136904768422002),(496,124257364779122),(497,15705358563),(500,136903963148402),(503,9187564032779745624237),(504,136903694680178),(511,74962293182675219899588776),(512,38883691855559650948938427527842644082),(518,13758734493),(520,1121525515335155826),(522,206716307021912),(524,508942496047685664),(539,13651644583309428244530),(540,1121499123901980838),(541,1080992019110232232),(542,1117025214175879373),(545,13355929156955920883791),(546,684626314170916880),(548,63779392569394),(553,48383813427217),(555,9187559539074112217202),(558,66527433523256),(565,1058458625931321514),(566,1085488469898657973),(568,1121528812594897041),(570,1121515066954801321),(572,1121525511442636914),(573,4464621020978478514208),(574,9187559539073642471538),(575,1585317101915709472),(577,35737886392352),(578,130304208887976),(580,136904365998194),(588,132502896615563),(590,136351656902713),(592,1585329197147611168),(594,136904768684146),(599,56630755123279),(602,936845489785151623),(604,1675403390463148084),(605,704545),(606,134155587002482),(607,1121520566325100658),(608,85771571363872),(609,1116992773347082290),(613,8486322025807343886470),(614,131951865069656),(617,120958427046002),(619,8671010145125203771506),(620,136903694557298),(629,8117112376369988698144),(631,1121524965713928361),(637,1099008064873668765),(639,124807254859944),(640,1058472917166243954),(641,1121515066619011186),(651,292766964819165209),(652,1630431714076123171),(653,1121530463137497257),(658,3186959),(659,129204428857517),(660,1053944579131547814),(661,1058472368484507787),(665,1117024657037000736),(667,132506990543017),(672,3186983),(673,1121530463808970936),(676,9150404801458388541468),(677,12618608837559453409359),(680,3383607),(682,3449143),(685,3547447),(687,136351924822074),(688,3416379),(691,1085494517749383337),(692,16106790976),(693,119311240331438),(694,3350845),(700,3547457),(702,14831779872),(703,3187043),(704,14647165200672710262850),(706,14942313105852063088706),(707,810742502202212385),(708,837755298503933984),(711,136347495669789),(712,1080966171056357408),(713,100954161428919291143045174),(714,3481935),(715,3514703),(716,508942495779250208),(720,11812552857),(721,3514711),(724,50033684906013),(725,3416411),(732,63228026224727),(737,1053922586415644778),(739,10201727009),(741,127005338443921),(742,3449191),(743,359),(744,9187523502580377649304),(746,1099007517198622834),(749,3416427),(752,3837386685927263756335),(753,413),(754,136349106503713),(770,132503433502889),(785,15435620416),(787,901329760518984575619112189995),(790,15235211402),(798,132506923581661),(841,109412029908202684592807978),(843,10470162465),(851,98967590600790),(853,140212951860149181358312424294993061101578),(855,1630433372470599754),(857,12987588770972836560928),(858,1098999267841179804),(874,14832705692),(879,9664315425),(883,9664413729),(893,1053921484755968033),(913,10201284641),(915,128653061865505),(946,1085466478122246234),(966,1504264403250921542),(967,12323542065895017365574),(969,16106864721),(971,75264229273503114548084790),(981,3288653839),(988,10469720097),(994,1085494517279613073),(1003,131951865233501),(1013,132502896615594),(1015,10469621793),(1016,16375980203),(1023,3514721),(1027,842269349062525062),(1030,1040432131049119914),(1035,3449175),(1036,3383639),(1049,8855473083357954695207),(1052,238056280358967),(1064,13356212883732445225039),(1073,16107307089),(1074,12550873269),(1079,3416435),(1080,9150639005139001606187),(1090,12617424989),(1092,15839494325),(1093,12685009069),(1094,11745444009),(1096,990878239617589387),(1103,1121530462466408600),(1106,1121530463808970968),(1110,851282596235452572),(1119,15839469781),(1121,1121528812326428817),(1125,136905573990569),(1130,2028466290842674116885172300431366),(1136,2028466291749516060052333485178886),(1137,132502963167313),(1141,1121523865061089449),(1144,1116992773347090489),(1146,117570471157442691406618630),(1148,79170877661263),(1159,95660598894617),(1163,797233348828725264),(1166,16376365229),(1167,1121523865060974759),(1169,100617126535337),(1197,136903694655641),(1206,1540294300586934359),(1215,12618090917005437362255),(1219,12618036865563303231567),(1227,13282196222757367775281),(1232,134156593627341),(1248,134155184070837),(1252,12618090910408166268998),(1253,102816619602077),(1255,129207381631133),(1258,136903963148469),(1269,129205167079599),(1270,129205167079563),(1272,122105197422654854925770786),(1282,1053944579131490442),(1284,132502896558225),(1286,1777875),(1289,129207784259722),(1295,1117025214175502509),(1298,96217066455174),(1319,12282052694),(1337,15839232093),(1339,132502896615590),(1342,127008760971398),(1347,101716571013289),(1350,14832787602),(1353,129207784399021),(1354,129207784300717),(1355,12550791341),(1367,1099010266178748588),(1368,936845490858958993),(1369,1058470169796796554),(1372,1058448729185837225),(1373,127005405601927),(1377,130303873360038),(1386,35738154893344),(1387,134156593750204),(1393,35737819283481),(1395,10201538649),(1396,16644243545),(1397,10201276494),(1398,1053925882802675799),(1403,15637799081),(1413,14564303000),(1432,132505916629165),(1435,1116991675178483832),(1436,13355924648408021327914),(1438,132506721845421),(1440,132505916514461),(1448,132502896590993),(1452,136903225057464),(1457,1121521114201645228),(1460,810742502202212376),(1461,1053941280395296874),(1463,98967590600782),(1469,9187582063123052830896),(1471,66526627758105),(1481,1121498023584800846),(1489,9150666051479267565734),(1492,13208337187768711438383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076050 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xa437381af1561 0x1c8a014c10b0e46 0xa608580290062 0x18202fc12d07bd) (w 0xf7c113824900b2 0x15ac171837b0976 0x1c64113851a813f 0x1c3c03084af042a)) (q (w 0x9ac0e180c5006e 0xdec04f836106d2 0x2ec029890f0976 0xe6a04fc0e101c6) (w 0x19c2718b590676 0x2bdc0c881250246 0x19e04f85c7035e 0x6bc57b891f0321))) (q (q (w 0x19e04f80670b8e 0x201c512814f0801 0x6444468085020a 0x248c04fc0e101c6) (w 0x93c02f80670062 0x2bdc1ef405f80ce 0xf7a033c24f0062 0x8aa05dc17f09de)) (q (w 0xe6c1b3806b0396 0x2c2c1bd805f01ee 0x2ec09182d309b2 0xe8c244406b80ce) (w 0x2ec03583e28177 0x85436e406b89b2 0x89c12480f795aa 0xd9c1f4827500be)))) (q (q (q (w 0x13641b081090386 0x1c645d486dc820b 0x19a411787968217 0xdcc2e6810b0832) (w 0x104c07080e301ee 0x1ddc257873c81ef 0xf7401b8019034e 0x104c0c6838b01ee)) (q (w 0x70c08283df08ae 0x42422a844b04ea 0xd9c1b088bf07d2 0xf5c1bd805f055e) (w 0x1bc072847d0176 0xb4c0338b0b00d6 0x86437740f789b2 0xdcc2cc85551066))) (q (q (w 0xd140e18108820b 0x20642a88375042e 0x16dc2b482b28213 0x4c08286dd0212) (w 0x16dc14e86b2820b 0x2bc03485e30ae2 0x13d427982750522 0x5c5438ab90896)) (q (w 0xf7c1138249020a 0xe6c16e82e305ca 0x1bc072847d01ee 0xdec58580bb00d6) (w 0x38407184d905a6 0xf8a02fc06700be 0x1d40f080d913da 0xc5c04840678116))))) (q (q (q (q (w 0x1e4a034c3e11526 0x1ae1a18099076e 0x1d6c00183950eed 0x1ec235406f8e7a) (w 0x1fc406f83e305c6 0x5d425e83df07e2 0x18f4011407b85a6 0x45c47a805c8117)) (q (w 0x1ab43bd83af064a 0x165416086eb0ec2 0xde40be81370b56 0xe2417683c306ee) (w 0x3d41a483810706 0x1394259800a815f 0x514381809b039a 0x1dec2958a131566))) (q (q (w 0xc19e86650eea 0xf0c191409b8026 0xafc00740d98752 0xe0c1bd809b001f) (w 0xc0578349070a 0x3c375409b8026 0x4c1a480030136 0x3e00780128137)) (q (w 0x8240e280ab0325 0x104c07784e109d2 0xafc1eb83fd0806 0x3f402f80510026) (w 0x1461b985cd07f6 0x124457b83ff00fd 0x1e3c19582030186 0xbb409b80a30446)))) (q (q (q (w 0xafc1fd878107c6 0x46c35540ab8026 0x86c0fb8279014a 0x4d41318197042e) (w 0x28c509855f0386 0x15541bb856100d2 0x120a051c0f506e6 0xca423f81130f56)) (q (w 0x3ec46a802f0f1a 0x28c1eb83fd0806 0x1dc435d80ab0a56 0x16dc02886f30e42) (w 0xde42f185cd0b2a 0x3c1a2834b06e6 0xe0c1bd83fb057e 0x26c009837d0702))) (q (q (w 0x840e4400f81ea 0x135c0538221006a 0x1a40028a7d020e 0x69407f402184fa) (w 0xcc0768055005a 0x6842bf85250a82 0xf141e1805d0582 0xe041c480d9075e)) (q (w 0x16ac3c082ed0ee2 0x15e41bc859506ee 0xb607a83830272 0x17145a880ed10a1) (w 0xcb419985850c92 0xb41b8817d0f1e 0xddc1bc85db0b2a 0x1dc4010878105da)))))) (q (q (q (q (q (w 0x5ec379877b0e42 0x4c1be83810706 0x8607a800f0136 0x238411380150431) (w 0x218c1ae8033003e 0xcb41e180eb075a 0x1e3419183290656 0xdc402f838106f6)) (q (w 0xdcc2aa83770b56 0x3ac3be40158026 0x1ca016c32b0662 0x1a24252812f085e) (w 0xbb4016c02d0102 0x1da400a8592805f 0x1e34191832b01d6 0xddc2ed8519005e))) (q (q (w 0x4c1b8805f06f6 0xe22017c3790b2a 0xb4019c37b0096 0xb602f837b005e) (w 0x68c17680150065 0x1c5438d869d0dba 0x5604d8021005a 0xcac3bb81ad07dd)) (q (w 0xdc425f817d0f1a 0xbb40488033068a 0x1dd41f185030346 0xe141bd80150cca) (w 0x8402f800f0026 0x5cc1ed40158136 0x2440e2802d82de 0x5420886650a06)))) (q (q (q (w 0x26c007802100be 0x3e009837b070a 0x6b43f58485091d 0x860cf8082802b) (w 0xd7421485e10191 0x194c57484130042 0x1612010c013070a 0x120c2db89f108fe)) (q (w 0x17c00581c70bc6 0x13a42e884b3044e 0x1984326802109c2 0xdf40cd86570ca6) (w 0xc45748381070a 0x4c1bd800f002e 0xef4559400b81ea 0xf6437c873b001f))) (q (q (w 0x1ce422483cd039a 0x1b841a48003067a 0x12cc25280218026 0xf8a017c03109c2) (w 0x19f423c8073085e 0x1cf40ee86f905fa 0x137c0978011097a 0x1b8438786a10e6a)) (q (w 0xfc407a805f16de 0xce3a08503005e 0x2a540c7816f059d 0xc19e801b0fe2) (w 0xc437084df1726 0x4c1c1874115d6 0x139425980208037 0x1d0401780330036))))) (q (q (q (q (w 0x2c57580310706 0xf4a005c01306f6 0xff419983d9027e 0x7c20986e70c76) (w 0x4c15f875309d2 0xde42ca83730b9a 0x3d439980030eae 0x3bc04985288037)) (q (w 0xa0454a87590796 0x93c3ab833d12b6 0xc3ab82bf0036 0x6e01887330026) (w 0x14a200fc02d0a4d 0x12f41f181dd080a 0x7c252812f05a6 0x6c28180290502))) (q (q (w 0xdf43af865f0062 0x2c1c18381070a 0x1ab2005c37b0026 0x6e06580d10302) (w 0x222c01f82f7016d 0x7e0188143008e 0x224010c0c90e91 0x5442d1854b015e)) (q (w 0x1dd439c87570e92 0x23ac09384388053 0x22c067402d8492 0xbb43138b38805f) (w 0xd607a85808067 0x7e201fc0f50b09 0x3d40ad404781ea 0x170441c826a8097)))) (q (q (q (w 0x6fc10a40518966 0x29c136405586ca 0xe4c506835080bb 0xa34039846c80d3) (w 0x203414488ac8107 0x2b0c3f884fb09ea 0xec4275408b821a 0xa02049c24116fe)) (q (w 0xb423a409b88de 0x2962b3807e8147 0x2ae38c80c70c81 0x22440588a8d03fd) (w 0xc00f8b6b00fa 0x2c25787750b96 0x2242e180430062 0x1a24043873b010a))) (q (q (w 0x1c6c39386fb017e 0x238c22e40438976 0x14406b407d8132 0xfc08c40518596) (w 0x6d40db8090815f 0xec40c183d28163 0x2de57482d30266 0xf6417f8997060d)) (q (w 0x11542f183cd0bde 0xa3c2eb8aed09f2 0xed4325803f139e 0x197c1a483d3076e) (w 0xe041be866115ce 0x2ba416981330cba 0x2de05b80530966 0x1114199805302e1))))))) (q (q (q (q (q (q (w 0xf432e84c708e2 0xc1201ec37b15d2 0x2d0459888ad16f6 0x11bc329803d09f2) (w 0x132405b835d0022 0x28c005401195d2 0x445b4837b15d2 0x82008cae90992)) (q (w 0x1974001865b12fe 0xf632f81510b46 0x232c11a891d16d1 0xd7403b80168147) (w 0x2294217804f0116 0x89c27084131196 0xf425e8b63048e 0x2ba400884e50146))) (q (q (w 0x13e32b805306f6 0x8415f85cf07f9 0x104c32e865b009e 0xf425e83d709c2) (w 0x2ba41bd80110146 0x12141ea40118016 0x21940ee403d848e 0x12f427f84f5007a)) (q (w 0xd6c0b283be807b 0x1a4c2f381350066 0x841b6803507b2 0x1cc4001800d08fe) (w 0x5441bb87ff0bb6 0xe341c88ae906f6 0x1d0c3a280190026 0x640168011070a)))) (q (q (q (w 0x2ba400883850026 0xf2006c16706f6 0x5d4010c3f105a6 0x6401683930d4e) (w 0x2ba400883850026 0x4ba006c00d06f6 0x57c08e40118042 0x90423d82a1053a)) (q (w 0xe5415e86230ef6 0x31431140219392 0x3439180031392 0x1d440498710805b) (w 0x25b42a587328067 0x168c00d8020806b 0x178c307857102a2 0x188c01383730b9a))) (q (q (w 0xc0a885a31392 0x36a00dc00d0066 0x6c3af87130486 0x1baa00dc00d0066) (w 0x8637086e5072a 0x168c00d802d0975 0x21c40a9401b82a2 0x14dc059878108aa)) (q (w 0x2d0459b80b1011a 0xcac324868f09a6 0x26422983b1076e 0x1d7c29987410686) (w 0x287c269808e804f 0xec404e8b510c0a 0x114c1a1871d0c6a 0x2e438780170532))))) (q (q (q (q (w 0xb60138241006e 0xa64229891700f9 0x2e438780170772 0x9c0168097006e) (w 0x18b200bc00d0036 0x16a4347402793da 0x784006875f071e 0x90405c8066805b)) (q (w 0x7840134033844e 0x25c05c402780ea 0x1d4006802707c6 0x5c0168033005a) (w 0x3425740178036 0x2e438c870f0976 0xb60588490804f 0x5c013c0c5004d))) (q (q (w 0x7d41a386dc802f 0xd7c01f86090972 0x127422e836505a2 0x178c181860f082a) (w 0x6c00683430132 0x2ba019c721002e 0xbd410c83a70592 0x1aec379870b0766)) (q (w 0x25c0af875f0ee2 0x156c478848315aa 0xcc18185a30ae2 0x2640a885e30272) (w 0x5c009800d0686 0xde13e802e8067 0x1442db83450775 0x15b413f403d8596)))) (q (q (q (w 0x12c0af81f30b1e 0x145c57182150686 0x1d7c3b886f30e82 0xcc12d800d012e) (w 0x130a01fc01711e2 0x1b7411b803d0056 0xcc01f87210036 0xae00680170026)) (q (w 0x8dc0a880f900a9 0x47c14380948067 0xac0628720807b 0x18400d800d0066) (w 0x5e01580170026 0x341ca80030cc9 0x6e32f865b0cba 0x104c016402b802e))) (q (q (w 0x18a4325804709a6 0x183c1d883b70766 0xcac1968333065e 0x2642f183430cd2) (w 0x19b4006865f0532 0x5c32b80010056 0x1a4000c0170cb6 0xd0c1db867e802f)) (q (w 0xae00c87431396 0xac0a885a30a95 0x16e4399402d801a 0xc015802d0067) (w 0xd4009402b801a 0x340a885a30056 0x2cc4353402b8006 0xec419581df1186)))))) (q (q (q (q (q (w 0xd0c04c82990c72 0x3400c873108a6 0x234037402d8002 0x26414c86410656) (w 0xfe1ca802908a6 0x1d94461809b091d 0x26431d832b0f26 0x4006803f08a6)) (q (w 0x340168033005a 0x5d2015c02b0006 0xb6000800d0afa 0x17c03480338122) (w 0x13201fc02b0002 0x12e4ea821f1342 0x15a42c483390f25 0xec426989c10096))) (q (q (w 0x87c00683430132 0xac01f804b8002 0xac000805f0066 0x164113889e8057) (w 0xa3c11f403389a6 0x161c128800105a6 0x1360bc802a807f 0xca013c0270055)) (q (w 0x614000821f001a 0x12ec0138061009a 0x17c013803f0056 0xac0008185009a) (w 0xdcc40b8034801b 0x6e006801a804f 0xb45b480170095 0x34029800100be)))) (q (q (q (w 0x119c44440018036 0x5e0398044801b 0x4a00dc24b03d9 0xcf4017402b949e) (w 0x224007402d8006 0x2007c0010062 0x2214224402f8112 0x178c2db84a10686)) (q (w 0x73409a826304ea 0x1644010806f1426 0x1584017800b0a56 0xcf4000803106ee) (w 0x3c00c8003005a 0x23e2007c003067a 0x84421b402d872a 0x21bc260802d0067))) (q (q (w 0x55a016c09906ee 0x6cc03280358076 0x264195802d16a2 0xc4014800b0042) (w 0x4c00780030002 0x29cc1e9403b805e 0x5b40b4848f0656 0xc401d81ad0b42)) (q (w 0x21406a403b8002 0xcac5a881b3096a 0xa40108099005a 0x4c007800b077a) (w 0xec01780010062 0xcc33e40298006 0x84037806b0532 0xa41bb886f0016))))) (q (q (q (q (w 0xbc009800f0006 0xc0058026801f 0xe007802f0976 0x43412281d70449) (w 0x150a007c0030002 0xc000824d043e 0x29c2ea823a8027 0x8600184d3051a)) (q (w 0x103403980710181 0x9e001800102ea 0x3c3028a770121 0xd2014c003021a) (w 0x2d440d980650046 0xd0c260832b0762 0x6400080310152 0xc01b402d81ce))) (q (q (w 0xa4005802c8067 0x102016c0010062 0x18c22a83d702ee 0xcc02182ed02a6) (w 0x2d4409a87b90006 0xc401687ef0d2e 0x54052402d8002 0x130419585cb01d2)) (q (w 0x6400080310152 0xc401680290016 0x21402d40158002 0x5434b8b511412) (w 0x560008031005a 0x5400180f10685 0x401880290016 0x1b7c22186e68053)))) (q (q (q (w 0x12f43e2845507ae 0x134c041828d0082 0x40188003014e 0xddc2ed80330086) (w 0x37200ac029002a 0x2440038499010a 0xc40018015066e 0x12434540078002)) (q (w 0x2f403585330cf2 0x29c25e84f6802b 0x9f4014c00302ee 0xbb4357402d8006) (w 0x10c3dc88890052 0x133400a83b10fde 0x641bb85db0016 0xc4007802d0042))) (q (q (w 0x1402007c0070002 0xc26b8005020e 0x1a3c2a482d6800b 0x1ee435a80810966) (w 0x541d883c7013a 0x178c307800b099a 0x64003800f005e 0x15a411880968043)) (q (w 0x2c05e85330132 0x372016c007005e 0x2440428abb003e 0xc400185cb01d2) (w 0x7c06940338002 0x103c083810f016a 0xecc04280470826 0xc9c01c82bb057a)))))))) (q (q (q (q (q (w 0x1b9c36f85e502fa 0x16dc005802d0086 0x218c00c85e30c1e 0xbc00280210066) (w 0x3c00180010062 0xd8c0ff4005800e 0x8c56b843d0782 0x2822003c003014e)) (q (w 0xc434b8087022a 0x3e01780e30002 0x2b5a003c005000d 0xc00380a7051a) (w 0x1c1f18028800f 0x6c404f4007800a 0xc50f80910c0a 0x1400380010062))) (q (q (w 0x1524066868e800f 0x2743eb8111017e 0x1400c84cd002a 0x56017800b000e) (w 0x8ec2258087030d 0x29c146802909ea 0x54000802f0006 0x1c00280010062)) (q (w 0x86074809e803f 0x764c382bf0039 0x8600180210001 0x2ac36f801d0dcd) (w 0x178c2db88630132 0x760a885a30b2e 0x27c03f80250995 0xbc005801d01d2)))) (q (q (q (w 0x1400c80310006 0x400a801f000e 0xd4c0ff8292800b 0x4042028a050012) (w 0x15c009839709c6 0xc281821f049a 0x1e00280010062 0xc421481ad1679)) (q (w 0x17c00380910002 0x1332004c003000a 0x9c36a808b0016 0xc416981750762) (w 0x17c00380910002 0x1e0048003000a 0x10ec1d8800f0685 0xf7c1f18017001a))) (q (q (w 0xa4005839900e2 0x40348503049a 0xc002800700be 0x6b40d5801c8013) (w 0x1ec125818f0016 0xb4c00480910fe2 0x17c00c80010062 0x160038003000a)) (q (w 0x14001828500f1 0x242003c0010062 0xc40028003015a 0x1c004c3370002) (w 0x372006c0010062 0x2440a0806d03a2 0x2a2007c0a10006 0x172c015869710c6))))) (q (q (q (w 0x3400380a1001e 0x1e00280010062 0xc071803d07c1 0x40048030801b) (w 0xa2c1588aae8013 0x2e8c0798003071e 0x3c0708107005e 0xc003800d0012)) (q (w 0x1e00280010062 0x4416981dd0175 0x172004c00300be 0x2400280030026) (w 0x1401880070036 0x40c1f140078002 0xf8a004c00300ea 0xc1f081db13d6))) (q (q (w 0xc54b8090801b 0x1a5c260400f801a 0x3c004800b0042 0xc40028007001a) (w 0x21c00040078002 0xc40018007061e 0x50002 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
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
  intro h31 h48 h55 h59 h61 h75 h79 h95 h96 h97 h112 h119 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u80 := (R u111 (R u79 (R u75 Z757 75) 79) 111)
  have u77 := (R u111 (R u79 (R u75 Z763 75) 79) 111)
  have u71 := (R u111 (R u79 (R u75 Z768 75) 79) 111)
  have u47 := (R u111 Z2382 111)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s2076050 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1322 82),(R (R Z2619 u55 55) u59 59),Z3839⟩,⟨(R Z509 u66 66),(R Z1526 u62 62),(R Z2883 u55 55),(R Z3951 u109 109)⟩,⟨Z941,(R u34 Z1911 34),(R u63 (R u48 Z3270 48) 63),Z4058⟩,⟨Z1135,(R u48 Z2228 48),Z3635,Z4160⟩⟩,⟨⟨(R u65 Z130 65),(R u75 Z1375 75),Z2665,Z3883⟩,⟨Z628,(R Z1631 u31 31),(R (R Z2935 u59 59) u61 61),(R Z3993 u103 103)⟩,⟨(R u82 Z997 82),Z1971,Z3359,(R Z4077 u96 96)⟩,⟨Z1192,Z2281,Z3721,Z1192⟩⟩,⟨⟨(R Z268 u2 2),Z1413,Z2700,Z3912⟩,⟨Z794,Z1764,Z2995,Z4018⟩,⟨Z1051,(R (R Z2058 u103 103) u112 112),Z3498,(R Z4112 u103 103)⟩,⟨(R Z1234 u96 96),(R (R Z2377 u109 109) u112 112),Z3764,(R Z1234 u96 96)⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z1464,(R u126 Z2781 126),Z3932⟩,⟨(R u82 Z906 82),(R u98 Z1838 98),(R (R Z3118 u123 123) u128 128),(R Z4038 u103 103)⟩,⟨(R u18 Z1088 18),(R u98 Z2145 98),Z3591,Z4141⟩,⟨Z1274,Z2525,Z3808,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1329 82),(R (R Z2641 u119 119) u123 123),Z3848⟩,⟨(R u79 (R u75 Z544 75) 79),(R u126 Z1535 126),Z2904,Z3956⟩,⟨Z952,Z1929,(R u63 (R u48 Z3274 48) 63),Z4062⟩,⟨(R (R Z1155 u31 31) u55 55),Z2233,Z3642,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z184,Z1395,Z2678,Z3895⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),Z2958,(R Z3997 u109 109)⟩,⟨(R u82 Z1007 82),(R (R Z1984 u47 47) u55 55),Z3395,Z4093⟩,⟨Z1202,(R (R Z2297 u47 47) u61 61),Z3733,Z1202⟩⟩,⟨⟨Z287,Z1429,(R (R Z2726 u55 55) u61 61),Z3916⟩,⟨(R Z798 u15 15),(R u34 Z1800 34),(R u126 Z3004 126),(R Z4023 u107 107)⟩,⟨Z1058,Z2076,Z3540,(R Z4118 u107 107)⟩,⟨Z1242,(R u48 Z2452 48),Z3784,Z1242⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z1473 u31 31) u61 61),(R u126 Z2788 126),Z3936⟩,⟨(R u82 Z912 82),Z1852,(R (R Z3122 u123 123) u128 128),Z4043⟩,⟨(R u82 Z1107 82),(R u98 Z2157 98),Z3596,Z4145⟩,⟨Z1285,Z2541,Z3816,Z1285⟩⟩⟩,⟨⟨⟨Z88,Z1341,(R (R Z2646 u119 119) u123 123),Z3860⟩,⟨Z565,(R Z1547 u96 96),(R (R Z2910 u119 119) u128 128),Z3981⟩,⟨Z964,(R u98 Z1942 98),Z3325,(R (R Z4068 u96 96) u107 107)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R u48 Z2241 48),Z3680,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z199 1),Z1401,Z2682,Z3901⟩,⟨(R (R Z718 u77 77) u80 80),(R u98 Z1737 98),(R (R Z2964 u123 123) u125 125),Z4007⟩,⟨(R u82 Z1012 82),(R u48 Z2019 48),Z3451,(R (R Z4103 u103 103) u107 107)⟩,⟨Z1215,Z2329,Z3739,Z1215⟩⟩,⟨⟨Z316,(R Z1441 u96 96),(R (R Z2750 u119 119) u125 125),Z3922⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1811 34),Z3071,Z4028⟩,⟨Z1069,Z2100,Z3572,(R Z4122 u107 107)⟩,⟨Z1254,(R u48 (R Z2458 u47 47) 48),Z3791,Z1254⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z1497 u77 77) u95 95) u125 125),Z2795,Z3942⟩,⟨Z922,Z1872,(R u126 Z3223 126),Z4047⟩,⟨(R u82 Z1114 82),Z2172,Z3614,Z4149⟩,⟨(R u18 Z1290 18),(R u34 (R u18 Z2561 18) 34),Z3828,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z1366 u11 11) u31 31) u59 59),Z2654,Z3875⟩,⟨(R u75 Z600 75),Z1623,Z2921,Z3985⟩,⟨(R u18 Z971 18),(R u98 Z1950 98),Z3335,(R Z4073 u96 96)⟩,⟨Z1186,Z2269,Z3697,Z1186⟩⟩,⟨⟨(R u1 Z211 1),Z1406,Z2693,(R Z3907 u107 107)⟩,⟨Z789,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2990 u62 62),Z4012⟩,⟨Z1038,(R u48 Z2028 48),Z3491,(R Z4108 u103 103)⟩,⟨(R Z1229 u96 96),(R u48 Z2342 48),Z3760,(R Z1229 u96 96)⟩⟩,⟨⟨Z378,(R Z1446 u96 96),Z2757,Z3926⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1827 98),(R Z3094 u59 59),Z4032⟩,⟨Z1076,(R u34 Z2125 34),Z3578,(R Z4128 u109 109)⟩,⟨Z1267,Z2499,Z3800,Z1267⟩⟩,⟨⟨Z486,Z1502,Z2875,(R Z3946 u96 96)⟩,⟨Z936,(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R Z4053 u103 103)⟩,⟨Z1126,(R (R (R Z2196 u11 11) u47 47) u59 59),Z3619,Z4155⟩,⟨(R u18 Z1303 18),(R u98 (R u82 Z2587 82) 98),Z3832,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1323 82),(R (R Z2620 u55 55) u59 59),Z3840⟩,⟨(R Z510 u66 66),Z1532,(R Z2884 u55 55),Z3953⟩,⟨Z948,(R u34 Z1916 34),(R u63 Z3271 63),Z4059⟩,⟨(R (R Z1151 u31 31) u55 55),(R u48 Z2229 48),Z3637,Z4162⟩⟩,⟨⟨(R Z165 u2 2),(R u75 Z1381 75),Z2670,Z3884⟩,⟨Z637,(R u34 (R u1 Z1663 1) 34),(R (R Z2938 u59 59) u61 61),(R Z3994 u103 103)⟩,⟨(R u82 Z998 82),(R (R Z1979 u47 47) u55 55),Z3375,(R Z4079 u103 103)⟩,⟨Z1197,Z2283,Z3722,Z1197⟩⟩,⟨⟨Z275,Z1418,(R (R Z2721 u55 55) u61 61),Z3913⟩,⟨(R u48 Z795 48),Z1770,(R u126 Z2997 126),(R Z4019 u96 96)⟩,⟨Z1052,(R (R Z2059 u103 103) u112 112),Z3506,(R (R Z4114 u107 107) u109 109)⟩,⟨Z1235,(R u48 Z2446 48),Z3765,Z1235⟩⟩,⟨⟨(R Z402 u71 71),(R (R Z1469 u31 31) u61 61),Z2782,Z3933⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),(R (R Z3119 u123 123) u128 128),(R Z4039 u107 107)⟩,⟨(R u18 Z1089 18),(R u98 Z2148 98),Z3593,Z4142⟩,⟨Z1277,(R Z2537 u97 97),Z3809,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1332 82),(R (R Z2642 u119 119) u123 123),Z3849⟩,⟨(R u79 (R u75 Z550 75) 79),(R u126 Z1536 126),(R (R Z2906 u119 119) u128 128),Z3957⟩,⟨Z960,(R u98 Z1932 98),Z3317,Z4063⟩,⟨Z1156,(R u48 Z2235 48),Z3651,Z1156⟩⟩,⟨⟨Z185,Z1397,Z2679,Z3896⟩,⟨Z694,(R u34 (R Z1729 u2 2) 34),(R (R Z2959 u123 123) u125 125),(R Z3998 u109 109)⟩,⟨(R u82 Z1008 82),Z2011,Z3397,Z4095⟩,⟨Z1211,(R (R Z2299 u47 47) u61 61),Z3735,Z1211⟩⟩,⟨⟨Z288,Z1430,Z2733,Z3918⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1801 34),Z3007,(R Z4024 u109 109)⟩,⟨Z1063,Z2077,Z3542,(R Z4119 u107 107)⟩,⟨Z1247,(R u48 Z2453 48),Z3786,Z1247⟩⟩,⟨⟨(R u1 Z423 1),Z1478,Z2789,Z3937⟩,⟨(R u82 Z914 82),Z1854,(R Z3123 u128 128),Z4044⟩,⟨(R u82 Z1108 82),(R u98 Z2160 98),Z3602,Z4146⟩,⟨Z1286,(R u34 (R u18 Z2551 18) 34),Z3817,Z1286⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1343,Z2647,Z3861⟩,⟨Z585,Z1617,(R Z2911 u128 128),Z3982⟩,⟨Z966,(R u98 Z1943 98),Z3327,(R (R Z4069 u96 96) u109 109)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u48 Z2242 48),Z3683,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z205 1),Z1402,Z2690,Z3902⟩,⟨(R (R Z719 u77 77) u80 80),(R u98 Z1739 98),Z2965,Z4008⟩,⟨Z1021,(R u48 Z2020 48),Z3475,(R (R Z4104 u103 103) u109 109)⟩,⟨Z1218,(R u48 Z2330 48),Z3741,Z1218⟩⟩,⟨⟨Z319,(R Z1442 u96 96),(R (R Z2752 u119 119) u125 125),Z3923⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1813 34),Z3091,Z4029⟩,⟨Z1070,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3574,(R Z4125 u109 109)⟩,⟨Z1260,(R u48 (R Z2459 u47 47) 48),Z3792,Z1260⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R (R (R Z1499 u77 77) u95 95) u125 125),(R u126 Z2799 126),Z3943⟩,⟨Z924,Z1877,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4048⟩,⟨(R u82 Z1115 82),(R (R Z2191 u47 47) u59 59),Z3616,Z4150⟩,⟨(R u18 Z1293 18),(R u98 (R u82 Z2577 82) 98),Z3829,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z1367 u11 11) u31 31) u59 59),Z2655,Z3880⟩,⟨(R Z617 u80 80),(R Z1628 u31 31),Z2922,Z3986⟩,⟨(R u18 Z972 18),Z1959,Z3337,(R Z4074 u96 96)⟩,⟨Z1187,(R (R Z2271 u107 107) u112 112),Z3716,Z1187⟩⟩,⟨⟨(R u65 Z226 65),Z1407,Z2696,(R Z3908 u109 109)⟩,⟨(R u48 Z790 48),Z1746,(R Z2991 u62 62),Z4013⟩,⟨Z1039,(R u48 Z2031 48),Z3493,(R Z4109 u103 103)⟩,⟨(R Z1230 u96 96),(R u48 Z2344 48),Z3761,(R Z1230 u96 96)⟩⟩,⟨⟨Z391,Z1447,(R Z2775 u62 62),(R Z3928 u103 103)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1828 98),(R Z3096 u59 59),Z4034⟩,⟨(R u18 Z1081 18),(R u34 Z2128 34),Z3579,(R Z4129 u109 109)⟩,⟨Z1268,Z2511,Z3803,Z1268⟩⟩,⟨⟨Z491,Z1503,Z2878,Z3947⟩,⟨Z937,Z1905,(R (R u126 Z3229 126) u128 128),(R Z4054 u107 107)⟩,⟨Z1129,Z2223,Z3620,Z4156⟩,⟨(R u18 Z1306 18),Z2594,Z3833,(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1325 82),Z2624,Z3841⟩,⟨(R u79 (R u75 Z539 75) 79),(R u126 Z1533 126),Z2897,Z3954⟩,⟨Z949,(R u34 Z1918 34),(R u63 (R u48 Z3272 48) 63),Z4060⟩,⟨(R (R Z1153 u31 31) u55 55),(R u48 Z2230 48),Z3639,Z4163⟩⟩,⟨⟨Z172,(R (R Z1389 u95 95) u123 123),Z2671,Z3885⟩,⟨Z638,(R u34 (R u1 Z1666 1) 34),Z2947,(R Z3995 u107 107)⟩,⟨(R u82 Z999 82),(R (R Z1982 u47 47) u55 55),Z3382,(R Z4081 u107 107)⟩,⟨Z1199,Z2285,Z3724,Z1199⟩⟩,⟨⟨Z277,Z1423,(R (R Z2722 u55 55) u61 61),Z3914⟩,⟨(R u48 Z796 48),(R (R (R Z1794 u97 97) u103 103) u107 107),(R u126 Z2998 126),Z4020⟩,⟨Z1053,Z2064,Z3524,(R Z4116 u107 107)⟩,⟨Z1236,(R u48 Z2448 48),Z3773,Z1236⟩⟩,⟨⟨(R (R Z403 u71 71) u80 80),(R (R Z1470 u31 31) u61 61),Z2783,Z3934⟩,⟨(R u82 Z909 82),(R u98 Z1840 98),(R (R Z3120 u123 123) u128 128),(R Z4040 u109 109)⟩,⟨(R u18 Z1094 18),(R u98 Z2151 98),Z3594,Z4143⟩,⟨Z1280,(R Z2538 u97 97),Z3810,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1334 82),(R Z2644 u123 123),Z3854⟩,⟨(R u79 (R u75 Z555 75) 79),(R u126 Z1545 126),(R (R Z2907 u119 119) u128 128),Z3958⟩,⟨Z961,(R u98 Z1936 98),Z3318,(R Z4065 u96 96)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u48 Z2236 48),Z3661,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z189 u66 66),Z1399,Z2680,Z3899⟩,⟨Z695,(R u98 Z1735 98),(R (R Z2960 u123 123) u125 125),Z4005⟩,⟨(R u82 Z1009 82),(R u48 Z2013 48),Z3445,Z4097⟩,⟨Z1212,(R (R Z2300 u47 47) u61 61),Z3737,Z1212⟩⟩,⟨⟨(R Z298 u66 66),Z1436,(R (R Z2747 u119 119) u125 125),Z3920⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1802 34),(R u126 Z3010 126),Z4026⟩,⟨Z1064,Z2083,Z3543,(R Z4120 u107 107)⟩,⟨Z1248,(R u48 (R Z2456 u47 47) 48),Z3787,Z1248⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1495 u95 95) u125 125),(R u126 Z2793 126),Z3938⟩,⟨(R u82 (R Z916 u66 66) 82),Z1866,(R u126 Z3220 126),Z4045⟩,⟨(R u82 Z1109 82),(R u98 Z2161 98),Z3604,Z4147⟩,⟨Z1287,(R u34 (R u18 Z2557 18) 34),Z3823,Z1287⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1363 u31 31) u59 59),Z2652,Z3866⟩,⟨(R u75 Z593 75),Z1618,Z2912,Z3983⟩,⟨Z967,(R u98 Z1944 98),Z3328,(R Z4071 u96 96)⟩,⟨Z1182,Z2247,Z3684,Z1182⟩⟩,⟨⟨(R u1 Z206 1),Z1403,Z2691,(R Z3903 u96 96)⟩,⟨(R (R Z720 u77 77) u80 80),(R u98 Z1740 98),Z2968,Z4009⟩,⟨Z1023,Z2021,Z3488,(R Z4106 u103 103)⟩,⟨Z1224,(R u48 Z2331 48),Z3756,Z1224⟩⟩,⟨⟨(R Z321 u15 15),(R Z1443 u96 96),Z2753,Z3924⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1814 34),(R Z3092 u59 59),Z4030⟩,⟨Z1072,(R u34 Z2119 34),Z3575,(R Z4126 u109 109)⟩,⟨Z1262,(R u48 (R Z2460 u47 47) 48),Z3794,Z1262⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z1500,Z2802,Z3944⟩,⟨Z934,Z1888,(R (R u126 (R Z3225 u125 125) 126) u128 128),(R Z4050 u96 96)⟩,⟨(R u82 Z1120 82),(R (R (R Z2193 u11 11) u47 47) u59 59),Z3617,Z4153⟩,⟨(R u18 Z1297 18),(R u98 (R u82 Z2583 82) 98),Z3830,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z1369,Z2656,Z3881⟩,⟨Z624,(R Z1629 u31 31),(R (R Z2933 u59 59) u61 61),(R Z3987 u96 96)⟩,⟨(R u18 Z983 18),Z1962,Z3339,(R Z4075 u96 96)⟩,⟨Z1190,(R (R Z2272 u107 107) u112 112),Z3718,Z1190⟩⟩,⟨⟨(R u65 Z239 65),Z1411,Z2697,Z3910⟩,⟨(R u48 Z792 48),Z1751,(R u126 Z2992 126),Z4014⟩,⟨Z1043,Z2053,Z3495,(R Z4110 u103 103)⟩,⟨(R Z1232 u96 96),(R u126 Z2374 126),Z3762,(R Z1232 u96 96)⟩⟩,⟨⟨Z395,Z1452,(R Z2778 u62 62),(R Z3929 u107 107)⟩,⟨(R u82 Z902 82),(R u98 Z1836 98),Z3111,(R Z4035 u96 96)⟩,⟨(R u18 Z1083 18),(R u34 Z2132 34),Z3586,(R Z4130 u109 109)⟩,⟨Z1271,Z2512,Z3805,Z1271⟩⟩,⟨⟨Z497,Z1512,(R Z2880 u55 55),(R Z3949 u103 103)⟩,⟨Z938,(R u34 Z1906 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R Z4055 u109 109)⟩,⟨Z1130,(R u48 Z2224 48),Z3632,Z4158⟩,⟨(R u82 Z1316 82),(R (R Z2615 u55 55) u59 59),Z3835,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1328 82),Z2630,Z3847⟩,⟨(R u79 (R u75 Z543 75) 79),Z1534,Z2898,Z3955⟩,⟨Z950,(R u34 Z1922 34),(R u63 Z3273 63),Z4061⟩,⟨(R (R Z1154 u31 31) u55 55),Z2232,Z3641,Z4165⟩⟩,⟨⟨Z173,Z1394,Z2673,Z3886⟩,⟨(R Z639 u15 15),(R u34 (R u1 Z1668 1) 34),Z2948,(R Z3996 u107 107)⟩,⟨(R u82 Z1000 82),(R (R Z1983 u47 47) u55 55),Z3392,(R Z4083 u109 109)⟩,⟨Z1200,Z2294,Z3726,Z1200⟩⟩,⟨⟨Z281,Z1424,(R (R Z2724 u55 55) u61 61),Z3915⟩,⟨(R u48 Z797 48),Z1799,(R u126 Z3003 126),(R Z4022 u103 103)⟩,⟨Z1057,Z2065,Z3536,(R Z4117 u107 107)⟩,⟨Z1239,(R u48 Z2450 48),Z3774,Z1239⟩⟩,⟨⟨(R (R Z404 u71 71) u80 80),(R (R Z1471 u31 31) u61 61),(R u126 Z2787 126),Z3935⟩,⟨(R u82 Z910 82),(R u98 Z1841 98),(R Z3121 u123 123),Z4042⟩,⟨(R u82 Z1103 82),(R u98 Z2154 98),Z3595,Z4144⟩,⟨Z1282,(R Z2539 u97 97),Z3813,Z1282⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1337,(R (R Z2645 u119 119) u123 123),Z3858⟩,⟨(R (R u75 Z562 75) u107 107),(R u126 Z1546 126),(R (R Z2909 u119 119) u128 128),Z3959⟩,⟨Z962,(R u98 Z1937 98),Z3321,(R (R Z4067 u96 96) u103 103)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u48 Z2240 48),Z3672,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R Z191 u66 66),Z1400,Z2681,Z3900⟩,⟨Z717,(R u98 Z1736 98),(R (R Z2961 u123 123) u125 125),Z4006⟩,⟨(R u82 Z1011 82),(R u48 Z2016 48),Z3449,Z4099⟩,⟨Z1214,(R (R Z2302 u47 47) u61 61),Z3738,Z1214⟩⟩,⟨⟨Z310,Z1440,(R (R Z2748 u119 119) u125 125),Z3921⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1810 34),Z3015,Z4027⟩,⟨Z1065,Z2088,Z3553,(R Z4121 u107 107)⟩,⟨Z1251,(R u48 (R Z2457 u47 47) 48),Z3789,Z1251⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R (R (R Z1496 u77 77) u95 95) u125 125),(R u126 Z2794 126),Z3941⟩,⟨Z917,Z1867,(R u126 Z3221 126),Z4046⟩,⟨(R u82 Z1113 82),(R u98 Z2163 98),Z3613,Z4148⟩,⟨Z1288,(R u34 (R u18 Z2560 18) 34),Z3826,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z1364 u11 11) u31 31) u59 59),Z2653,Z3868⟩,⟨(R u75 Z599 75),Z1620,Z2920,Z3984⟩,⟨Z970,(R u98 Z1948 98),Z3333,(R Z4072 u96 96)⟩,⟨Z1184,Z2265,Z3686,Z1184⟩⟩,⟨⟨(R u1 Z207 1),Z1404,Z2692,(R Z3906 u103 103)⟩,⟨(R (R Z721 u77 77) u80 80),(R u98 Z1742 98),Z2969,Z4011⟩,⟨Z1025,(R u48 Z2025 48),Z3489,(R Z4107 u103 103)⟩,⟨Z1227,(R u48 Z2333 48),Z3758,Z1227⟩⟩,⟨⟨Z353,(R Z1445 u96 96),Z2756,(R Z3925 u96 96)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1826 98),(R Z3093 u59 59),Z4031⟩,⟨Z1074,(R u34 Z2122 34),Z3577,(R Z4127 u109 109)⟩,⟨Z1265,Z2488,Z3799,Z1265⟩⟩,⟨⟨(R u65 Z452 65),Z1501,Z2859,Z3945⟩,⟨Z935,(R (R (R Z1899 u97 97) u103 103) u109 109),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z4051⟩,⟨(R u82 Z1121 82),(R (R (R Z2195 u11 11) u47 47) u59 59),Z3618,Z4154⟩,⟨(R u18 Z1299 18),(R u98 (R u82 Z2586 82) 98),Z3831,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R u75 Z1370 75),Z2664,Z3882⟩,⟨Z626,(R Z1630 u31 31),(R (R Z2934 u59 59) u61 61),(R Z3988 u96 96)⟩,⟨(R u18 Z985 18),Z1965,Z3341,(R Z4076 u96 96)⟩,⟨Z1191,(R (R Z2274 u107 107) u112 112),Z3719,Z1191⟩⟩,⟨⟨(R (R Z244 u71 71) u77 77),Z1412,Z2699,Z3911⟩,⟨(R u48 Z793 48),Z1763,Z2994,Z4017⟩,⟨Z1044,Z2056,Z3496,(R Z4111 u103 103)⟩,⟨(R Z1233 u96 96),(R u126 Z2375 126),Z3763,(R Z1233 u96 96)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z1455,(R Z2779 u62 62),(R Z3930 u109 109)⟩,⟨(R u82 Z903 82),(R u98 Z1837 98),Z3112,Z4036⟩,⟨(R u18 Z1087 18),(R u34 Z2134 34),Z3589,(R Z4131 u109 109)⟩,⟨Z1273,Z2513,Z3806,Z1273⟩⟩,⟨⟨Z498,(R Z1525 u62 62),(R Z2881 u55 55),(R Z3950 u107 107)⟩,⟨Z940,(R u34 Z1910 34),(R u63 Z3269 63),Z4057⟩,⟨Z1132,Z2227,Z3633,Z4159⟩,⟨(R u82 Z1319 82),(R (R Z2616 u55 55) u59 59),Z3837,(R u82 Z1319 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
