import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2568214 : Store4 := (node (node (node (node (node (lf 90119) (lf 63225610002451) (lf 53332555767837) (lf 3375481)) (node (lf 5570453523) (lf 106115288604825) (lf 59930564976683) (lf 786462)) (node (lf 10805772432) (lf 15638077641) (lf 1693419987324829752) (lf 133053792796736)) (node (lf 58827026571307) (lf 1080978823360086160) (lf 3522871) (lf 58827026571307))) (node (node (lf 10134610055) (lf 12148170901) (lf 126459139874978) (lf 100065222246416)) (node (lf 47832446984199) (lf 1441187618644951072) (lf 16040911023) (lf 14362001443)) (node (lf 1417385) (lf 6241755149) (lf 16376496348) (lf 131955220676686)) (node (lf 15906218125) (lf 16443416787) (lf 3211591) (lf 15906218125))) (node (node (lf 2885804043) (lf 101167352135846) (lf 131407277777123) (lf 100065759117336)) (node (lf 119309428072601) (lf 1630279) (lf 1085498367919390896) (lf 11677491246)) (node (lf 127005338443943) (lf 131405666967755) (lf 3457297) (lf 16241279072)) (node (lf 1071953480082866318) (lf 999917878962077846) (lf 3539287) (lf 1071953480082866318))) (node (node (lf 113811198697607) (lf 35737953443865) (lf 136905372803303) (lf 13825064988)) (node (lf 35736342749213) (lf 127008023044231) (lf 133605831098546) (lf 12214640694)) (node (lf 7046832169) (lf 62128917192781) (lf 3162407) (lf 16241279082)) (node (lf 132503030849709) (lf 119311441666201) (lf 3211625) (lf 132503030849709)))) (node (node (node (lf 1327238) (lf 16308953267) (lf 1810637) (lf 3506553)) (node (lf 14228553877) (lf 7084382990303170461848) (lf 13355929156955920744490) (lf 868382)) (node (lf 352291) (lf 15638012041) (lf 136904835801273) (lf 786499)) (node (lf 1417261) (lf 14430150867) (lf 3440961) (lf 1417261))) (node (node (lf 13355901063) (lf 1098979476296319124) (lf 958565) (lf 117657408552976)) (node (lf 118209782145159) (lf 12953452704) (lf 62129454063665) (lf 1876131)) (node (lf 1876141) (lf 13758980237) (lf 3187075) (lf 14362124374)) (node (lf 1360113478899417126) (lf 16443482325) (lf 3359055) (lf 1360113478899417126))) (node (node (lf 1171471) (lf 1515577) (lf 1071984270166999206) (lf 10201333784)) (node (lf 7969822186296669536392) (lf 47834057990151) (lf 7852679267) (lf 11677769774)) (node (lf 100617059360903) (lf 8781587041621250719886) (lf 3522841) (lf 1876074)) (node (lf 35737416622125) (lf 66526426882133) (lf 3440993) (lf 35737416622125))) (node (node (lf 44533509398543) (lf 106115288719541) (lf 136904835915945) (lf 868380)) (node (lf 53328528793625) (lf 1035945575462789254) (lf 13724904574675183108148) (lf 131953610063926)) (node (lf 11879653543) (lf 62128917192721) (lf 3440943) (lf 136355683172466)) (node (lf 106114751783057) (lf 1117012018962530504) (lf 3285391) (lf 106114751783057)))) (node (node (node (lf 2617368583) (lf 4094074931) (lf 1585320401323098192) (lf 3416479)) (node (lf 47830836387863) (lf 1466539) (lf 16175177901) (lf 11677319203)) (node (lf 1400995) (lf 58829174300683) (lf 136904768684216) (lf 16241279043)) (node (lf 4094009357) (lf 133055269994707) (lf 3547567) (lf 4094009357))) (node (node (lf 9740205152083657170950) (lf 1396146674501828630) (lf 2007269) (lf 9664544784)) (node (lf 117659959222406) (lf 680003) (lf 1657386792527724592) (lf 16107044899)) (node (lf 30239724216359) (lf 14832738445) (lf 3326211) (lf 131955757547606)) (node (lf 97318524510375) (lf 1540279456911474758) (lf 3539279) (lf 97318524510375))) (node (node (lf 25840603750411) (lf 35737953558569) (lf 1071983720075411622) (lf 131951596797976)) (node (lf 1288047087694561294) (lf 127007486189767) (lf 7718199347) (lf 131953073193006)) (node (lf 6715398561535624495238) (lf 1712209) (lf 3473695) (lf 16242221170)) (node (lf 62126769446959) (lf 66526426882121) (lf 3539297) (lf 62126769446959))) (node (node (lf 7674566190327676371080) (lf 106115288719513) (lf 132506789159081) (lf 286750)) (node (lf 35736342732825) (lf 7047094345) (lf 16443662517) (lf 113262583201856)) (node (lf 12416589993) (lf 132505178595529) (lf 3162419) (lf 12416589993)) (node (lf 132504104607917) (lf 1827037) (lf 3482023) (lf 132504104607917)))) (node (node (node (lf 9597689991) (lf 4094074901) (lf 12986944727638820388896) (lf 9663922192)) (node (lf 47832446984211) (lf 1581121) (lf 16175194343) (lf 12885426211)) (node (lf 10773348927599370633250) (lf 1679437) (lf 16376496348) (lf 13825253454)) (node (lf 11611234445) (lf 7852466261) (lf 3260741) (lf 11611234445))) (node (node (lf 110511187370119) (lf 101717107957911) (lf 1612345848116297798) (lf 10200776728)) (node (lf 84628054252200188107210760) (lf 1745097) (lf 132507057856689) (lf 16643981347)) (node (lf 88859811084653856798556166) (lf 1504246261309063238) (lf 3514795) (lf 1876064)) (node (lf 131403384971431) (lf 119311441649815) (lf 3359063) (lf 131403384971431))) (node (node (lf 43432789794823) (lf 66524279136297) (lf 66528037642313) (lf 11677319196)) (node (lf 157232243326990) (lf 127007083520135) (lf 133605898215603) (lf 12214362166)) (node (lf 1384489) (lf 62127843434569) (lf 3195173) (lf 131956831289446)) (node (lf 62126769446953) (lf 66526963769369) (lf 3424615) (lf 62126769446953))) (node (node (lf 7674638256168252833928) (lf 136901614297241) (lf 9150666052578913616040) (lf 12885426206)) (node (lf 53328528744465) (lf 14027399367) (lf 2039929) (lf 15369502784)) (node (lf 15637881001) (lf 132505178546321) (lf 3359031) (lf 15637881001)) (node (lf 132503030800529) (lf 1827027) (lf 3277173) (lf 132503030800529))))) (node (node (node (node (lf 155655) (lf 11289920812058490978322) (lf 53332555702301) (lf 3424633)) (node (lf 29139004497941) (lf 136902151184553) (lf 7181459531) (lf 827422)) (node (lf 12886220952) (lf 14027399305) (lf 136905641238745) (lf 136352327729216)) (node (lf 58827026554891) (lf 1728595) (lf 3211577) (lf 58827026554891))) (node (node (lf 11208351879) (lf 16443154611) (lf 133056209641634) (lf 105562780467216)) (node (lf 100615582834823) (lf 106115288670369) (lf 16040714415) (lf 14362632278)) (node (lf 1482921) (lf 14027432139) (lf 1958111) (lf 133054732320846)) (node (lf 1062946280693907596) (lf 14832836821) (lf 3293511) (lf 1062946280693907596))) (node (node (lf 5033287691) (lf 101167352135830) (lf 131407143526599) (lf 105563317338136)) (node (lf 6789122479188201341064) (lf 47834058006599) (lf 1085498367650955440) (lf 113261375242286)) (node (lf 100616656707719) (lf 131405532717199) (lf 3490065) (lf 16643981408)) (node (lf 1071953480082833550) (lf 999917328870719638) (lf 3244381) (lf 1071953480082833550))) (node (node (lf 113259362508934) (lf 66524816023593) (lf 132506789404873) (lf 14362001436)) (node (lf 53328528793629) (lf 1035945575865450695) (lf 2007157) (lf 15369420854)) (node (lf 3825541129) (lf 53331750395921) (lf 3211559) (lf 16643981418)) (node (lf 106114751783081) (lf 136903762043033) (lf 3309929) (lf 106114751783081)))) (node (node (node (lf 1105927) (lf 1089971177462849698) (lf 1827031) (lf 3539321)) (node (lf 1237015) (lf 9150449853405433594024) (lf 1941613) (lf 16107044894)) (node (lf 417827) (lf 8560262142083443769480) (lf 136905574121688) (lf 15435874371)) (node (lf 4094009387) (lf 133605092925651) (lf 3473729) (lf 4094009387))) (node (node (lf 13356032135) (lf 1499191) (lf 1876195) (lf 9664462864)) (node (lf 100065759912070) (lf 106115221553312) (lf 1657386792527921232) (lf 15436374118)) (node (lf 1876149) (lf 14832771277) (lf 3195139) (lf 15369683030)) (node (lf 1360113478899417102) (lf 14832803989) (lf 3440975) (lf 1360113478899417102))) (node (node (lf 25840603766799) (lf 35737953558581) (lf 8781695141208057757862) (lf 15369175064)) (node (lf 7969822190145161576584) (lf 98530627489893313900199942) (lf 7852679251) (lf 15369355310)) (node (lf 127005875364007) (lf 8781650092566125297806) (lf 3359007) (lf 16107044965)) (node (lf 62125695688749) (lf 53332287348809) (lf 3473761) (lf 62125695688749))) (node (node (lf 82209907429036952849072140) (lf 101717107974297) (lf 128108608430249) (lf 16107044892)) (node (lf 35736342749201) (lf 1646665) (lf 16712114419) (lf 133053121708086)) (node (lf 12416524455) (lf 101553901283135817486237712) (lf 3457327) (lf 12416524455)) (node (lf 132504104607919) (lf 977398781112287384) (lf 3375473) (lf 132504104607919)))) (node (node (node (lf 2617434119) (lf 7852171315) (lf 1585320401323098144) (lf 3383707)) (node (lf 47832447000599) (lf 1458346) (lf 132507057627309) (lf 11678277678)) (node (lf 1466531) (lf 12175328511995280900106) (lf 1121530463204868280) (lf 16643981379)) (node (lf 7315365933) (lf 6241820755) (lf 3178821) (lf 7315365933))) (node (node (lf 84122371432583) (lf 1396146674501730326) (lf 1892455) (lf 131951059927056)) (node (lf 1253401) (lf 811075) (lf 1657386792259289136) (lf 16107462768)) (node (lf 56628003282983) (lf 15906480269) (lf 3350935) (lf 133055269191766)) (node (lf 97318524510351) (lf 1540279456911474710) (lf 3211601) (lf 97318524510351))) (node (node (lf 43432789794827) (lf 35737953558553) (lf 1908841) (lf 133051108442136)) (node (lf 157232310509590) (lf 113812943986823) (lf 134706483716307) (lf 133052584837166)) (node (lf 8486322024707362447522) (lf 53331750412365) (lf 3490079) (lf 16643981413)) (node (lf 62125695688721) (lf 66526426882073) (lf 3162467) (lf 62125695688721))) (node (node (lf 7674638247921714299016) (lf 136902151184567) (lf 136904835670185) (lf 1335326)) (node (lf 53328528777241) (lf 7047159881) (lf 16712114389) (lf 117660629778496)) (node (lf 11879653513) (lf 114912858284177) (lf 3277107) (lf 11879653513)) (node (lf 132503030833297) (lf 14832787659) (lf 3506545) (lf 132503030833297)))) (node (node (node (lf 10134560903) (lf 7852236853) (lf 1859683) (lf 9663963152)) (node (lf 30238650327047) (lf 35738222010417) (lf 16175194319) (lf 12886237248)) (node (lf 1384611) (lf 6241755211) (lf 1999084) (lf 15369617486)) (node (lf 15906218155) (lf 7852499029) (lf 3293509) (lf 15906218155))) (node (node (lf 92919001391241) (lf 101717107859607) (lf 1612345848116297766) (lf 10200793112)) (node (lf 101715631349911) (lf 1876169) (lf 132507057660081) (lf 16644333688)) (node (lf 88859811120682653817520134) (lf 1504246261309063182) (lf 3547567) (lf 15435874400)) (node (lf 131403384971407) (lf 999917878962176198) (lf 3424599) (lf 131403384971407))) (node (node (lf 43433863667727) (lf 66524279136281) (lf 66528037642281) (lf 12214255644)) (node (lf 1318945) (lf 127008023109831) (lf 134156727894226) (lf 113261912113206)) (node (lf 3288670247) (lf 62128917192783) (lf 3260709) (lf 133056342933606)) (node (lf 62126769446929) (lf 136903762043093) (lf 3457383) (lf 62126769446929))) (node (node (lf 3422724115) (lf 106115288703129) (lf 7315742819) (lf 548894)) (node (lf 53330676293657) (lf 14564270279) (lf 1693419988130267224) (lf 126456722931776)) (node (lf 15637749897) (lf 1080978823360118984) (lf 3424567) (lf 15637749897)) (node (lf 132504104607889) (lf 1728715) (lf 3309941) (lf 132504104607889))))) (node (node (node (node (lf 9518817198302440800262) (lf 12282405043) (lf 1567303803253391388) (lf 3449251)) (node (lf 46731190542357) (lf 136902151184537) (lf 7181459499) (lf 1875998)) (node (lf 12886220944) (lf 15638143177) (lf 136905641238713) (lf 13825065027)) (node (lf 11745468587) (lf 63227757748243) (lf 3350935) (lf 11745468587))) (node (node (lf 13355835527) (lf 16443187381) (lf 827491) (lf 9664225296)) (node (lf 118207768879239) (lf 12953518256) (lf 1080995317645164718) (lf 786467)) (node (lf 1876137) (lf 14832738507) (lf 1949918) (lf 136353267253326)) (node (lf 1433647) (lf 16443449557) (lf 3342663) (lf 1433647))) (node (node (lf 13691388045) (lf 101167352037526) (lf 131407143526567) (lf 113259898847256)) (node (lf 7969714099905612644488) (lf 56630687899719) (lf 1085497268139327664) (lf 117659421818926)) (node (lf 127005875314855) (lf 8781650092566125297862) (lf 3424537) (lf 15436914790)) (node (lf 1071952929991475342) (lf 1777753) (lf 3318163) (lf 1071952929991475342))) (node (node (lf 113261375783055) (lf 66524816023577) (lf 132506789404841) (lf 786460)) (node (lf 18144022437905) (lf 963883583378350214) (lf 66528306159701) (lf 126456051843126)) (node (lf 7046897705) (lf 62128917192777) (lf 3326247) (lf 133057014022256)) (node (lf 97318524493969) (lf 136903762026649) (lf 3342697) (lf 97318524493969)))) (node (node (node (lf 1006706695) (lf 1482805) (lf 1827023) (lf 3187075)) (node (lf 17044108140563) (lf 9150418326558640242840) (lf 62129722712109) (lf 16241279006)) (node (lf 811043) (lf 1663051) (lf 136905574121656) (lf 868419)) (node (lf 7315234859) (lf 16309199059) (lf 3506497) (lf 7315234859))) (node (node (lf 7305658333200028598407) (lf 31339772698647) (lf 1908965) (lf 9664503824)) (node (lf 117657945956486) (lf 581699) (lf 1657386792527921200) (lf 868387)) (node (lf 1026919682631073954) (lf 15906513101) (lf 3285391) (lf 126458199326806)) (node (lf 1360113478899384334) (lf 16443416725) (lf 3457359) (lf 1360113478899384334))) (node (node (lf 43432789811215) (lf 31339772813337) (lf 1044962122311188646) (lf 126454038577176)) (node (lf 7969822190145161560200) (lf 98531217785703672605851654) (lf 7852679219) (lf 126455514972206)) (node (lf 127005338427527) (lf 8781650092566125265038) (lf 3408159) (lf 16108003440)) (node (lf 35737416622121) (lf 66526963769431) (lf 3490145) (lf 35737416622121))) (node (node (lf 82209907429036952849072136) (lf 136901614297269) (lf 136905372803273) (lf 16241279004)) (node (lf 53328528793617) (lf 5436416071) (lf 136905641320629) (lf 136351656640566)) (node (lf 11342766217) (lf 132505178595533) (lf 3506479) (lf 11342766217)) (node (lf 132503030849681) (lf 1117012018828214424) (lf 3441009) (lf 132503030849681)))) (node (node (node (lf 4764917767) (lf 4094107701) (lf 1585320401323032608) (lf 83572547584016)) (node (lf 30238650327059) (lf 35738221977629) (lf 15906480301) (lf 12214255651)) (node (lf 1859747) (lf 13893214411) (lf 942187) (lf 117661569302606)) (node (lf 7315234829) (lf 7852433491) (lf 3195205) (lf 7315234829))) (node (node (lf 92918464454791) (lf 1396146124410372118) (lf 57731273482311) (lf 133050571571216)) (node (lf 48929945346057) (lf 11953940565911115726914) (lf 132507192107185) (lf 16241279011)) (node (lf 56628540203047) (lf 1695823) (lf 3449251) (lf 136353804124246)) (node (lf 131403519221931) (lf 1540279456911376406) (lf 3162451) (lf 131403519221931))) (node (node (lf 43433863536651) (lf 66524816023607) (lf 66528037642343) (lf 136349643374616)) (node (lf 157232310509582) (lf 127008023060679) (lf 134706483716275) (lf 136351119769646)) (node (lf 8486285992611741450374) (lf 62127843434573) (lf 3522847) (lf 16644874360)) (node (lf 62126769446957) (lf 66526963769429) (lf 3309923) (lf 62126769446957))) (node (node (lf 7674638256168252850316) (lf 101717107875993) (lf 8855486620552901755048) (lf 11677319198)) (node (lf 53328528777233) (lf 5973286921) (lf 16712114357) (lf 12885688384)) (node (lf 15637815465) (lf 132505178595473) (lf 3309875) (lf 15637815465)) (node (lf 106114751733905) (lf 1810643) (lf 3539313) (lf 106114751733905)))) (node (node (node (lf 11208302727) (lf 7852171285) (lf 106994141352965631956762658) (lf 10939924496)) (node (lf 47830836371463) (lf 1441187618913452064) (lf 16175194287) (lf 13825064995)) (node (lf 1417379) (lf 6241787981) (lf 1999068) (lf 126457662455886)) (node (lf 11879686285) (lf 7852433429) (lf 3342661) (lf 11879686285))) (node (node (lf 110511187435657) (lf 100617327796375) (lf 1612345848116068390) (lf 10939990040)) (node (lf 119307817394327) (lf 1745101) (lf 1085498367919587536) (lf 100067235512366)) (node (lf 100617059377319) (lf 1504246261309030414) (lf 3383707) (lf 868448)) (node (lf 792729753094504590) (lf 8191327264458147414166) (lf 3473751) (lf 792729753094504590))) (node (node (lf 96216999387271) (lf 35737953542169) (lf 108807456308923179341512744) (lf 12885426204)) (node (lf 18144022470681) (lf 118211393151111) (lf 134156727894194) (lf 117659958689846)) (node (lf 3825541159) (lf 53331750412305) (lf 3309861) (lf 136354877866086)) (node (lf 106114751783085) (lf 119311441764505) (lf 3506535) (lf 106114751783085))) (node (node (lf 3422740499) (lf 136902151184565) (lf 7315742795) (lf 13825064990)) (node (lf 53330676293649) (lf 15638012103) (lf 1693419988130267192) (lf 12885770304)) (node (lf 8560118009301034123400) (lf 941365585509941392) (lf 3473719) (lf 8560118009301034123400)) (node (lf 8855234388183685070992) (lf 122060556353738) (lf 3342709) (lf 8855234388183685070992))))) (node (node (node (node (lf 1335431) (lf 16308936883) (lf 1810645) (lf 3473785)) (node (lf 14228324501) (lf 136901614182553) (lf 7181262891) (lf 15435874334)) (node (lf 319523) (lf 14564270217) (lf 136905641107641) (lf 14362001475)) (node (lf 95669055742114) (lf 12470512450370236071954) (lf 3375425) (lf 95669055742114))) (node (node (lf 11208417415) (lf 16443154581) (lf 860261) (lf 113259361976336)) (node (lf 118209782161559) (lf 12953518240) (lf 1974385) (lf 1335392)) (node (lf 1482925) (lf 15906480331) (lf 3162371) (lf 14362083414)) (node (lf 26941189316623) (lf 14564368533) (lf 3342667) (lf 26941189316623))) (node (node (lf 13691617421) (lf 100617260679318) (lf 1071984270166999238) (lf 117657945423896)) (node (lf 7969822190145161576596) (lf 56630687948871) (lf 1990771) (lf 11677728814)) (node (lf 127004935774343) (lf 8191291231262545068174) (lf 3490073) (lf 868453)) (node (lf 1450033) (lf 53332287348821) (lf 3375457) (lf 1450033))) (node (node (lf 1187857) (lf 94300641405253634983526424) (lf 136904835915977) (lf 15435874332)) (node (lf 35736342749209) (lf 1035941177416278150) (lf 66528306159669) (lf 12214681654)) (node (lf 7046766601) (lf 53331750363153) (lf 3359023) (lf 136355548954736)) (node (lf 132503030849705) (lf 136903761928345) (lf 3391851) (lf 132503030849705)))) (node (node (node (lf 1543577607) (lf 3825639475) (lf 14967038159) (lf 3219847)) (node (lf 30238650343447) (lf 9150449853405299277976) (lf 16175177933) (lf 16643981342)) (node (lf 1368227) (lf 58829174317131) (lf 136905573990584) (lf 16107044931)) (node (lf 4094042157) (lf 16309215443) (lf 3522881) (lf 4094042157))) (node (node (lf 1122313) (lf 1396146674501828646) (lf 1941733) (lf 126453501706256)) (node (lf 117659959230615) (lf 614467) (lf 13577312604388730732592) (lf 1335402)) (node (lf 1368103) (lf 15906611405) (lf 3293443) (lf 14362165334)) (node (lf 1360112928808026126) (lf 1761367) (lf 3490127) (lf 1360112928808026126))) (node (node (lf 43433863553039) (lf 66524279136309) (lf 1071984270166769830) (lf 10201415704)) (node (lf 51131384569877) (lf 118211393167559) (lf 64329148424243) (lf 11677810734)) (node (lf 127005875298439) (lf 8781650092016033906830) (lf 3440927) (lf 16241279077)) (node (lf 35737416622097) (lf 53332287348761) (lf 3514795) (lf 35737416622097))) (node (node (lf 6493974569610265067656) (lf 106115288719529) (lf 136905372803241) (lf 16643981340)) (node (lf 53330676293663) (lf 7047028807) (lf 16443662549) (lf 12885450816)) (node (lf 15637749927) (lf 114912858316945) (lf 3522863) (lf 15637749927)) (node (lf 106114751766673) (lf 14967087315) (lf 3457393) (lf 106114751766673)))) (node (node (node (lf 4765048839) (lf 7852204085) (lf 1585320401054597152) (lf 9663905808)) (node (lf 47830836371475) (lf 35738221912093) (lf 1080994217999302828) (lf 12215148598)) (node (lf 434217) (lf 13826097355) (lf 16443613405) (lf 13825212494)) (node (lf 11879686315) (lf 6241853525) (lf 3227973) (lf 11879686315))) (node (node (lf 110510650499207) (lf 101717107957927) (lf 57731273252903) (lf 136349106503696)) (node (lf 84628054252200188107210772) (lf 1679561) (lf 132507057856721) (lf 16241680498)) (node (lf 56628003266567) (lf 44535523139655) (lf 3482023) (lf 827488)) (node (lf 131403519221927) (lf 1540278906820018198) (lf 3277139) (lf 131403519221927))) (node (node (lf 25840603750407) (lf 31339772715033) (lf 62129454243913) (lf 245788)) (node (lf 1288047087694561294) (lf 118210990497927) (lf 134706483585203) (lf 105565330604086)) (node (lf 8486322021408760414342) (lf 53331750412361) (lf 3178789) (lf 15435907174)) (node (lf 35737416572945) (lf 66526963769417) (lf 3359079) (lf 35737416572945))) (node (node (lf 7674638256168252850312) (lf 136901614297257) (lf 9150634525732254580904) (lf 12214255646)) (node (lf 53330676293661) (lf 7047028745) (lf 9150688575524852891828) (lf 12885729344)) (node (lf 12416524425) (lf 132505178579089) (lf 3326259) (lf 12416524425)) (node (lf 132504104607913) (lf 1810635) (lf 3195253) (lf 132504104607913)))) (node (node (node (lf 13355786375) (lf 12416622771) (lf 106994141370980030466244642) (lf 95667175669776)) (node (lf 47832447049751) (lf 1441187618913386528) (lf 16040911055) (lf 13825761358)) (node (lf 1482915) (lf 7315628109) (lf 1933532) (lf 13825294414)) (node (lf 15906250925) (lf 14564368595) (lf 3162439) (lf 15906250925))) (node (node (lf 110512261177481) (lf 828762948696850582) (lf 1612345298024710182) (lf 95667712540696)) (node (lf 101715631349897) (lf 125358554317000) (lf 1085498367919587504) (lf 105564793733166)) (node (lf 96218610196615) (lf 1504245711217672206) (lf 3326217) (lf 16107044960)) (node (lf 1071953480082866342) (lf 999917878962176150) (lf 3490135) (lf 1071953480082866342))) (node (node (lf 113809185431687) (lf 66524816023605) (lf 108807751456828358694338600) (lf 548892)) (node (lf 18144022470673) (lf 127007486173319) (lf 134156727763122) (lf 12214599734)) (node (lf 3288670217) (lf 62127843434513) (lf 3326245) (lf 16107044970)) (node (lf 97318524526737) (lf 136903762043081) (lf 3539303) (lf 97318524526737))) (node (node (lf 5570224147) (lf 136901614280857) (lf 7315742763) (lf 14362001438)) (node (lf 106113677861009) (lf 14564335817) (lf 1693419988130136120) (lf 131954281152576)) (node (lf 1400875) (lf 1080978823360118928) (lf 3506487) (lf 1400875)) (node (lf 1466419) (lf 1810525) (lf 3252619) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b1a3b5c38f0775 0x1afa3b6c62b03a6 0x188a3b7c1d303b6 0x1dbe3b7861f03a2) (w 0xafa3b8c35b0671 0xbe41a5477385fe 0x12c0d54775869e 0x175e30985d68eef)) (q (w 0x161c3bcc6130a95 0x1d0a3bec0d30ef7 0x161a3bfc73b08aa 0x14ec2c747818c26) (w 0x16323c1c2a10b1f 0x1e162a982a10a72 0x16243c3c6050c05 0x1e2e15084fd0f13))) (q (q (w 0x12cc30186050bd9 0x1e3617f83ec8bdb 0x155427f853b0c15 0x1e461f082be8f1f) (w 0x18023c9c6130acd 0x18142e447958ef2 0x1e5e20b86038c06 0x3bc20b479989fe)) (q (w 0x1e7622a84fa8f37 0x35c3cfc7790b8d 0x1e8e30986008f43 0x10e43d2c5d70c01) (w 0x18623d3c4550f3a 0x15723d4c68b06d2 0xad408c859b0b8a 0x176e29b85da8f57)))) (q (q (q (w 0x15e22b3c7810acd 0x5bc23c47818f46 0x1eb61c783fc8f47 0xd343d7c3230ee5) (w 0x1ece30985ea8f63 0xdbe1b78373057d 0x15523dac60309fd 0x173c2a145558a76)) (q (w 0x1ede09a81a88a87 0x152e29e854b01a9 0x76c1b485ed0f39 0x52412245ed88aa) (w 0x82414947b98146 0x1ef60e882a08f77 0x1efe2b585f10aa1 0xd3a3e0c0a50781))) (q (q (w 0x3ac31547b18f62 0x44c00447c381de 0x15c630685708f8b 0xf023e3c255045d) (w 0x3523e4c2f905fe 0x23c06b47cb8f7e 0x66c28d47cd81d2 0x1f460a584488f9f)) (q (w 0x35a3e9c4eb09bd 0x1f5614f877b8ef6 0x223ebc27b0259 0x173c2e647d98d46) (w 0x10543eec58d0fb7 0x16b62f885ac8fbf 0x16ba3f0c1f70555 0x1f8e2b685af8b9e))))) (q (q (q (q (w 0x105229ac5350af5 0x1a6c004457b8f3e 0x1a9e35380088d37 0x1f9628f819f0551) (w 0x1e423ebc2810fad 0x14dc2b543dd87ba 0x1e462c581ad0ad7 0x10bc3f3c4310a35)) (q (w 0x1bc425186be8fd3 0xafc35480088fd7 0x1fb630985788d53 0x161a3f7c78909fd) (w 0x1fce11987f18fda 0x8cc3fac5390afd 0x10c428c47f78aa6 0x18142dd47f9885e))) (q (q (w 0xed43fdc54f0b77 0x16e630985b88ffb 0x14d42a747ff8c02 0x12cc29d85f49003) (w 0x154c3fa82349007 0x1a5e34b80088feb 0xaa229dc53b0add 0x95439a480583ba)) (q (w 0xafa403c6f30dba 0xf3437648098812 0x171a405c6df0dba 0x14e42a9480d8b72) (w 0x1bd412a87428a73 0x183c2ac45538dbe 0x3422c1c1190b06 0x14b42b940d18ffa)))) (q (q (q (w 0x4b2296c55b0406 0xad22adc72b0d46 0x44c14945738b26 0x1fa43eb46a38222) (w 0x14cc2af46a38d46 0x13ac28745338232 0xa940cb82928abf 0x203e21884dc8faf)) (q (w 0x1e4c2e348118856 0x43c08982469027 0x205e2518524902b 0x137240cc1eb0549) (w 0x184c2d4481b89d6 0xcf440ec5c70c27 0x2086275850a903f 0xcf4411c5ad0aa1))) (q (q (w 0x209e24784c0904b 0x20a60a08465089d 0xaa2415c5db0b79 0x1284227482d83e2) (w 0x1e1406b482f8296 0x99e2c182668f0b 0x222c1c6930011 0xeac0444693902a)) (q (w 0x1a7e34f8008902b 0x35a110c2210111 0x552418c1ad0f7e 0xc0423b4155821e) (w 0xa4a419c4c1097e 0x10c42864835840a 0xc142614837885a 0x14dc2f7483985fe)))))) (q (q (q (q (q (w 0x1b141e686d49077 0x20fe16f834c907b 0x210609081270519 0xa2a421c1cf0541) (w 0xef2422c121024e 0xe2415f484787ba 0x5fc0ff82929093 0x106630184189097)) (q (w 0x156a426c3510699 0x1834293484f82e2 0x464002855710a3 0x60e0c0818310a7) (w 0x13fa42ac45309f9 0x95437e485787b2 0x149c00248598ec6 0x15e411845278a52))) (q (q (w 0x15ac0d445298a7a 0x8cc3c085008a7b 0x94c12a86548af3 0x54e087815290b7) (w 0x13fa42ec371057d 0x96c42b485f84b6 0x10661ec841910af 0x1f1a430c135087d)) (q (w 0x95415048638fe2 0x219e22a850090cb 0x162a2d4c7b30b51 0xa8429bc5ef0a6e) (w 0x1ece271851c8bdf 0x2022434c2550cf1 0x21ae1fe8809880e 0x8c2436c3a509ed)))) (q (q (q (w 0x21c614e886f8fe2 0x1eca439c2230a39 0x5a40e0487587fe 0x179e30885e690ef) (w 0xa92308c3a10721 0xdc41a6487984de 0x12ee25d849690f7 0x12f243ec48b0a3d)) (q (w 0xea428f487f88c6 0x16d630685b49103 0x1bfa441c4e309fd 0x73c31948858986) (w 0x221e0d281d10da2 0x1762444c25b0e05 0xac1e145d98c0a 0xe8c15f488b804e))) (q (q (w 0x8c0158346911b 0x13040ba8476911f 0xc1c15f4477897a 0xb741e14891874a) (w 0x2256090828e9127 0xa2244bc3d309fd 0x138c27e4899843e 0x15be401856e9137)) (q (w 0x91c121816b02a9 0x18f631e80089007 0xad400288510b25 0x214626f87228b27) (w 0x2244ec4a10841 0x5c4146411b8236 0x137244fc2a9054e 0x82412348a18836))))) (q (q (q (q (w 0x2296229850c9147 0x1082453c1350e59 0xfc15f44218856 0xda420b403f824a) (w 0x22ae2e785f29153 0x1f02456c38f077d 0xf3c20947c187ba 0x142c0bc850e915f)) (q (w 0xf0c17d83be9163 0x8c43f882a09167 0x22de0258620916b 0x14b408c48b98d7a) (w 0x22ee10984cd0a5b 0x22f606987fb0765 0x104a0cac1950f55 0x24406948bf8f3e))) (q (q (w 0x230e10484e09183 0x231618082f9089d 0x35a18bc31707f9 0x13da463c2311002) (w 0xa72464c22309ae 0x207420848cb8fde 0x233e23084c2919b 0x20361da880d082d)) (q (w 0x71c468c4530985 0x234e13282a10a02 0x105a46ac2230525 0x236606a88d78f3e) (w 0x140246dc04d06ba 0x1e5e22a83d90f2e 0x230404883cf0ff9 0x103c16d83c291bb)))) (q (q (q (w 0x128c43b81c491bf 0x173645585cc90ef 0x115e22b83650955 0x22ae20b881d0671) (w 0x8c2470c82301ad 0x239606988e39002 0x12aa473c8d701a5 0x1ff406948e986b6)) (q (w 0x119422447fd813e 0xd5c20b48eb828a 0x23be071865891db 0x912478c271054d) (w 0xad2479c14304ea 0x23bc069459d8b3a 0x23de25b850a91eb 0x23e604980fb1019))) (q (q (w 0x16022dfc5cf0b7d 0x20f436345818b22 0xeec01483be91f7 0xd2c012834491fb) (w 0x12ac2e6841091ff 0xd601a80729203 0x1442481c1f70549 0xb9c1dd4905878a)) (q (w 0x1e7c06a490791fa 0x24261ad84b08f3f 0x904121802702a9 0x243604f80d29217) (w 0x13a42cd85c50bf5 0x115421c490f856a 0x244e0b882449223 0x144248ac26f0481))))))) (q (q (q (q (q (q (w 0x245e234844902d6 0xb922cbc5970569 0x246622384490056 0x1e8e22387a308a1) (w 0x146248dc4610a15 0x5bc23a491d89d6 0x166e2cd82b4923f 0x1052490c0ef0ce9)) (q (w 0x207c20b481d903a 0x233646687709247 0x1462492c09f0461 0xd6c4664927880e) (w 0x24a61638770919b 0xec2495c4610979 0x13406a492d8ffe 0x24c612982a0925f))) (q (q (w 0x24ce12180270481 0x2096026882501a9 0x542210c1150841 0x10c427b4151821e) (w 0x108e08a842289ef 0x61a089c1130415 0x43c0ab41878222 0x82e217849682af)) (q (w 0x11e223ac42d08e9 0x10c44484479885a 0x21b6218886c892f 0x2322448c1151139) (w 0x109c22e489d8862 0x13a621484e888bb 0x117a189c2af0625 0x42c101445f884e)))) (q (q (q (w 0xe1e15883868407 0x4e209dc1070275 0xab41664139820e 0xb2e15682ca859b) (w 0x107a20ec10d0839 0x103c449410d821a 0x12ee21784ba883f 0x22ea449c0a311e5)) (q (w 0x4240c148bb8852 0x23261e788f88307 0x12297c52f0009 0x14ac00245318a62) (w 0x14ae2ab8118800b 0x4622abc5590231 0x165415a41198aba 0xad62cc82b48ab3))) (q (q (w 0x15022a2c6050a89 0x173c2a345418be2 0x15262c885488a8f 0x167a2aec60d0ba5) (w 0x18342b045918c1a 0x165630785f68ac3 0x155a002c60f0009 0x183c2ac45578c1e)) (q (w 0x165e2ff85968ab3 0x168a15ac5e90569 0x171429745998b8a 0x166e2e2859a8a5f) (w 0x159229fc5850a7d 0x16142bb45658b0a 0x14c62c285308aef 0x22087c10f0011))))) (q (q (q (q (w 0x454004411f823e 0x4460888008822b 0x2208ec11d0011 0x1aac00445858ce6) (w 0x168e35b80088b3f 0x222e2c6b30011 0x1abc00445cf8d76 0x2630e80088ba7)) (q (w 0x1072003c0070259 0xacc086412d8566 0x4b6212812c821b 0x108a086c4250219) (w 0x10ac448441d8856 0x10961d0889c8847 0x22ea25dc32d0975 0x3b446d410b8216))) (q (q (w 0x17c607488dc8bd3 0x17de1e883c90b35 0x13f22ffc92d0f39 0x740aa429b8536) (w 0x183601182468c0b 0x1302307c0070f89 0x163c14f461d865e 0xa7c29b84b08ce7)) (q (w 0x17de2fb81188d57 0x35223bc48f08ed 0x1ace19f86af9046 0x12c235bc4990a49) (w 0x1e2428046bb9076 0x71c22987898542 0x160a411c4c1097a 0x4bc2274891800e)))) (q (q (q (w 0x1abc19d489d88a6 0x2282357c04d06be 0x53c2c148a183fe 0x160a45dc2090482) (w 0x126425e48db8152 0x23ce0b4824091bb 0xeca47cc0911179 0x8c087492d8126)) (q (w 0x24de3d984fe926b 0x24ee2dc89398c02 0x24f62ab85e108b9 0x24fe163804d01a1) (w 0x234a4a0c8fd0b05 0x153c3bc87870b0e 0x2516279851c9287 0x12ca4a3c4f30a31))) (q (q (w 0xf0a4a4c2a10a6e 0x23c431f494b804a 0x23c607780e90d7e 0x1172448c6cb1121) (w 0x118c223494d82ca 0xaa24a7c2d50932 0x1afc30f895183f6 0x254e06d80fb01f2)) (q (w 0x2242478c0db11e1 0x12fa4aac28104f6 0x3224abc4c10602 0x71c1504959844e) (w 0x140410b84e892b7 0x13bc1c584da842f 0x85e10b84fa92bb 0xce24afc4f109b9)))))) (q (q (q (q (q (w 0xe1a18dc31d0636 0x1fe1d883b500fe 0x253627d894d09fd 0x1afa4b0c5590bc2) (w 0x36c07b8963854e 0x165c2e1840492cb 0xb8405283c2880b 0xce402183128b2f)) (q (w 0xca40384043867a 0x1afc4aa863e8b87 0x255607b80f312ca 0x2506205838f1281) (w 0x104a4b2c5330bc9 0x20224b3c29d0fba 0x53c123496985aa 0x1b4c28a86ce92d7))) (q (q (w 0x25be486867492db 0x25c622882fd0891 0xc5c4b9c3270a3d 0x1554069497587fa) (w 0x182c4bcc08b12ef 0x9240a784ff1146 0x137c27188bb0b06 0x22ee33a820911e2)) (q (w 0xd4c1c987b312c1 0x22f4473841306ae 0x1de407187870b8e 0x27c47a86590a9e) (w 0x1b0436488bb0d7a 0x20f44b686750866 0x23c625386d50d8a 0x1af404f88ef11cd)))) (q (q (q (w 0x20f44b686751176 0x1b441ad86d50d8a 0x8244b548bb91e2 0x22f4045809f0d7a) (w 0x160c32c867501c6 0x22ec41e86c50706 0x1ed420848bb92da 0x9041ad82490f6b)) (q (w 0x137c22286d109c6 0x149410488c30d6e 0x38c45f890c91df 0x1b5447786bd0cea) (w 0xffc4b6883d0d8a 0x22ec1f888bb0cb2 0x230a45dc8bb07ea 0x1ff435e48bf8842))) (q (q (w 0x196433a80e3117e 0x25b445d86cd058e 0x164a45fc6c5107a 0xc6c200835700a6) (w 0x25c209841701aa 0x19d400588f501c6 0x1b0436485830cb2 0x16b42e085550d22)) (q (w 0xec42dd85c90b7a 0x22fc36682c70706 0xc6e36288bb107a 0xf022c9c2e10781) (w 0xe3c4ba48bb85ae 0xc6c205833512da 0x23c62bd80d2917f 0x23d62c081ff0461))))) (q (q (q (q (w 0x82435e825b0461 0x2374210496183fe 0x258426f84e10a2e 0x254c20985d10b02) (w 0xbfc182808b0c7e 0xffc1dd83c307c2 0x10843e284e091bb 0x25ae1c782d705aa)) (q (w 0x25ac1dd83c511b9 0x102c36a86cb1012 0x23bc35e48dd871e 0x138c3ce84190d9a) (w 0x16043c3896109be 0x18fc2e885c901e6 0xf141f0808b0822 0xd6c1ff83bb0786))) (q (q (w 0xf8416b858287c3 0x237436888090cb2 0x102c45f896d071e 0xc6e18d86d50d96) (w 0xf86278820709b9 0x90220cc391062d 0x14cc2fe48bf8412 0x23be029885291bb)) (q (w 0xa9218dc31b0d8d 0xac0a8496184e6 0x25d6247851892d7 0x25ae224896b088d) (w 0x255407b87e50d7d 0xe1404b83b692ab 0x25ee23682be870b 0xf6e1ef83db057d)))) (q (q (q (w 0x164a4bec467088d 0xbec48c45938152 0xf9415f497f888e 0xa1415543e587ce) (w 0xe8c19587729303 0x260e1c883fc8ee7 0x261627a826d0a19 0x14924c3c4f50a39)) (q (w 0x44c14949898816 0x2636048880c9317 0x14c42d3498f81d2 0xcf4021805300b2) (w 0x1442021c2c7070a 0x24c35e405384ee 0x16613b82870c7e 0x10521c2c4950a3d))) (q (q (w 0x1adc21045318b9a 0x264e04780d29323 0x2656197832707f9 0xf6c4ca84091239) (w 0x24024cbc38f0816 0x1b4448e835b0916 0x114c18284611012 0xafa4ccc3c50d96)) (q (w 0x27c33a499b8656 0x82435e8231133b 0x22424cfc24903fe 0xafc48e8987092a) (w 0x19d24d0c6cb1012 0x26841f3863f0122 0xe0c1cf83b300b2 0x16042dc899f09be)))))))) (q (q (q (q (q (q (q (w 0x13ac1e285d10b8e 0x16636589970d8a 0x12440fc827f1121 0x254c25e84c30c7e) (w 0xd74368861f0932 0x1044209835106b6 0x1b1c4cc850d00b2 0xc6c4b684eb078a)) (q (w 0x22461ff851c80b3 0xc6c4b684eb00b2 0x123c3b886d080b3 0x202415f8483123a) (w 0x143422983050872 0x16042d685db133e 0xe7c1d885c10b7a 0xb1c26d84dd0706))) (q (q (w 0x1b1402c86cd0842 0xf1427586cf132e 0x1b1c18d896d0d96 0x2404245851a80b3) (w 0x12ac07b85309203 0x1afc28d848b0cb2 0x24041e7863f050a 0x1b1c1ad89410d8a)) (q (w 0x13ac28584530a1e 0x14c618d896d00b2 0x2472480c4910a35 0xe3440482bf091e) (w 0x1184236842109b6 0x142c36585310da2 0xc6c4b6805909d6 0xc6c4b684eb1122)))) (q (q (q (w 0xc6e104890a80b3 0x111a298c17508e9 0x19d24a9c49f05b6 0xc544c1499981d2) (w 0x268e1d082be9343 0x24b24d2c05f0b05 0x251415f492d879e 0x268615e89a0928b)) (q (w 0x1b0c4d3c49f0a49 0x145c28549a980b2 0x20244a382be9357 0xa400f80c8928f) (w 0x173425842e985d2 0xec400a82cc935b 0x180c20940158766 0x26be24d85248c07))) (q (q (w 0x26c60ea81d90a65 0x27c06b49b38542 0x26de13982a6936b 0x10844dcc38f09b5) (w 0x13ac02c86c3134e 0x1af24ddc96d0daa 0xe0c1d98209133a 0x10844cec4db09ba)) (q (w 0x13ac2e385b91352 0xc96192888c937b 0xfce27583f30a39 0x16044cf892112c5) (w 0xd1c16083b10b82 0x13741c189a507e6 0x187c4d4842109b6 0x104406d835106d2))))) (q (q (q (q (w 0x26ec36289bd0826 0x16436186d509d6 0xfce368896d0d8e 0x1a8a4b1c3510821) (w 0x187c15382a903de 0x24841b4863f0d7e 0x104c20880db1332 0x1e7430487db0823)) (q (w 0xe3c21084db09c6 0x2672490c6cd0da2 0x16e43c3879d09c6 0x10444ccc5c70b92) (w 0x1b3449086c50842 0x25b436383f31352 0xfd428e43f38da2 0x26a421084db0823))) (q (q (w 0x24864b686d509d6 0x248427c89411079 0x25b436383f3078a 0x21761b6885c87e7) (w 0xfca490c7830ba1 0xfce02c86c3135e 0x17ea4cec4ef0a39 0x10341f9499f8b36)) (q (w 0x105a1f9c0590d86 0x26be25589a98b9a 0x21324ddc3cd082d 0x103c292484d8582) (w 0x111c18287a2937b 0x26fe247851e8f47 0x270623482870a21 0x25f624f82d112f9)))) (q (q (q (w 0x14924e1c40d134d 0x16436189c5881a 0x2726090820a938f 0x239a4e5c2bd0415) (w 0x19d41a689cd86a2 0x237c04585830042 0x215a4e7c49f05b6 0x19d435e80d30f2a)) (q (w 0xb3c1e1808b11b6 0x257426d83ed09c6 0xf7431f89cf0842 0x265c1fe86d5062a) (w 0x1b2c4a0838f078a 0x25b41f983ff0d8e 0xb3e02c86c3081a 0x18fe02c89c30d85))) (q (q (w 0x22a4365c5cd0965 0x13ac28e48db86d2 0x1af241ec83d1283 0xd1a4b7c8c312de) (w 0x17fc4d282c107f6 0x187c2aa896f0706 0x105c454860b06a2 0x13ac36a89990f3a)) (q (w 0x126c368851d09c6 0x1b3441e89c70842 0x103416786c50c7e 0x1b1c02c86c312da) (w 0x255202cc3f307fe 0xffc02c865901b6 0x8ca02cc6c707e6 0x13d428742cf8126)))))) (q (q (q (q (q (w 0x17fe3b9850a87e7 0x146a30fc08f118d 0x26b4454463f833e 0x9c087465986d2) (w 0x70c0a684208d9b 0x255616e83c0907b 0x10524b6c2650dd9 0xfec1a7496f8ba2)) (q (w 0x26962b381aa9333 0x462413c377104d 0x1a5a4d6c1c9039a 0xe7c26d49c7800e) (w 0x1740e149cf874a 0x21dc0ab81c493a3 0x275601581c493a7 0x70a068c09101a1))) (q (q (w 0x237427449d783da 0x85e4cf821691bb 0xaaa4cfc6e3138d 0xa9a4e3c1f50502) (w 0x7bc15449d984f6 0x74422a878893b7 0x14043d2843c8f13 0x27763c3879c8f4b)) (q (w 0xafa4efc05f0d2d 0x17ec27449e185a2 0x3d432b49e38426 0x279e111811293cb) (w 0x1144229812f0af1 0x78441949e9888e 0x15bc0d649eb8242 0x1fce3f982a08adf)))) (q (q (q (w 0x1382173c2fb05cd 0x88c27049ed871e 0x214a4f7c38f09b6 0x52c12249f18316) (w 0x44408781c493e7 0x1fce12987f293eb 0x111c228816f02a1 0x107c1cf83c082a3)) (q (w 0x127c41f439f85ba 0x27de182844e907f 0x8d24fcc7810461 0xb5415f49fb8a6a) (w 0x4dc099885285ab 0x10b44a98744826f 0x88c28d47458856 0x24c60e8893092a7))) (q (q (w 0xa922b3c5670351 0xbf41e049fd83e2 0x1fb411749ff860a 0x941734a018b0e) (w 0x1142173c3c3077e 0x1e72501c023004a 0x108426e4a0589c6 0x282609a873a940f)) (q (w 0x21ee24d82d310f5 0x27da468c35111a1 0x12f2168c49f05a2 0x282e24d89f788da) (w 0x2836027805b0c31 0x283433e804b0c4d 0x283e163833c941b 0x1b7a4d7c35b135d))))) (q (q (q (q (w 0x27c4184a099412 0x284e04f83b29423 0x1bd433c80ed0c45 0x285e0478784942b) (w 0x231a50cc1710a19 0xd6c19d4a1b813e 0xd6c0e886f0943b 0x195a50fc4ab095a)) (q (w 0x16c33c4a2181ee 0x7a43804a238de2 0x1c2d14a258c6a 0xffc28f4a278ea2) (w 0x7740034a298916 0x7743074a2b83c6 0x43c0df4a2d83c6 0xc5a517c0070222))) (q (q (w 0x128c18b4a31892a 0x24d40df4a338a46 0x28d60c289358382 0x28de34280070b09) (w 0x147c28d83a909ed 0x1be4003869a9473 0x52405182469477 0x28fe1e686f4947b)) (q (w 0xb92301c60309fd 0xb1c3794a4192e2 0x5ac0df4a438df6 0xb042284a4582e2) (w 0x220644084f6948f 0x61c197849d0415 0x29263e7851d0a36 0x27aa525c4250821)))) (q (q (q (w 0xa4a4f5c491093a 0xda43904a4d843e 0x108c26e4a4f86ba 0x294e250852494a3) (w 0x1e5e07c83690f2d 0x1a52ac149048d 0x147a52bc27d0506 0x12642104a598336)) (q (w 0x2976275863e94b7 0x66c52fc4eb0a35 0x298e16386da94c3 0x147428d832f0415) (w 0xa9c533c22514cb 0xefc47e80aa94d3 0x280c0a681c294d7 0x29be09f89d094db))) (q (q (w 0x79409f805d0379 0x8401381c294e3 0x1f1453ac52314e7 0x266a53bc2450482) (w 0xc1448f43a98752 0xe0248fc50d0a1e 0x1e621bfc37f056e 0xd6c20a4381879a)) (q (w 0x29e622a84ac9337 0x7e451b4a7b83a2 0x21f42584a7d83e6 0x105c2e5883b10fb) (w 0x21fe24c887e94ff 0xea628d83a90a3d 0x2a062308499097d 0xb1c346876b0cfd))))))) (q (q (q (q (q (q (w 0x171c309833d0a2a 0x1a243438a0d082a 0x148c24e84990cea 0x195c07a867d12ae) (w 0x1a22541c6810c32 0x184c0d5833b090e 0x10542e885c70a76 0x71c0f08675141a)) (q (w 0xffc32b80f51506 0xbfc1a884910a3e 0xdc433e868105f2 0x12441d483790c32) (w 0x13d428d4a838d0a 0x2a1e0c38a4c950b 0x2a26261849d0a1a 0x2a24545c46d1011))) (q (q (w 0x2a264c384f50d0a 0x17fa546c5150d19 0x2a3e34284b7896e 0x19e407d89210825) (w 0xf94124827d0c76 0x1a14285850d078a 0x12e434083ff09ea 0xcbc5478a89038e)) (q (w 0x248627a8987150a 0x1a24544c4eb1519 0xb3a548c8b1151f 0x174433f81350b02) (w 0x104c1ed86750d0e 0x3ec247849d0932 0x18ec33b84c50986 0xa1c13b81710cf2)))) (q (q (q (w 0xffc23782490506 0x1a143b983c50d02 0xb3c544850c859f 0xb3e2378a910d12) (w 0xa9233ac5150d11 0x19d43464a898506 0xb3c547851c8ceb 0x142a167c921146e)) (q (w 0x202428e492189ea 0x2a461bc82be951f 0x11e2549c1c70f05 0x14262848179060a) (w 0x6b2234c4690891 0xadc23c47e38fc6 0x2a0e54184c0952b 0xd1e1a385230691))) (q (q (w 0xf141e685110d1d 0x2a5e24d84c28693 0x190254cc2730481 0x144254dc6ed07a6) (w 0xf4c3244a9d84e6 0xf3c3a14a9f879a 0x191a54fca9f0caa 0x18ea550c72707b2)) (q (w 0x2a8439a4aa387b2 0xf3c38a4a9f953e 0xc240394aa18c8a 0xeec17e8906954b) (w 0x1cf41e7864e8777 0x194c1e78740954f 0x2aae0ee82a49553 0x2ab60ba816f0385))))) (q (q (q (q (w 0x174a4c9c0dd1325 0x1a0252bc74914ae 0x1f0e3e1861901fa 0x1b6a43ec3ff10f9) (w 0x1b6a557c6e906b6 0xaf41f54ab180b6 0x67c25d4ab3856e 0x1dae205876a8977)) (q (w 0x2852495c4991255 0x13bc49347c38f86 0x20a624c8828924f 0x282a266c4cd13c5) (w 0x103c1cf49e386e2 0x27ae09489ea873f 0x263a505c0a914a9 0x128c4e9498f879e))) (q (q (w 0x28560938a6893a7 0x20f248fc837123d 0x101c4ce483d8846 0x4de0838136933b) (w 0xa9252ac19b0415 0x844a54a699082 0x2ad60f482a89297 0x198255bc2690549)) (q (w 0x28ba55cc61706ba 0xb1c21e4abb956e 0x10b421784be957b 0x2b060108244957f) (w 0x247a561c4eb0a19 0x25c423c491f89d6 0xd6c3404ac58892 0x25964b2845e958f)))) (q (q (q (w 0x2b26315835f0e2d 0x2b2e3ad84550ed1 0x173a566ca2b13e9 0x1142567c755000e) (w 0x12445414a419482 0x2b461d083be9507 0x20d2199c333008d 0x2b560938ad3830e)) (q (w 0x240243cc1f710f1 0x124428f4ad789c6 0x2b6e1e6868095b3 0x220624888811201) (w 0x113256ec19b0525 0x5a445f4adf88a6 0x1140d1431b8636 0x6f411b829295c3))) (q (q (w 0x10ac003811495c7 0x2b96102860e8857 0x2b9e31a835f0e45 0x2ba641a81b10549) (w 0xa0c575c1e30549 0x2bbe54d86dc95db 0x23f2578c45509f9 0x16fc1db48fd871e)) (q (w 0x7bc0fa8ae495e7 0x22fc013824295eb 0x2b941214af78412 0x137257cc0270286) (w 0x49c5334afb844a 0xf0c17d888c94cf 0x127c18b488d877e 0x28e44e584f695fb)))))) (q (q (q (q (q (w 0xb8422749cb94ca 0x82a57fc4210846 0x28c0644b01932a 0x2b060118ac09607) (w 0x2c1618082ff0a21 0x28e2583c1490389 0x1862584c9cb033e 0x5145204b0b83a6)) (q (w 0x2c3e163867c961b 0x96c1e980930af1 0x66c25081868af3 0x102c20682e49623) (w 0x192c003863c9627 0x29b62918a6c8c97 0x58c17a83c70f55 0x1e6c20a83210322))) (q (q (w 0x1ac036829f0542 0x1de42a085870b8e 0x1c2e941638aa2 0x4f412241918e92) (w 0x1c08842f584ea 0x1c6c003869e8643 0x1c7409a86da8a83 0x2c5e1d484c0962b)) (q (w 0x2c6628a84130e81 0xa9428d84b90a19 0x289c28a81909637 0x13ac58fc4f5163b) (w 0xa940f889031636 0x2c6e16385f09207 0x2c76307881b1639 0xa0c248842b085e)))) (q (q (q (w 0x295a590c90304fa 0x1f1440d8a270a2a 0x240c13e82830856 0x295c3f3800694af) (w 0x2c84481828304fa 0x4041bc88088fcf 0x13144168129050a 0x2c84481851b0a0a)) (q (w 0x191a3f3c7e703e2 0x147a52bc09f011e 0x1a9a3f3cb210fce 0x24436e4b21800e) (w 0x18aa52bca570c82 0x2c82072c0e501d2 0x4d44184b218e72 0x1bb409a875c9647))) (q (q (w 0xdd61ba8a96964b 0x2c9e17e83050ed5 0x2ca617c82ff0ed5 0x2cae4cd805b0f41) (w 0x8ca596c05b067d 0x1044f84b2f813e 0x29ea020c1ad0352 0x10ea2f7c1d10bde)) (q (w 0x138c45044c98992 0x176427e87c70876 0xa7a450c7870a6a 0x39c14e49f183a2) (w 0x2be41224b3184a6 0x2cd605281109667 0x2cde12086cd0485 0x20c259cc223044a))))) (q (q (q (q (w 0x12c3c24b3b80b6 0x27c3934b3d839e 0x17f259fc40b0d02 0x10b428545778aee) (w 0x1dbc37f4b418862 0x8dc0df476f910e 0xa1c2a048878526 0x82426f4b4384fe)) (q (w 0x94c4378930968b 0x2d1e21181869263 0x1d244ac1271129 0x70a5a4c1a1033e) (w 0x12c33f4b4b827e 0x2d3e4d885fc969b 0x2d460ef81e50ab5 0x9121ebc3d711d9))) (q (q (w 0x2d4e0a788ed8146 0x6a40d580110275 0x4e00981388023 0x425aac08b1145) (w 0x20fa008c52b0ac2 0x1e7c20a4b5780be 0x29065018a4096b3 0x23fa5adc05b01a9)) (q (w 0x11842864b5d90ba 0x11a60a0846896bf 0x2d860f381e10ab5 0x70a5b1c2810ab5) (w 0x12742924b658092 0x2da609781be96cf 0x1052293c09b0a4d 0x1f6c514c4b11452)))) (q (q (q (w 0x2dae2c5858d1076 0x297c28e832f07c9 0x1c9a5b6c4eb0a1e 0xf542ce4b6f86d2) (w 0x2dc64ab880887ab 0x14425b9c5610a55 0x123c2378b7587ca 0x10241f24b77850e)) (q (w 0x2dee07b872696f3 0x2c5a5bec2250a39 0x15544974b1792ae 0x2e0611680d696ff) (w 0x8ba1bac1fb06e9 0x149a5c1c2590262 0x9f41534527812a 0x2e1e279885c970b))) (q (q (w 0x231624c88c510fd 0x6b25c4c5f909d1 0x1442974b8b838e 0x295c33f4b8d80ae) (w 0x2e463df81aa971f 0x1304261849312f5 0xdde1bb8a908927 0x7cc2ad44938926)) (q (w 0x29cc3ec497b83f2 0x90453987c49523 0x146a0a5c14b13e6 0xc1429849f3844a) (w 0x322298c55f1586 0xe642744b938116 0x130a1ccc4fd0a02 0x29925cac46306f2))))))))) (q (q (q (q (q (q (q (q (w 0x13c42ad4b9789ea 0x119c1f385109733 0x184428c4b9b84f2 0x115414d8a78973b) (w 0x2e7e12a829c8537 0x1c925d0c2550cb5 0x73c4324ba3881a 0x2e963d0841690cb)) (q (w 0x29da5d3c55501a9 0x43c1234ba98292 0x1c925d5cae5000e 0x104c20a83cd06ba) (w 0x15fc29c890c975b 0x26d402d8ba2975f 0x35c3df81ae9747 0xf5c1ab881e8f7f))) (q (q (w 0x12c418481f8586 0xab415883b69763 0x69c0e180589767 0x69e0e38049025e) (w 0x75e12881d70541 0x2ed604f88e31219 0x21825dbc04b0fa9 0xec0644bb9858e)) (q (w 0xf2c1ab880c9777 0xcc58143578586 0x2ef603081c49607 0x18da5dbc1cf176d) (w 0x2eb42098bbf879a 0x19bc55c89ba975b 0x189c1ad86329573 0xf343b34a4f949e)))) (q (q (q (w 0x2f0620a841306d2 0xfaa0d3c1a71369 0x143c28683a3060a 0x6140ef81c08a1b) (w 0x2a965828aa49787 0x1902558cab10ced 0x190a4b6c85b12da 0x18ea444c85b1112)) (q (w 0x2f161d78a570126 0x2445e3c05b01ad 0x79409e81c29793 0x4f448981c29797) (w 0x13d413f850e9227 0xa1c2af8112979b 0x2d045e6860f179a 0xec14380c89683))) (q (q (w 0x2f460888292979f 0x104a29bc5370959 0x1e1c3ed84ff10ea 0x46243ac5890b1a) (w 0xa7c131825f052e 0x183a5e9c1d10f7a 0x1a5eac1f303f2 0x69c1504bd79126)) (q (w 0x69e291858f0aaa 0x2f6613a826b1755 0x90a5edcb390a35 0x20244a04bd997b2) (w 0x2db62178b6c97bb 0x26d25efc3f10a39 0x2f8e5098be18ff6 0x44a5f2c4eb17bd))))) (q (q (q (q (w 0x13d40894be7824e 0x2fae5f38a6517d3 0x123c24883e51681 0x2d062178be517d6) (w 0x2fae38f85150e45 0x2d045428a5f0225 0x2fb60c382929683 0x2fbe3af85150ec9)) (q (w 0x2d045f8cadd17d9 0x2fce1f8851e9683 0x148c23781f9097d 0x2d065a08bf297eb) (w 0x2fde38085150df9 0x2fe63a085150e79 0x29fe0e8835b14fd 0xf2c1e384030f55))) (q (q (w 0x266c1258251052e 0x1f6c3de829f082e 0x12c42fa85f30b1e 0xb3c34581d106b6) (w 0x19ec338848b15ba 0x2ddc5fa4bfb8d06 0x2ff61f88ad897eb 0x2de64c38b791799)) (q (w 0x2ffe31b82550c41 0xe0c26884e310a1 0x17043058a1309fe 0x8cc11881a703fe) (w 0x27c12a83cd175e 0x69e33e86db0e4a 0x13463768ba30d1d 0xd6c35dc6bb0aa1)))) (q (q (q (w 0x21463b384d103a2 0x1ba448682550f1d 0x1ecc1e68a7f0d16 0x2dac3de478f87e2) (w 0x21425d1c1d106b6 0x5f23c7c48b0f1e 0x2c9401d81f908ca 0x8d45678249025e)) (q (w 0x1bb40ff82070462 0x14d428a876917da 0x1d8c268809f0a9e 0x124402c86ed0d1e) (w 0xafc23884c28077 0x44c3cc84ef06a2 0x235451b84e314fa 0xfc41488bb50a3a))) (q (q (w 0x9540ff83cd0a46 0x234420b417d97da 0x1e1c2e384fb03f2 0x153c3bc84e3000e) (w 0x35428e869711aa 0x19dc29183f10522 0x2fb40be867700b6 0xec0bec3cd00b2)) (q (w 0x69c3c78491091e 0xee5f98059085e 0x45c22e44d181b6 0x253426584e9042e) (w 0xad42ac85f90bc2 0xe4c163835b06a6 0x284c1da84170826 0x1de43c385bb0b8e)))))) (q (q (q (q (q (w 0x26d440f83cd0a9e 0x288c38186d7013e 0x1bdc37786790de2 0x45e02c80db09a2) (w 0x7fc268cbf117e5 0x154c02d809f118e 0x45c34087170dbe 0x103406d8b41020a)) (q (w 0x2db45f5411780b2 0x2b945f645f984f2 0x21465fa8bfd103f 0x154441d8a1f17dd) (w 0x2dd2468c05b01aa 0x1eec33a88d108a6 0x9e441b819b092a 0x74448448d18916))) (q (q (w 0x25345eb85c4929b 0x3544c385511076 0x16c13c883707e2 0x25345d385f4943f) (w 0x122c50f4a7d80b6 0x287c5b68674943f 0x17e4428827911a2 0x16413c883701b6)) (q (w 0x21461048bee8bf3 0x1c468c10f0481 0x17e62fc8bf2943f 0x1bf43dd85150e01) (w 0x28c5994b418336 0x1a6c5b6c279106e 0x17e62fc8bf31682 0x1a9c2888ac11549)))) (q (q (q (w 0x67c1f883e5128a 0x9e441b81a1092a 0x2d061048bf8954b 0x2fca5b6cb6d0d4d) (w 0x4142fc8b6d154a 0x1ca2fcc40d022e 0xdec3e280331582 0x67c3dd84f70572)) (q (w 0x2b6456e81a1092a 0x147c28e81270336 0x183c57c811a86f7 0x2a961218245040a) (w 0x2be62d185150ba5 0x28c5b6c1151186 0xfc41fc837b154a 0x14543a4437b8fd2))) (q (q (w 0x1d6c28a87568e93 0x414206837a954b 0x1c725bac1170bf2 0x1bc439287210bde) (w 0x2e8c1c0870297af 0x1cea1c0cbef06b6 0x1bd43a1873f0bde 0x10745628bd70702)) (q (w 0x66c56e87bb046e 0x147c56c84e30916 0x1fa45d583f10a3a 0x9ac1c0c2490a46) (w 0x2dd405d82750bdf 0x36c02c81170bf2 0x17344cd40bb881a 0xeb40444117929a))))) (q (q (q (q (w 0x17e61d682208b9b 0x255c260832b06f9 0x266c3ee87bc86fb 0x210c5c081ac8fbb) (w 0x73c2c7853b0aaa 0x25be1ae896f129b 0x1ce45bb84911641 0x2dde205872696eb)) (q (w 0x156a2a5c54b0b0d 0x1cac5bc8bf517fa 0x8b429d80409703 0x2cac2e880950136) (w 0x1aea020c35b082a 0xffc28f80d50916 0x92c128829f0082 0xd6c02d8ba316d6))) (q (q (w 0x2e04398804183a2 0x1bcc38a86dd0cfe 0x102c38387290d42 0x2b62116cb7701b6) (w 0x148c24881f316e2 0x2dde2a582a096e3 0x12241cc84350259 0x44c2f38787098e)) (q (w 0x354359854d0a9e 0x157429385fd0622 0x2540c1852b0a66 0x2fb40ff88c70136) (w 0xf5204dc05900b6 0x152c14e412d86a6 0x122c397809b052a 0x1ca438386a10dba)))) (q (q (q (w 0x16402d8b770392 0x2c5a04dc55b02b2 0x25ec04d83d58a46 0x1b74020873116e2) (w 0x1cac39487070d42 0x88c5ef409b80b2 0x1cc45b8809b17da 0x1cac39487070082)) (q (w 0x10602c86dd0d42 0x26e20184010b39 0x4b620a812d0825 0x201c33f80410cc5) (w 0x1c9c37987150e6a 0x10d614a829c8083 0x414116840b0081 0x2ec20680db00b2))) (q (q (w 0x12261ff8414845b 0x1cc453e848b17e5 0x1bcc38a867f1702 0x16420680db0e4e) (w 0x149e20581050176 0x14cc2e883d70259 0xa5c5bb8263174e 0xa7a096c05b052a)) (q (w 0x16c096854d8a96 0x82428a8732825b 0x1cba2aec72f17da 0x25ee39985e78a2a) (w 0x2dc42ae4a7d8412 0x4b42aec1d10e62 0x1cac394870701b6 0x16433f86630d42))))))) (q (q (q (q (q (q (w 0x171c1eb809a825b 0x35413187790a66 0x16c14a829716ee 0x15741ebc05b0a9a) (w 0x414331867f025a 0x1c9c37987150e6a 0x1c1c394872b0d42 0x164116840d01b6)) (q (w 0x2f6205dc5270176 0x102c05d412d95ca 0x8b604f8bb68177 0x149e09a87e3141d) (w 0x7443458a83059d 0x259a2aec523038e 0x26a3f1c3cd04aa 0x57413349678a66))) (q (q (w 0xa840d68295052e 0x99e2b6858d053e 0x186e30d862d0f55 0x26c04587a10825) (w 0x98c0978533048a 0x6b414a82970492 0x13ea316c29f0542 0x9123d0c429084e)) (q (w 0x6b4150812f0492 0x15443bc856b0b0e 0x118623085109703 0x26c2cd83c70825) (w 0x14cc08c836306ce 0xa5414b825102c6 0x25345db8b3d0ba2 0x1b6c4da81cf013e)))) (q (q (q (w 0x1c6450686270cc2 0x3bc38a87050d3a 0x3520b1c059081a 0x18b2133c2670a72) (w 0x15443bc856b0b0e 0xf343cd836701aa 0x2cc27c826686c7 0x73c38c869d0456)) (q (w 0x1c92133c0ef00b2 0x2e9c2e8826706c6 0x28343138661039e 0x1c54382869d0e32) (w 0x3bc02c8163081a 0xa4c56e832082c7 0x99c5f3860e84cf 0x1fc459743638fd2))) (q (q (w 0x18b6365841486cf 0x261c28f894106c5 0x1fc61038bec8d97 0x253607783670541) (w 0x10341f8894117d5 0x3bc2068715034e 0x2e8e572890a834f 0x32c06183a70441)) (q (w 0xcc05189330187 0x32c13c85ee8197 0x1c5434f80a31126 0x2ec0b181a7081a) (w 0x18da065c0ef00b2 0x58e07786ed045a 0x1b2a0d3c2551435 0x44c5f8422d87e2))))) (q (q (q (q (w 0x48c1f889410a3e 0x88c307422d845a 0x1e3c56c8bed074f 0x1fe402c851f0a3a) (w 0x3bc5cf81628bdf 0x1d4c35c896682c7 0x5645f681ff034e 0xa5414b85ef0242)) (q (w 0x27c1ab8bb302c6 0x161c2a785bb07e2 0x171c19a8ab9175a 0x16402d80d50ef2) (w 0x202c2f4415981de 0xea0acc1590c42 0x32c0ac833501de 0xf5c4b7403b845a))) (q (q (w 0x198c0208629039e 0x1ca435086dd0e6a 0x3bc116803b0e0e 0x164065805b066a) (w 0x91400e80c28077 0x2db2020c0a31266 0x9e402080c387f2 0x220acc03b0176)) (q (w 0x173c1bd83cd0bd2 0x99a020c3350082 0x9ac28f83810472 0xfc43fc804104ea) (w 0x16419a80ef0176 0x18d428a86308083 0x32c0ac804082c7 0x2b6439840418076)))) (q (q (q (w 0x224c5c0812d03a2 0xfc406a87d90146 0x10402d872b01de 0xee02c80cb0076) (w 0x287a020c46f0a21 0x1f1446840cb8c1e 0x56643a82a0825b 0x6ba116c3a70a39)) (q (w 0x14d42b5822f1096 0x209a1bdc54f0aa2 0x102c01d43818a46 0x5fc4a0898a8077) (w 0xf521d3c1ab07e2 0x71c0e8873f16ea 0xe9e39c8b79074e 0x1cfc1498b71030d))) (q (q (w 0x69c3de862b03fe 0xe9c3a1855310ca 0x15442b5873900b2 0x1b7c4da87790b0e) (w 0x69e02c805b0076 0x18aa1d3cb41166d 0x7440e7873f16e2 0x9d41358b771642)) (q (w 0x1ce40d383a70492 0x1c5c02c805b0076 0x69e01d8727081a 0xec0d380e10cc9) (w 0x103433e403b8816 0xe9e2918a40834f 0x147c07b811317f5 0x2de41f886571282)))))) (q (q (q (q (q (w 0x3dc0ac43d58fd2 0x1a3c1e682550cae 0x5641ea81a682b3 0xcc403841598cfe) (w 0x5660ac867680e3 0x162198c4870675 0x1cb20acc03b02b2 0x53c08e43d5879a)) (q (w 0x17be1048a8c87af 0x1342365cadd17e5 0x13463448a8d0412 0x1ce6210814f0229) (w 0x102c0ac803b09a1 0x69c510817c82b3 0x157454183810d1e 0x1a2c34281c70a46))) (q (q (w 0x19fc0e7861903a2 0x106143804082fb 0xec02c817d02b1 0xe0609a8abc82fb) (w 0x134612a83cd0a01 0x2a0c34485ef17d9 0x7440e385230d16 0xec02c815902fa)) (q (w 0xd7429341598816 0x19ba0bec619141a 0x954392455d9742 0xffc53f45ef8db6) (w 0x10ac58e478f8fba 0x130419980788fbb 0x21d600385c4904f 0x1eaa4b3c0f70cc1)))) (q (q (q (w 0x1eae358874b0e1e 0xafa0b6c16d0c09 0xec340460592ae 0x11bc561403b82b2) (w 0xe0c579857e82b3 0x13ac0ff84db046a 0x38c5f0496f9036 0x1c0c1e6865d076a)) (q (w 0x288c04f8a4312de 0x102c20686f30de2 0x1bf421085150e02 0x1afc37d81350cf2) (w 0x287e20586f292df 0xec36b896f0de9 0x13040f9862292df 0x2886291835106ba))) (q (q (w 0x1c0427583f909b5 0x28ea520c03b0a2a 0x2de45af8bfd050e 0x27c06c46f98df2) (w 0x23a2521c40b0de6 0x11f416081af113a 0x16b450e833d090e 0x290c2a8883b0ad6)) (q (w 0x13ac37c86ff06b6 0x1bd42918a41083a 0x1bf44b786790dae 0xec35f8a230de2) (w 0x4bc5c58076890f 0x5442288a03003a 0xd441ae86230a46 0x171c1da84170582))))) (q (q (q (q (w 0x15443bc85bb0ad6 0x197407189b50a9e 0x27c35f8a230de2 0x1bcc1e686d70cf2) (w 0x1be637a87030816 0xe1c22e80811705 0x156410b85b70bc2 0xd6c1a98401056a)) (q (w 0x171c1d984170826 0x1de43c385350b76 0x38c1ab89b50a9e 0x1be420e84c70cba) (w 0x102c379809f079a 0x1bdc05d84870e06 0x19e436b86f50dde 0x288c378896f0866))) (q (q (w 0x8d205dc03b0d7e 0x2ea1a9c29303fe 0x4bc52340bb881a 0x1c041fc88c286af) (w 0x1bf405d84210a2a 0x38c32e44878076 0x2ec5a9869a8d7f 0x1b2a243c03b090e)) (q (w 0x9ac51d8bf70412 0xec05d848704ea 0x1bfc2488a208077 0x65c19040bb86b6) (w 0x19f45078686890f 0x29945f48bec8d97 0x49c0cb898a8df3 0xec3f382a50df2)))) (q (q (q (w 0x19fc0be86868df3 0x7dc307417d8cee 0x2fb411187e91396 0xfc428f851d033e) (w 0x1be601d86f9054a 0xa0413d83631471 0xd8e01d86f9050a 0x1be63af87e70ec5)) (q (w 0x22760ba81690891 0x185e07180ed0c2d 0x149a4b7c12714c9 0x1d5c318872f009e) (w 0x1a8c1f887e49407 0x183c5f64a21854e 0x290e0fb81f11483 0x2b62523c1f10fe2))) (q (q (w 0xa94351849106fa 0xdf63f48523148e 0x280e3738a030e3d 0x184c198c3310355) (w 0x29fe2e885c70a76 0x2cec592813507a9 0xf1440580c90116 0x28340be8a7f082e)) (q (w 0x284438a43d59406 0xf5436d81a7162a 0x7f42fc81730816 0x283406d8bed14ca) (w 0x14c40e38a4f00b2 0x288407f837d054a 0x2fca1eac03b06c6 0xa941ea8a03833e)))))))) (q (q (q (q (q (q (q (w 0x135444e43d58076 0x148c5f68a6503fa 0xdf415283d51406 0xec1b18a2101fe) (w 0x1fa41338bf287ab 0x354365867e84cf 0x17442e385550c26 0x2276585868a8d97)) (q (w 0x35450d88a706f5 0x19f444e817c86f7 0x1b2c20b880b06f6 0x2834205826703fe) (w 0x204c0d7417d949e 0x68c1ff817f082a 0x35444e437b8a3e 0x1b2e29d8555035a))) (q (q (w 0x182c25584fd0ecd 0xdec24586cb0bea 0x11e409782b7008a 0x13544b58ac508a6) (w 0x5f41338bdf09c6 0xa0413d82a30d46 0x293c1ea8249050a 0x36c07f8a0d06fa)) (q (w 0xd8c02c85231442 0x3fc15440458076 0x1fa4523837d02fb 0xdf6510803a86f7) (w 0x15442b585ad0661 0x2b243b68b3f01ae 0x1c5c1b1837b0e7e 0x1a0406d86df0e7a)))) (q (q (q (w 0xdf407f8a0d008a 0x7f2022c0590076 0x147a198c123024e 0x18621b1c7db0912) (w 0x290a1bdc61713ca 0xa943f481f115a6 0xec022837d84e2 0x11e605187c487ab)) (q (w 0x1a2a244c271166e 0x3541ff867d1336 0x67c29c87db0a3e 0x5a40d68ae50ada) (w 0x12241218245025e 0x71c06d80ff141a 0x16415287e9054e 0xf5401d804504e2))) (q (q (w 0xdf61be803a87ab 0x2c8230bc2a50075 0x3fc4e381ef13b2 0x5a45018b208d97) (w 0x1b2c1988489048a 0x9c41ea837d0c2e 0x199201dc03b008a 0x2cec2c2404581be)) (q (w 0x22c097869f0b06 0x37e12182411266 0x299201dc40d0075 0xf56093837d89e2) (w 0x1472244c0bd0489 0x1a7e27a86178a1a 0x1b2e07780e90c85 0x8b63f48ad90459))))) (q (q (q (q (w 0x204e07780fb0c75 0x229e07480e30c71 0x229c31d80f30cad 0xa940fd8100914f) (w 0x1fa4065496b854e 0x21d63a68874938f 0x27665e4835b11ad 0xa940e38af501bd)) (q (w 0x7bc0fa89c70256 0xec15382a50202 0x115432640df834a 0x2fac4ec89af0caa) (w 0x10742458bef158a 0x8dc104851f045a 0x2a7c291826707e2 0x9cc13781a50076))) (q (q (w 0x99a116c0df04d2 0x9a4137822d14fa 0x19d206fc40b01be 0x9bc13482670412) (w 0x12c42458bda845b 0xf6420b85cb1076 0x1a7a4e3c03b0c76 0x28dc4e3868f0816)) (q (w 0x71c56381ef03ea 0xa9c152868b0202 0x8b433e803b12d6 0xec45381a501be) (w 0x115446d40df834a 0x1a7e5e48a1e845b 0x22124e3c5d10aaa 0x2216291835106b6)))) (q (q (q (w 0x147438184eb17ed 0x105420b83ff07b2 0x147205dc0bb138e 0x271e20983ff1672) (w 0x279620b83cf143d 0xec36580bb0c85 0x171c4e340bb834a 0x190c365869f0ef2)) (q (w 0x19e437881a50076 0xfca4e3c40d01be 0xf6438183f384da 0x37c32189c7078a) (w 0x271e0d2803b081a 0x7e4442817b104d 0xd6c1ae86ff0c46 0x28ec4f2852306a2))) (q (q (w 0x1a7c3bc85c7138e 0x190c36581030176 0x103406f86790de2 0xa4a05dc1a50076) (w 0x1fa457280df8642 0x209e2058a9e8d3f 0x3e607680f90c75 0x3e430c80e90c29)) (q (w 0x1f8613787e081f3 0x293a442c08b1655 0x1d924e3c1ef03e2 0xf3c074872313b2) (w 0x13ac286894093cb 0x287e16380d09423 0xa9c15281ef0201 0x220609388809443)))))) (q (q (q (q (q (w 0x108251dc0211145 0x16c50f4a43893e 0x2d1c1ff8a58948f 0xe0c2e388c30826) (w 0x1eec46088f90ef2 0x29661e780e90a4a 0xa4c190826912d5 0x1fa43f3888115ca)) (q (w 0x2fac4ec875e92d7 0xf3c07489e50a2a 0xa6405d8a5912d6 0x2bd40fe49d98166) (w 0x9cc4b08a211216 0x28845d149e58fd2 0xd0c1fe4a7d8fd2 0x104c01783ff00e6))) (q (q (w 0xd442a285c70172 0x2304473854f0ef2 0xaa414981011496 0x2c240d0849514aa) (w 0x9241348a391396 0x3a429289e514fa 0x2cc4b58091079e 0x29640d289d9134e)) (q (w 0x207a017c2990176 0x25ae3f487e71102 0x4024eccb010a3d 0xa9415389e583ea) (w 0xbe059802f04de 0x1d1426c87a30781 0xb6e21988df05b6 0x10823a2c2bd07d9)))) (q (q (q (w 0x2a408a47a3888a 0x1c8c1ae863491bf 0x16c1ad8ba494b3 0x234457a82a494fb) (w 0x1426284844c91a3 0x1244541c3f50a3d 0x8244618293030e 0x2ec0d2852514b6)) (q (w 0x1c0874ab98532 0x2ae443c896a957b 0x18fc532496b834a 0x2ae60d284a48c7f) (w 0xefc1e182fb07d9 0x21b456884f6877f 0x228c0a7810e958f 0x17442aa80d30116))) (q (q (w 0x2c4428f83ff0826 0x1eec14c80bb0a4a 0x2a7c2c985ce95a3 0x2b4452f83c507b2) (w 0x2cc0d284a51622 0xa6405d852501d2 0x66c5414ad18f76 0x10840c38ad39186)) (q (w 0x1eec568849f15bb 0xa6405d81a50a4a 0x223428e4ad192d6 0x25ec585cac715e7) (w 0x66c14982391496 0x272c51c82a5092a 0x5a45724b1d9612 0x1fa41528243048a))))) (q (q (q (q (w 0x1fa446881009673 0x234605489b704e6 0x25ec4688a211671 0x1fa456a8b1d04e6) (w 0x2b440d282990176 0xbe01780b312d6 0x19d41048af717a1 0x1e624b5c02f11a3)) (q (w 0x65c27182a901b6 0x149434787bb1492 0x1a2c4d3867d06b6 0x2b463448a8d0d6e) (w 0x2a34569cad30f75 0xf643448ad10842 0x9cc137868f146e 0xbc4b5824904d2))) (q (q (w 0x7f2017c2990176 0x12244c0496b833e 0x9c42af8531123e 0x247e2338bdc8913) (w 0x12261388ac30912 0x122246dc1d311b5 0x1122244c2711206 0x6aa0a2c14502ea)) (q (w 0x1f5c19047cb8f96 0x1eec18d844512be 0x1fa42928209117e 0x4041534903854a) (w 0x194c28a864e9303 0x147c1ff8b58946f 0x269c4b58a4f141a 0xa6405d81a50d6e)))) (q (q (q (w 0x2a3615380db054a 0x2b463f489fd1745 0x23c400483690b89 0xea258ec08b0146) (w 0x9140aa888f160a 0x14941fb84a5163a 0x25ac28f8a3907fe 0x240c5468ad10662)) (q (w 0x1fa414c80bb034a 0x260415380db054a 0x2f454e8b0882ab 0x48409182a71672) (w 0x26040b488bf02ea 0x556152815503ee 0x7bc0fa8ad50c95 0xa94153815501fe))) (q (q (w 0x194a0aac02f034a 0x2214451488f8a2a 0x269c22283ff0c8a 0x66c21086510a3e) (w 0x14943dd8ad314b6 0x192c32788a7111e 0x554134827104de 0x2ee01782990176)) (q (w 0xbc31d827111a1 0x2a9c397402f8176 0x18dc02787248177 0x6860d0833282ab) (w 0x23f2113c2270b99 0x6943b743338816 0x192e24c88ea8b9b 0x1f423b7c22b1789))))))) (q (q (q (q (q (q (w 0x12645ca47d18942 0x223e2518bbc910b 0x2202468c5231225 0x12840a548eb8fce) (w 0x20ce55f88328297 0x2cf247ec42712c9 0x4a4249490381d6 0x85e3d082168927)) (q (w 0x124a3d0c26915d1 0x103c16d449383e6 0xcee1ae833a85b7 0xc82489c35d141d) (w 0x183c06f49658336 0x25ae0cb818681bf 0x22324c0c269054d 0xe3c4a54a8d87ea))) (q (q (w 0x2a760178bf89297 0x16a625985a9141d 0x1a0255fcb0f0d0d 0x1e544604ad1805e) (w 0x9c454f864909fe 0x61c27187d70492 0x1d0c10487bb1492 0x2b4406d81a50e4e)) (q (w 0x1e560178a9d0a4a 0x20dc54e84891421 0x283a244c79504e6 0x2c2415447958b5a) (w 0x2b462448a119302 0x2b4441687e11641 0x26dc2448981005e 0xd7c50747e18912)))) (q (q (q (w 0x2ba65d9870695a3 0x2c3e39783d30c9d 0x2c76244826f054d 0x1eec15481970d3d) (w 0x122458e8b219302 0x17408044898fc2 0x4760c28ae3023a 0x1f8639683d30c99)) (q (w 0xdec31580450d01 0xdee06e8664808b 0x2c763ac81d30c5d 0x2c2a59cc48900b1) (w 0x259414982391496 0x2c2409082a5092a 0x1fa456a89cb1472 0x1eea59ecb391617))) (q (q (w 0x2cf659e8add95ba 0x21e44408ad50d3d 0x20d256ecb3d15ba 0x40241acb09036a) (w 0xf341164b3d83d2 0x17142cf85cf0012 0x2cf405187d90d4e 0x8fc0f481c701b6)) (q (w 0x2b9458482a30f42 0x1fa456e81e303ba 0x9bc08e869e8547 0xa8c1528ab704e2) (w 0x292c173411d95ba 0x25941498ae30472 0xa9455b826f1472 0x1fa429284a3106a))))) (q (q (q (q (w 0x9c408e8a1084e3 0x27ac55d411d95ba 0x9c643c81eb093a 0x6e40c289150d3d) (w 0x8243dd842112be 0x2b74138811d0a4a 0x23cc485411d8fd2 0x1a0411686188373)) (q (w 0xf3439f422d8d1e 0x22aa138c7670e62 0x14cc2ce82c1061e 0x116427384e5089a) (w 0x1e6411b845308b6 0x924149835b135e 0x23ec36386c30da6 0x1a4436086d10d9e))) (q (q (w 0x6240cd86d50d92 0x272c244848b054a 0x10745858a391612 0xa8e08e89a715aa) (w 0x110c46f84d30785 0x61c5248b3915a6 0x47429282a30f76 0x9bc59042a381b6)) (q (w 0x260415482a71612 0x1adc08e8a530546 0x3b4454411d823a 0x9040d882928547) (w 0xc3e0c2832085cf 0x1e22173cae505cd 0x29c349445b84ca 0x122613a8bba814f)))) (q (q (q (w 0x1d42272c48b0a41 0x159c14f459f8e92 0x1a464d484b28acf 0xe62349c6bf0cf1) (w 0xa74150821b169e 0x128c1a7469f89fa 0xe2e1c584de869f 0xa3a053c0a70c79)) (q (w 0x4b408d811f0166 0x2d5445e40a7814e 0x4544618383021e 0x3dc07786568167) (w 0x11dc15f463d8d26 0x79c09e81be88ef 0xd442624693893a 0x1b1e1c4885c8d7f))) (q (q (w 0xc2a364c5150c69 0xd1201fc471007e 0x29c3ec434590ba 0x16141e680b2814f) (w 0x18f457c811d014e 0x5c418740a7823a 0xe2a059c1c3038a 0xe24483438b89de)) (q (w 0xaf419389828d9f 0x10b421784bc864f 0x1b463b78b8e885b 0x2b123a4c1f10641) (w 0x1daa3b7c10f0236 0x226426e42d585aa 0x1b5a3d0c50f1162 0x2c8c36b48359112)))))) (q (q (q (q (q (w 0x21e633c8a230df6 0xf0601280210781 0x3e432480e50d01 0x1cf407786fc9113) (w 0x1bc407e86269133 0x37433c40fd8e2e 0x18e206ec65d0c86 0x23c3be463981ce)) (q (w 0x15ec497477d9662 0xcac30e48df86ba 0x14e23780528c3b 0x23ce074808f1655) (w 0x18e247dc4a1088d 0xb5c3e0463981c2 0x19940708680920f 0x34a48ac63d0dea))) (q (q (w 0x7b444249818fee 0x19f41ad868a9307 0x22ee05488ba9353 0x22224f5c1f10989) (w 0x1bc2508c0db156a 0x25b4150496792ce 0x27ae24889ea956f 0x18e431d80f10cad)) (q (w 0x4d431040dd81ba 0x5344e840f18c5e 0xb840a684508c73 0x128423449d18942) (w 0x2aee0478bc688d3 0x2b4e374868b0ca2 0x228256ac1c71269 0x28340d548a184aa)))) (q (q (q (w 0x1d6409a86e895bb 0x1fde3fb8bc695c7 0x2c2e02681db0f09 0x162223dc47b14f1) (w 0x23c3fb4a798a8a 0x2b5656a82a09643 0x2c824b3c9670e2d 0x1d5c3278b21826a)) (q (w 0x18fc53447578d12 0x28d43514b3194ca 0x1d2259cc81903d6 0x282c088474983ee) (w 0x2b945268242967b 0x29141224b4f9756 0x2d3e2918b4f027a 0x289a583c021160d))) (q (q (w 0x123c4a24b5382e2 0x70402c4b558ea2 0x2db62df83b496bf 0x1b4652b86d10ced) (w 0xeda52bc05b01a1 0xb1c1db4b718ff6 0x1b6c50d867c96eb 0x286c3724b798e2a)) (q (w 0x19025c0c72d0d0e 0x55a5c1c63b1436 0x12450741578046 0xa0c13e8a2e9717) (w 0x1b74591872c8507 0x2d343144b238cfe 0xa9413e898a969b 0x1344708a0e971f))))) (q (q (q (q (w 0x1d94391875b15ce 0x238634686350e66 0x2e3c13e87e9061d 0x35a5c7c2a51512) (w 0x64c47e4b95809a 0x20c25cfc4b30962 0xd6c3a04ba1825e 0x1340ed87d49747)) (q (w 0x2eae279891a974b 0x117c25684810625 0xcf419f835906aa 0x158409d80010592) (w 0x14cc29585a70bca 0x15ac2d681ab0316 0x15440ae82151076 0x2f2459d87d50f0a))) (q (q (w 0x60e8805b0122 0x168a09dc2610a65 0x12c20aec40d107e 0x171c2f58415063e) (w 0x2a44aa42c986c2 0x40c0374313881e 0x143c23689a286ab 0x16c19e43598a22)) (q (w 0x1b61b4806c881f 0x2d4a22fcb6b0541 0x2e4406b4561832e 0x600087648b4f) (w 0x85413081930021 0x163c29d82a1053e 0x1ef453c80b68023 0x67c24c88ce8327)))) (q (q (q (w 0x59447e45e59256 0x23604680d282cb 0x19b2268c45309a1 0x233e3a0868d01c6) (w 0x225a4aac55501ad 0x9942a787870f66 0x153c3c389369347 0x29e659a83c2926f)) (q (w 0x243a5a9c02f0e81 0x11641cd821d06c2 0x140427f84170826 0x16242c687870fb6) (w 0x64e13287bd0326 0xe845d184e50961 0x233c02d8ba70bea 0xd6c491421d83a2))) (q (q (w 0x13a42bb820286c3 0x15de24d898888b3 0x243e1d283a30a39 0x2cba491c3d90825) (w 0x14925b5c54f0a6a 0x74c3bb4b918076 0xf345e687688eef 0x2eb63a083c51552)) (q (w 0x239c5d6840b0e65 0x1d4457282929767 0x29dc0f288e0976f 0x4f45228693161a) (w 0x2d3c5db808b160e 0x103420e85230ea2 0x1d0433680e30816 0x280c49a46938d1a)))))))))) (q (q (q (q (q (w 0x2df2349c5230d26 0x280e120856107e2 0x51404587c311c1 0x23440f381e503c6) (w 0x6cc0d88a0315ca 0x61420e85230ea2 0x6c6205840d0d26 0x2aa452c82c71319)) (q (w 0x1743ad865301f2 0x4440e18a6d1126 0x148c3a88ae5027a 0x1d043468723030a) (w 0x91c01085a281f3 0x168a468c5230386 0x6c407c88d10292 0x1074206840b0e66))) (q (q (w 0xaa438040f98d26 0x207a0d8c0db01de 0x12443ad841d0c96 0x29f40688765058e) (w 0x194c55486cb0122 0x1d0401d805b005e 0x102c39187330d1a 0x3e43698751081a)) (q (w 0x183630688028d27 0x2d1421182250165 0x43a365caf71186 0x225a401c2450292) (w 0x9dc12147ff8ffe 0x23461fb8346903f 0x148c2378a190985 0x1061f2804091c3)))) (q (q (q (w 0x27d24c6c2cf0d1d 0x29344c54a03800e 0x11bc0b88a969433 0x9fe13f851294b3) (w 0x162289c96d1069 0x224062483591f6 0xeee1dd850a91f7 0x1414185496d9236)) (q (w 0x2b96247831694db 0x1aca4d5c9ab0989 0x245a586c3fd061a 0x11bc4108499083a) (w 0x210c1b1858c922f 0x1c5c07e81e10d86 0x124c54083510c4e 0x1bc42a084910bca))) (q (q (w 0x13d448b84991756 0x3f623082491236 0x1c247897d0d51 0x21742f2892b0856) (w 0x245c21884f501fa 0x2c7a07ec91b1756 0x1444285849114b2 0xd8e24d8821097a)) (q (w 0x126c21684910fb9 0x1492230c36308de 0x126c230851f07e2 0x118427a8a8e88c3) (w 0x126c216836308da 0x10b64f1894686c7 0x10b2230c431170d 0x1fe4230836d11ee))))) (q (q (w 0x1fa41b8880886db 0x14621b1c36306da 0x124438d850b1516 0xdb602983f30a82) (w 0x10b624e81e11469 0x2faa230c5051215 0xdb61b1836d09d6 0x13ac3d089011685)) (w 0x2fac1b1836d0abe 0x3f607e83630842 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1483635283841909197551379741575901480321641568110853218329),(2,14499438098204019736582),(3,1026919682631073927),(4,9664774160),(8,4828259715543542787479122960686501842062147609),(9,10847144907794660253719),(10,846849518089030855946956030024),(23,106115153797167),(26,62870636635062723996123271),(29,14966702233),(31,4888595568657767060404891605606545),(32,9187564041575570153625),(33,3813882065300745560857892824355396323750723615),(34,1179681),(41,1121528812863414441),(44,1425454),(54,673473537104535523494402834440),(56,66800826302568819349110920),(63,103375628089503363965288518),(70,1288047087694585875),(77,123314123386407213708361757),(83,9150584960291521372257),(89,71939498815632946306007182),(93,117657945587801),(97,14966775942),(101,8412544060560386654376),(104,26599578080260235488075790),(110,12886147105),(111,125356406571176),(114,79167052046361),(120,8486322008206566809616),(124,1089993717652512882),(126,1121528812863488078),(133,526949196901974034),(134,194621209395299),(135,1368198),(136,1400966),(137,133053122248883),(138,1859718),(139,279807093454708262015361998880),(140,14905419600110310195234),(141,1384582),(142,136354341593271),(143,1482886),(150,12349530246),(155,2089335797133173826439968242941962),(156,10847144907794660253702),(157,1012665177679264893948108488729),(162,8781690634856765464745),(165,1040432681274704047),(168,71939609680754869359984774),(169,1035927981531660455),(170,9150512881256066572303),(171,1035927981128999055),(172,1121529914052772009),(174,8929264577552447553650),(177,16241524752),(178,297137347494716231541116469282),(182,126455515504777),(190,106114684493969),(193,2170465435547780508135207559380998),(195,11678351531),(200,98967590600810),(201,1349350272047792569611518550783156927389179926),(202,18112759891526742782501742838389424141),(208,1941645),(211,14965915678),(216,8929016827888512802847),(220,8486331036855090684078),(235,11806208971389213605905),(257,1378164161628233746),(261,131957301805228),(267,7626485626920758319577906935300162),(270,40213609530032740301756699763498410015),(272,14228545685),(275,2007189),(278,614061784984482822801965973534),(307,122607627550888),(312,1117024663345430617),(319,9187577554574280925337),(321,616566079062971041391935086764),(333,7627097171416228316220263823319101),(337,12987016787981636984849),(346,14794739153262386675778),(356,15200626076826045120544),(357,12027664488512367419398),(358,12027736546106405347334),(359,136905372303390),(360,1040450824827379878),(362,73450766964290252902662348),(365,5030639293109037827459080837816470),(371,68915560944109038406566056),(372,569517707961641409315949715604),(378,824254950418882710),(391,1026919682832425128),(393,972895730905047175),(395,999920077649854668),(397,8966153548904489427118),(400,1026919682631098536),(402,1026942225639629000),(403,8929291606847666176205),(408,1080963428250927248),(409,133605160050823),(413,12322861933837510909966),(418,596759038434535576228230414534),(419,936862535504150670),(420,8560117965864955469854),(423,8191286724913870004366),(425,1396209346664513558),(426,58034933280043013632000136),(427,1071983720074371111),(428,75264524628593670587252920),(432,34155733468823776454246414),(433,136905372664015),(435,11843201539279130247199),(439,1026937277300465809),(442,1085495067438227601),(443,1085492868750647441),(445,52778772979737),(446,133606770385068),(447,131955422773392),(448,108202698242195238399959087),(450,14765629613),(451,1522279351851835410),(453,133605092925618),(460,113652751966364216383176756),(463,968391031765778567),(467,69823805015486530030190735),(468,129757674610888),(477,616567892525618061064776859854),(479,74961592138866218084008086),(480,999917878961627271),(490,16309420213),(491,127005875347623),(493,1121521666105204940),(494,1026940026482163865),(496,16309305525),(498,1121521666105114777),(505,136903694672053),(514,30226576963107594317611036),(519,12322785372643577421855),(520,1999059),(524,73148203431963372105089228),(526,1982691),(527,968389382498336903),(528,1884387),(529,16040878255),(530,136355885244595),(533,124806650757288),(534,16174669997),(538,11806208971939774726173),(555,13577312604388663763017),(556,4317051569788533760018),(557,299615645461891771488432029721),(558,13282160193960348811304),(559,34155733432787281914495008),(560,616568194867789439816921628840),(564,1121523315976298665),(570,1080992019110232232),(571,614091106047866530116337795272),(572,100617327681687),(573,111225640025577310462435376),(579,1026919682966642856),(580,65288746528713412862705809),(587,134704738697353),(603,75264635367616454013460689),(605,15906513073),(612,13208395741161340067878),(614,222109201236019),(616,113647623771502378138214455),(626,16376365165),(628,1675403390463148084),(635,1117027414004367540),(644,72544072590572630381633702),(646,9187577548526832779416),(649,1116998272919207993),(659,255041945181199821217651351566),(660,1860017436120989718),(661,14315123789751604543522),(662,282280554021248159845097685010),(663,14942159955973048975366),(664,9187573055373639614641),(665,15089887040847405711394),(666,3449143),(667,1445717610041507888),(668,3514655),(669,3547439),(670,1914056233065988134),(671,3350793),(672,927840490828922958),(673,3514641),(674,3449113),(675,3514649),(676,3547417),(677,176473763995662),(678,2398346971950310744078),(681,1116998272918749241),(682,3547423),(683,14499591230488700059682),(684,14499591248083033849922),(685,963869287847886934),(686,1116992767508553756),(687,136905506881720),(688,8929057396574412693618),(690,3350823),(691,19647258394225192691089440),(693,3481903),(695,34155991687194967395319822),(696,3186995),(697,14315123807345938333762),(699,16174997711),(700,4464580488031405129753),(701,1292586425543950368),(704,3547447),(705,11678040110),(706,1097758),(711,3547457),(712,3187015),(713,8523395679932774801543),(714,3219829),(715,8523395679382683197575),(716,3318087),(717,14942313105852063088706),(718,15052993570294320398402),(719,1982693),(721,16241442930),(723,14508844018487257410486286),(724,279805884750227058823260405774),(726,3481935),(727,3514703),(730,3187027),(732,3383639),(733,3449175),(735,3514711),(737,62871706699349633019265160),(738,16107225200),(742,1080969473349263407),(743,16644096120),(745,1097834),(747,3383655),(748,3449191),(749,3481959),(755,14362239062),(756,436897547668414481),(758,299616552525258935523852427281),(759,9150512902143969075257),(760,436896997308620825),(763,20106601897586841678289148997976522786),(764,16443138197),(767,9187577554575086559441),(769,36574286124867380446691360),(770,72846562344935364136370352),(774,8486326530506415587471),(775,1026919683100868776),(776,134706416500947),(777,3383631),(779,1121530461996646552),(781,2920874979824687686025321394798608),(782,1085498366912733360),(783,16926990841650492131713038),(790,34155991763780352531103776),(796,8781690607368437637255),(798,12885696545),(799,16376529073),(805,1085494518957400233),(812,34156139337730741036646417),(825,1950094376806252576),(826,1982494),(840,34155991763778153507848224),(841,1090001416918327410),(843,12214911030),(845,12885999680),(847,511837851423376692210632527136391405256736),(849,106115288629401),(851,1097824),(853,34156139261156903793066016),(855,4169319985712998899729),(857,2914918868503589281806),(859,16175128798),(861,1292595222710714416),(863,1085497268139065425),(867,8892357582454706020559),(868,133050571513872),(869,601707775612869613372161769607),(870,1368215),(871,69521425955105635894411464),(872,117659959230487),(892,106110926061674),(924,15235211431),(930,1117012018358452376),(932,8892357570357997478059),(939,569498361163485841149240139808),(949,133605160050886),(950,783705507583754289),(951,9150666055327894225030),(952,12322934001327489499206),(953,125359158403281),(954,8781650092016033931406),(955,11142342353119804121105),(956,3383583),(957,1445673074652528654),(958,2398346975798601441305),(959,1117019159009239136),(960,3088695),(961,1950094376537817120),(962,19647110820264355939139598),(963,3449209),(964,299615645461891771489036132384),(965,36574286156377732283760672),(966,1117012018828288152),(967,279803768576604373966018437152),(968,1445681871819423758),(969,3383599),(970,15680196381248863199246),(971,36574175471427282584936465),(972,36574286124865180886564896),(973,12986944725439260139551),(974,13872496542763753201752),(975,194065950040078),(977,16040878247),(978,36573843430029008950460454),(979,36574286196931022469922886),(980,1080943081916342302),(981,594245071879327059109264850984),(982,1094496770007425226),(983,1026940026280878283),(984,589328375662890811123247399054),(985,1802357),(986,36574286124867380446887992),(987,11142297321521979711530),(988,828762948495417479),(989,16308953258),(990,11806425149669892284448),(991,14206428078128464511811598),(992,68916963040788673358667911),(993,12886081569),(994,1466502),(995,11437526296992653131814),(996,999917328803635350),(997,1771099123350495289358),(998,10551974489564368805902),(999,16375980203),(1000,1044962122311065775),(1001,136905506832562),(1002,19647258394216945615552526),(1003,106115221569709),(1004,14362394710),(1005,3514721),(1007,1445708812874547232),(1008,8486466127797655748697),(1009,299610809352780439751368302624),(1010,120959232483488),(1011,16712081601),(1012,229),(1013,1076465869292830766),(1014,3383607),(1015,1445722008624758840),(1016,133602810904748),(1017,19647073926779507122053142),(1018,1292563332980850710),(1019,195611453197918226425913270294),(1020,1876188),(1021,2810143),(1022,3247018808627060539423),(1023,12655011433897177579545),(1024,2547999),(1025,101167352111254),(1026,106114617548960),(1027,9150548936445525671993),(1028,15302631624),(1029,1117010367546597430),(1030,29319698144468883111936022),(1031,133606032556210),(1032,16309330098),(1033,83569393803297),(1034,14832533653),(1035,14899863727),(1036,132504104665263),(1037,136905506963634),(1038,1508759207657734176),(1039,1121496924475957398),(1040,136905507012824),(1041,4888650045273050160963861810184224),(1042,2951834874649145237521),(1043,136354408366169),(1044,1085494517078286505),(1045,2941271),(1046,132504104575136),(1047,1044962120432017583),(1048,14508844000472858901004302),(1049,74962293218737005958398120),(1050,1044962122311188526),(1051,16711983288),(1052,1085498366644265136),(1053,3481969),(1054,1022413884181561479),(1055,8523395675534191083655),(1056,1116994424628682904),(1057,11806208971939372072977),(1058,1116998273120780461),(1059,564567761230167837053526679702),(1060,1026938926702100680),(1061,417835),(1062,8781650092012006416455),(1063,7896039728446677811286),(1064,131953677721712),(1065,2028404384168011861222355525255174),(1066,1693481561117065272),(1067,13872496542762679066649),(1068,1116998267818156087),(1069,1116976274834137143),(1070,1085492868750647503),(1071,13872496542762075086873),(1072,13208332681418425950255),(1073,11843354666614263267366),(1074,96718529974000387191210001),(1075,13872496541113814548536),(1076,864757652734271518),(1077,1026942774925672648),(1078,1117027414004408500),(1079,1445686270402904086),(1080,19647258430258388293386262),(1081,14765433011),(1082,1080962878159519856),(1083,932341341543014542),(1084,4665464298171224018782924482805782),(1085,8892330556458223648903),(1086,1657386791521091632),(1087,1085497268072218825),(1088,136355684163757),(1089,1693488158186602552),(1090,1085494517279621265),(1091,8781483445633936646314),(1092,10201727009),(1093,999917328870465671),(1094,68916963067816319242567830),(1095,932341341542989959),(1096,1998941),(1097,100616656593031),(1098,1116998273120706712),(1099,13872496542762007986201),(1100,105560230076447),(1101,1693488158186733624),(1102,1080943078694838302),(1103,9150454355355659141272),(1104,1042418959786412277015595376678),(1105,133602945056918),(1106,136905573728361),(1107,10201341985),(1108,12987016787981636993041),(1109,29319698112943136233275424),(1110,1094496769738989718),(1111,12986944727638752886809),(1112,136905573990569),(1113,999917328870744214),(1114,19647110851799450076315670),(1115,6715263390866586460175),(1116,6715398548333900587023),(1117,8191327264457543311495),(1118,3247018815222586794006),(1119,133603012305062),(1120,1288077324331507737),(1121,133605831098551),(1122,1085497268072161446),(1123,16926990841650492131688462),(1124,29319661219450040407744537),(1125,36574286084320138514333728),(1126,34155733486843123370377286),(1127,16241279009),(1128,995409880751325326),(1129,62480206769723252257225476491819876377),(1130,16443154602),(1131,1292586425275514912),(1132,3579064711049474465806),(1133,34155991763778151293124625),(1134,289712427268365146958739079202),(1135,3579082724898228133905),(1136,9187577559522553233577),(1137,1292563883072307222),(1138,2066283061724913590294),(1139,3579064711049474465814),(1140,13577312604388730871887),(1141,133057081778349),(1142,828762947891437703),(1143,136126074233601554334350604022784301588486),(1144,3579082725447983947798),(1145,279803768724178321057532600345),(1146,1950157048700657686),(1148,3247018815222586794009),(1149,65289816489413132409815176),(1150,297137347494716228791800496162),(1151,8781650092566125297799),(1152,16376537261),(1153,2398328957001978265617),(1154,136904768421977),(1155,68916963040788673559994503),(1156,13577312604388260962352),(1157,8486331036855090659496),(1158,1288077325875019807),(1159,1777877),(1160,13208413754460270772294),(1161,100949106403997718168084494),(1162,1572897),(1164,71939646596776410226475208),(1166,136905507045596),(1167,1121529913516286180),(1168,136904768684213),(1169,12987052816778924392473),(1170,11437373169657520209951),(1171,16309387477),(1172,100949475365906288218857546),(1173,1121528814205984976),(1174,12618009843415447429145),(1175,1288072926284996625),(1176,279794095952431733781381193750),(1177,101167352135815),(1178,130853696299178),(1179,1292654047455281208),(1180,1855604000876593208),(1181,1544855626588028984),(1182,2271889873848535090615370251567138),(1183,255042247670909129261353975825),(1184,16712098012),(1185,5821648315285725622554399351242777),(1186,1121521666306441416),(1188,34155991687204313848217632),(1189,1094496769671291015),(1190,240186664156269352916145717279),(1191,1085494518957662409),(1192,132504104468625),(1193,15839174835),(1194,1950076232918024206),(1195,1085498367919333552),(1196,74054676273597726984421512),(1197,1441249191900151840),(1198,133605831139541),(1199,133605830860978),(1200,136902151168176),(1201,1585381974309830744),(1202,1067478468093370536),(1203,113262583201825),(1204,1040456873080971463),(1205,11879694507),(1206,616567892931446430686386995406),(1207,16376529077),(1208,1071983720075436198),(1209,14765629643),(1210,134156593627341),(1211,238046415151126),(1212,238054401114143),(1213,16242098262),(1214,1121523315976560841),(1215,71939646596776410427867342),(1216,2066283055127843823638),(1217,1085494517279613073),(1218,136904768413877),(1219,16711909557),(1220,1949911),(1221,133053122248874),(1222,132502694854686),(1223,3579060207452397232153),(1224,16175096030),(1225,1288059732078338073),(1226,130307027779789),(1227,1121529913180627159),(1228,8781650094215392706702),(1229,12987016787981905813536),(1230,1990869),(1231,819754099772031030),(1232,8929224051753341280461),(1233,10589421956753596620825),(1234,1445681871819456526),(1235,15503966415),(1236,1080977166776803358),(1237,75264524646610818211381424),(1238,122105197422654854925770786),(1239,34156139369260888915304480),(1240,123616834470152191827386402),(1241,8296297843674519892463142905856032),(1242,10551929453568162258958),(1243,136902151168160),(1244,134156727894231),(1245,12987052816778589241376),(1246,15973671119),(1247,16175038669),(1248,1121523315305160857),(1249,1892559),(1250,1949903),(1251,7600927850414807457873),(1252,131957301805225),(1253,1117025764602445996),(1254,7711175920355106873366),(1255,133605831155925),(1256,1040455773166362759),(1257,69520872399639044158505094),(1258,8781546491630270398599),(1259,8892402596457726746766),(1260,1080985971125272748),(1261,106114483224721),(1262,15532703509397612847192),(1263,932345188155777078),(1264,8523422699330979070151),(1266,869292046204280984),(1267,134706416238771),(1268,4827785482278861670450123736801302),(1269,1085495067505336493),(1270,133605831139506),(1271,133605831139509),(1272,11806425149670160719904),(1273,15839207605),(1274,130853628919942),(1275,9187564047075276095689),(1276,1697887849535651862),(1277,1896045683048497174),(1278,132504104665261),(1279,1049460773398061206),(1280,1445686270402904102),(1281,71939498793112199188775054),(1282,13873054991866326212696),(1283,134156727926962),(1284,1035927976296177703),(1285,968374537145409671),(1286,113259361722383),(1287,12322888959833724805134),(1288,106114617376801),(1289,12617969311018801094687),(1290,131954348826784),(1291,160949132097932079029763121166),(1292,133053323591850),(1293,26296202859679909463449614),(1294,12322934001327489499150),(1295,255042247670909129261354000398),(1296,106115221528728),(1297,927847080649941007),(1298,8929021365024385925136),(1299,1089970077414260850),(1300,111234162421333865173221408),(1301,8412584591307564245127),(1302,8412584591307698479279),(1303,71939498793112749145948328),(1304,8744756611015977320621),(1305,1076481271315136687),(1306,130853696299181),(1307,16241590296),(1308,136355684122804),(1309,1094475325906215047),(1310,824256600088977543),(1311,864757654882017344),(1312,1026919682765324456),(1313,16040878287),(1314,1071958427885191337),(1315,255042247670909137507758366745),(1316,16376520875),(1317,16644726963),(1318,12416622762),(1319,1080977169931051089),(1320,1099011915781652655),(1321,15503966383),(1322,131957301805227),(1323,217903743965704388027491803161),(1325,16175194339),(1326,136905506562221),(1327,16712098028),(1328,136905506529451),(1329,7600878270131204579382),(1330,16376529068),(1331,16107643061),(1332,9150454355355390812312),(1333,8191327264458147283096),(1334,616568194240501072015941640328),(1335,8781442908838773792903),(1336,788223404620783751),(1337,1071953480082710663),(1338,1004399485672153223),(1339,8228076619823022727334),(1340,8191322758108935446681),(1341,111225640025577860217970735),(1342,279803768576604364068803043350),(1343,106691651544554202632413198),(1344,1121528814205984944),(1345,1933523),(1346,16712040629),(1347,101716973699244),(1348,136902151110825),(1350,8412715218239296733334),(1351,16376430792),(1352,8781614046174772387926),(1353,1950155949793017888),(1354,1117024664621260968),(1355,1085495067505451184),(1356,1121502422369714342),(1357,9150404799260976144438),(1358,133053860470831),(1359,136353804386393),(1360,7896134288640320413774),(1361,684613670324084766),(1362,16242229350),(1363,83569997979735),(1364,1089954680358510679),(1365,106115221545133),(1366,1071984816164249742),(1367,8855364996965891448886),(1368,927841582420713487),(1369,119311374590104),(1370,106114617442449),(1371,96723215973969593341706272),(1372,1080995317645164591),(1373,86441110935733452277014553),(1374,1026919682631073959),(1375,1035941169831927838),(1376,101167351849095),(1377,136905507012792),(1378,74962256325246109491724454),(1379,74962440810696296556298390),(1380,927820695659610193),(1381,9150675058121249792105),(1382,71939498851661743459262606),(1383,1116991675178483832),(1384,100949475365900790123339790),(1385,708174244735713846544371671072),(1386,96722847007572817363796000),(1387,16174653557),(1388,16175038637),(1389,66526426882078),(1390,11142761241211866308650),(1391,1040455772025438313),(1392,8707782033883526414480),(1393,8855473083357954695207),(1394,8892398118700247040206),(1395,8929151952371149840465),(1396,188030850195478),(1397,106115221545129),(1398,136902151102633),(1399,9150548930945954291766),(1400,13872496542763753201720),(1401,73752887711707320083382422),(1402,8412584592956965920913),(1403,133603012305031),(1404,1982598),(1405,1094498966681591986),(1406,8818584120807644610764),(1407,8560311685525890449543),(1408,1080994217596698796),(1409,65288783485251954930753671),(1410,136903225057464),(1411,8781474434036232544391),(1412,1117025764602446001),(1413,279798327561762279809043578897),(1414,549711876110775980473448652814),(1415,963853891262038105),(1416,131407546212523),(1417,122608969900166),(1418,8486430115490425069607),(1419,1085498367919554736),(1420,12987597757831394820128),(1421,3800466176182080233497),(1422,8855473062466562695215),(1424,255039526444008785631066185753),(1425,4665484102185996188910452897660942),(1426,9150620988537844391975),(1427,133606300901577),(1428,133605092892873),(1429,279803768724178316658479456278),(1430,12322780866295170981919),(1431,11437373169657520111647),(1432,9150684070823364837528),(1433,8412544060559849603207),(1434,118208976855191),(1435,12349530290),(1436,1085498365033439385),(1437,23878056036510077672480790),(1438,968374537145409707),(1439,122601989398551),(1440,12282388576),(1443,131406874640555),(1444,8744693534779314937998),(1445,8781442908838773768327),(1446,963849490866233359),(1448,7896017208799139078230),(1449,1089977224977596463),(1450,75264561580640158638211186),(1451,8523395675534191108231),(1452,3579082725447983947790),(1453,1288072927291637791),(1454,596759038434535576228230414471),(1455,1071953479747092526),(1456,8892294512816187367510),(1457,64684652625860011387723862),(1458,1071953480082833423),(1459,16175055023),(1460,1071953480082866215),(1461,10588822942266880737311),(1462,1932092624492609558),(1463,963832448436281361),(1464,1292580927314640918),(1465,10884029392041627942946),(1466,12618036865013211848726),(1467,2398328957551801262094),(1468,529900603208819065450215505934),(1469,963817603619627037),(1470,14765465781),(1471,1950102071508459537),(1472,569517102317698549896393785358),(1473,450656116691009473866453155854),(1474,136902151151776),(1476,1801504180029521972),(1477,12323069112615382417487),(1478,122406174417886809864421391),(1479,9187568525932267700399),(1480,15973335193),(1481,7969822186296535220247),(1482,10551893412126692392977),(1483,136905305268396),(1484,9039999088486419595350),(1485,1121523314298642585),(1486,1090000866961440979),(1487,500915584819723041118006952914951292125218),(1488,50474424068028620913950734),(1489,1089933789570408527),(1490,279798327561780294207553060881),(1491,238046415151118),(1492,8228076619823022727303),(1494,1089970623277113431),(1495,1400667316559282207),(1496,14508844000472858901004305),(1497,4908895300049325154301762221629462),(1498,3209985700644520198175),(1499,8929048384976641654898),(1500,108202661326189092844003375),(1503,9150233632238566301712),(1504,871584749912597875665628561425),(1505,1071952930192629902),(1507,10551893420373096783894),(1508,86441406191725022686732313),(1509,8781474434036165386382),(1511,75263602025642968384438417),(1513,67132504457827065467285634022837059613),(1514,8892357563211104788625),(1517,15839191221),(1521,26599578134316075467399182),(1522,16712098015),(1525,16242032718),(1526,11946803372),(1527,16242311280),(1529,1933535),(1531,16241918016),(1532,1982560),(1535,9150404794861318774800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568214,get4 s2568214 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568214 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdb604780e70fe5 0x1c6c5f5891f1041 0x1416073877c8927 0x179648c82f9088d) (w 0xeca2f7c5ef0de1 0x1122354c3d30122 0x148c56283a7155a 0x148c56681c2874f)) (q (w 0x1b0e07388c08893 0x119c4b882370a21 0x9bc57542378a46 0x1df417382a48efb) (w 0x352095c12b1556 0x1bca173c67f169a 0x3cc33147a196f6 0xa9c13d86470e4e))) (q (q (w 0x7d415440f381b6 0x36c4ed80f30ab6 0x198a079c6630f42 0x3cc314872701ea) (w 0x119424c84c281e7 0x1e864aa860a81eb 0x140415084a9082d 0x1de43c385870b8e)) (q (w 0xbfc47d44a98a9e 0x122c52f47dd8572 0x1fcc29b82a08fe7 0x142c28784530492) (w 0x297449a450f81e6 0x9244824537830a 0x163c3ed82a10f36 0x24d22f9c5f50be6)))) (q (q (q (w 0xb923f9c18503ba 0x2d6c33f42e5804a 0x2b54024877a91ef 0x1c523bdc1851786) (w 0x23ee0798a7d1386 0x13b409384a714c9 0x24162758a6489db 0x264a48bc121094e)) (q (w 0x1b7433f86d111c6 0x7fc33188e38c8e 0xa941498249050a 0x129c275863f0f9e) (w 0x246627689170ab6 0x1cac2af83e50a19 0xf94144491b89d6 0x297c197891b0a1e))) (q (q (w 0x1bcc0e884eb1282 0x245c39586c51232 0x128429b450f89da 0x13b448b855b0a1e) (w 0x113c012811089db 0x11240df82a502f2 0xf542ad814103c6 0x1cac2508a530fe6)) (q (w 0x1c9c54f88fa87ab 0x19fc362803b0da2 0x61c0e38a688a1f 0xa4c2b5817f0356) (w 0x187c06b81ff0aa2 0x3cc32386d104b6 0x19fc36287350dba 0x12c423f87768357))))) (q (q (q (q (w 0x74c2a8883b0ad6 0x18a452780d50a6f 0x16c0d580ff0e4e 0x143c292849f0e2a) (w 0x1cbc25380f30cfe 0x129c27683d50d8a 0xb9c5b7853687ab 0x201431486c50cfe)) (q (w 0x5c4112855b13b6 0xf5415482a70c7e 0xb9e253872f01e6 0x76c3ec86390c51) (w 0x1284393835b08be 0x26921eac71501e6 0x143e0e887bd00b6 0xd6c1ea81c708bd))) (q (q (w 0x5fc28780590e4e 0x24ba1eac71501e6 0x2d442c386290ef2 0x3cc250893515aa) (w 0x1ef402d854a8a1f 0xa4c103850f0d8a 0x270c38a80f307aa 0x13b417388070de6)) (q (w 0xfe427042e78cfe 0x2dbc4a443d5840e 0x3cc39a880708aa 0x18a429884ed8de6) (w 0x71c5a881e302e2 0x1e82287c72d094e 0x12427e867f0da2 0x1cd422484e308aa)))) (q (q (q (w 0x924140816b14ca 0x1cac07982a51512 0x182a298c121094e 0x299427184fd174e) (w 0x115402484a701e6 0x143c2988735100e 0xb9c39683d50242 0x152e09089048a63)) (q (w 0x13b637981db09d9 0x19fc2988b4b13e9 0x148c1ea850f0a96 0x2282287c4a705ce) (w 0x18a42c48b5116d2 0x201c276845515aa 0x1cb436e80f30e6a 0x1fcc379818505ce))) (q (q (w 0x148c1ea850f0ab6 0x7040ab81be89db 0x156c0c284ed14ba 0x148c17383d50a1e) (w 0xdb20abc2e70842 0x17d451441c183a2 0xf942af44ed8ba2 0x10fc22b82ca8a1f)) (q (w 0x1cbc242847f0597 0x8cc04a80050b42 0x1fb42eb883b0352 0x1ef42c3858b0f26) (w 0x4d407987070d42 0x74402d805700a2 0x20ec08682ca88af 0x162c0c0818d0bae)))))) (q (q (q (q (q (w 0xa5c4f885670b0e 0x142ea81190b42 0x15c028805b171a 0x108440d400583a2) (w 0x14d411a81ff021b 0x1404a80d30a9e 0x94412585e70e66 0x1bcc3318457100e)) (q (w 0x3cc38386a10e52 0x19fc36e81350866 0x43439940058d8a 0x14d411a81ff0402) (w 0x43604a89930a9e 0x1cbc2be81830a79 0x1c1c3948203046a 0x15d408c81cb0bce))) (q (q (w 0x95c39a810d171a 0x1a84394825b049a 0x15c09a84330e0e 0xa9c07f86470cc6) (w 0xa9c07f86d11302 0x3cc33f8b4d000a 0x1c9c36286dd026a 0x3cc06a867e800b)) (q (w 0x7440d6856d0a72 0x1b1436e81350de6 0x2c8c0e382a480af 0x15c15380ff0da2) (w 0x14362843301e6 0x59c17b8030821b 0x150c1b4806d0ade 0xc60e981ad0ada)))) (q (q (q (w 0xe5c018853f0b39 0x105400782f7016a 0xb2403688a90ade 0x1c1c394872706d2) (w 0x15b43ed854301e6 0x18a40e981ad0f26 0x652007c6c5026a 0x1ac0b382f7072e)) (q (w 0x22a42b784b1082a 0x150c1b482c900da 0x1e4c2f5856d0fb6 0x83c39381d3035a) (w 0x14d40078233046a 0x18a40e981ad0ad2 0x1ca409a8005021a 0x1b7407987070d42))) (q (q (w 0xb9c4bd40058d8a 0x16002800f8e5a 0x191a018c22312dd 0x1b7440382530a1e) (w 0x2782035c6f30e56 0xdbc1a5834d062a 0xaf415c894480db 0x266c39340b5880e)) (q (w 0x1052086c0f307fe 0x115c02b418186d2 0x1412482990dba 0x19fc393800f0d8a) (w 0x1a8c07f89da801f 0x74c5b7856e80af 0x1cd43148b4d08aa 0x26020c6c28500ae))))) (q (q (q (q (w 0x4d40c681958da2 0x1b7407982e70e5a 0x1bcc00282490d8a 0x2862002c97b001e) (w 0x3e0cb819f14be 0x2d8a002c0050cfd 0x844296418d84f6 0x13f4305858f053a)) (q (w 0x72e0ec81d50216 0x175c41d847b0875 0x72c15085870b16 0x1f440d873508aa) (w 0x3cc350872903fe 0x226c532407d8e66 0x129c39a884508aa 0x1c520e5c2490c02))) (q (q (w 0x2504292810d0946 0x15fc3f687db0396 0x140ab82e70e5a 0x8bc03e82328397) (w 0x92439784210396 0xb9c39686f30dba 0x108403e41cb8e66 0x8bc119872d0e5e)) (q (w 0x138c14d873480fb 0x147c28e89410916 0x14942518715021a 0x1f6c2c38601053a) (w 0x15f42bf87ed1076 0x1cb439980f300fa 0x8061ad841680fb 0x2474393848b135d)))) (q (q (q (w 0x2b0c20483c508a6 0x128c38a806b0abe 0x72c03e88070a4a 0x3cc399815705ce) (w 0x1f637980050dba 0x1f20e5c40d1341 0x21f40c0407d8bce 0x2854427418186d2)) (q (w 0x83e15382a9100a 0x9360ee8b990c7d 0x1c541178801125d 0x1fcc14984a303fe) (w 0xa9412486a3030a 0xa92126c0f3049a 0x40412681e30502 0x129c33f8067041e))) (q (q (w 0x3fc124819480cf 0x7a455a82a50cfe 0x1f400286dd01e6 0x6540338628832b) (w 0x179c00287330dba 0x292c1fe406780fa 0x924471810d050a 0x55c1038a2b054a)) (q (w 0x1abc186866312f6 0x17444786290e2a 0x1cac0ff82910fb2 0x171c033812f000a) (w 0x19fc02480d50ef2 0x138c578407d81e6 0x25ec1738a650e5a 0xa9412482830e6a))))))) (q (q (q (q (q (q (w 0xa4c0c281b30376 0x3542a7878700fa 0x129c39580f30092 0x182a03ec67f000a) (w 0x13f4368819592ee 0x78c1528249031a 0x138c27884550642 0x3cc40d8a650e6a)) (q (w 0x1cb433f84a70e56 0xa4c0c282e70842 0x28b40de418d800a 0x1cac0c68291040e) (w 0x1f4033812f000a 0x49c5cb406792f6 0x122c474872680fb 0x205c38a810d0a3e))) (q (q (w 0x20ec002897b02ae 0x147427184fd0c0e 0x55c40b8715021a 0x25ec173872d08aa) (w 0x1e1c34f4005800a 0x142e885c90b1e 0x3cc350872908aa 0xb9c39685150de6)) (q (w 0x2502002c06712f6 0x13ac26d810d87ea 0x1084002873502af 0x2502002c97b05ce) (w 0x924403806b0812 0x1cbc033897b000a 0x19e46a851a800b 0x24f2035c9f31471)))) (q (q (q (w 0xbe4172418d82c2 0x50407a81c30896 0xfaa107c49d08ca 0x114c3c5424d8746) (w 0x95e26084bd038e 0x16c5a683750e29 0x1f9c362867f0356 0x7dc15281790502)) (q (w 0x19fa0d5c0050e62 0x105c2e885550f9a 0x191c0798727153e 0x130c1a882838092) (w 0xa043f3849d0386 0x7dc152816b02f2 0x1cc436e855b0356 0x237c38a41ab800a))) (q (q (w 0x1c9c35b88330936 0xec1ff86290cfe 0x27f4420851f01fe 0x1244216882d03e2) (w 0x1cc43f380f30242 0xfd426f429b800a 0x13c4165c51d0593 0xa6c0d582e5840e)) (q (w 0x81c16441ab92f6 0xd7406282828537 0x1c9c40a81051072 0x18431487151012) (w 0x29cc5a5805d0032 0xa6c2ad8b610fb2 0xa0e24e872b0a3a 0x2a4418181050fb9))))) (q (q (q (q (w 0xd441bb8799153e 0xafc23884c30e4e 0x1cd439580f3091e 0x13c45b084ef09c6) (w 0x156c5b08b17093a 0x1b74403828309e2 0x12740d5897b0e56 0x2382141c0050e62)) (q (w 0x2d9a164c8b10ee6 0x1cc4141894107e2 0x2192141c97b000a 0xddc31487270fbe) (w 0x147c12b83ff06a2 0x2a7a12bc72b01e6 0x13fc173c5250076 0x1cd427185890f0e))) (q (q (w 0xddc261430389d6 0x21941508629038e 0xafc2388303072f 0x1cd44038257091e) (w 0x3cc27184eb09de 0x14398872b0dba 0x1b140d586f312f6 0x3cc1cb43038506)) (q (w 0xb9c20943978e56 0xe5c2c687db0e4e 0x1cac07982bf08e2 0x146c28e832f07fe) (w 0x147420384f90d8a 0x1cd4164852485cf 0x95417342c98e56 0x6ac379851d0592)))) (q (q (q (w 0xb2636e80050e62 0x5661248159100d 0xa0c2ad83030591 0xb26141897b0fe2) (w 0x25ec00281590e61 0x14e447b41598356 0x2fb40ff822f0afe 0x56436286dd01e6)) (q (w 0x1c541f081350ab6 0x126424d8a5b0e5a 0x1b7414186c50592 0x5664bd80050e62) (w 0x1312141c3f509c1 0x71c314845306ee 0x1804150884309fa 0x7fc11787ed0b0e))) (q (q (w 0x296c39681350506 0x1cd440382570932 0x147c27184ef0d8a 0x1244480842d14be) (w 0x1cac36e80f302b2 0x1bcc4bd80050e62 0x49c5f640058356 0xf2c2ce40f3840e)) (q (w 0x219c3724159878e 0x180446941ab8dda 0x132c27442078b0e 0x95e2fe83b1072a) (w 0x121a164c38f0225 0xb9e15482a702e2 0x214a181c4bb0751 0x57c006818f0432)))))) (q (q (q (q (q (w 0x2e4150808d016e 0xbec192400d81ae 0x17120afc34b069a 0x228c5f742198292) (w 0x9d443a43258432 0x299c4e5426b84d6 0x36006829c872f 0x138c39887ff0d51)) (q (w 0x138426e89ed0706 0x92421185150eca 0x8e4345875f0ece 0x2cf405643a3864a) (w 0x5c41d18a4514e6 0x21d419282390ca2 0x8408f43a384d6 0xe0c47c411f864a))) (q (q (w 0x145405687650d96 0x1cc434583d301ce 0x47c3af8a4d167a 0x1d9c1d182690dfe) (w 0xc9411c823b0e9a 0x21d2056c26b0ca2 0x2b6056826d04ee 0x8e405681850525)) (q (w 0x214410c8241064a 0x1a343fe86ea815b 0x1da412a87bc823f 0x1a0210cc6eb0e02) (w 0x7440d4426b924a 0x13fc26783b28353 0x264c2a787870b76 0xc961e9808f176a)))) (q (q (q (w 0x221a095c2690255 0x148c55581dd030a 0x4f445f81628747 0x29cc45186c882c7) (w 0x58c0b880090c62 0x1d02004c13d0a46 0x1aec06a4163879a 0x40a1e3c04b06d2)) (q (w 0x11c03a8073007a 0xc8c2e143eb9012 0x12bc0a78ade8897 0x1204160883b1316) (w 0x1f2c412855102fe 0x1d842d186af125e 0x1b4c0e9805b083a 0x115e391863515ce))) (q (q (w 0x194c28f83ff11e5 0xb9c5f680ff0336 0xbc375898b0226 0x1f434684570e82) (w 0x1494369849f0e46 0x1d94467875114a6 0x89451344578fce 0x11ee15482a702e2)) (q (w 0x241a240c0390191 0x1e7c4cd44af856e 0x94c50b44bb80b6 0x12ce56584b2899f) (w 0x143e12980e70c3d 0x744149817f0f95 0x14f62dc892c8a63 0x8ca29fc3ff115d))))) (q (q (q (q (w 0x152e047854384a6 0x73c02587911085 0xb0e1618b9e8ab7 0x157e04f8b711369) (w 0x183a2b3c0eb1749 0x3a453e456f83c2 0x28dc0268a1e8aeb 0x19d4552897b17d6)) (q (w 0x14441e28889081a 0x5145e581750012 0x2ea4583841d090e 0x28c56082050412) (w 0x20dc29187c50152 0x3a452b40098472 0x2aa42d0c2c7028b 0x1d0432987330da6))) (q (q (w 0x4022e1c75b0d1a 0xa944db85d595ea 0x37457a82aa8bcf 0x291a155c0db1112) (w 0x2a944bd8a37154e 0x170c02c85150cea 0x28c41b82ab0012 0x8243e280a90472)) (q (w 0x181e2068bea8013 0x1cca004c2090012 0x1c8c34686530002 0x1142000c6b50e9e) (w 0x8242918009083a 0x263e28029047a 0x25ec51b8b1b17d5 0x126c35b8675154a)))) (q (q (q (w 0xa8c30d46638a4a 0xa84130825d0f56 0x82c5a481890b9a 0xffc1c9831d0a3e) (w 0x171c1a388af062a 0xab416283510b0e 0x17c447c88e70ef2 0x28dc1e78bf701a6)) (q (w 0x12940818aa512f6 0xc9c28f4261834a 0x119c40489450547 0x19d2162c41d089a) (w 0x198c2f382c504c2 0x82441b85250556 0x8e4560823d0116 0x2401480a90146))) (q (q (w 0x2fe211ccb410f8a 0x28dc5f582c70be2 0x128433a8aa512f6 0x28c10485250946) (w 0x8e402c80090152 0xca402340098f8a 0x1cc0cc81868473 0x986564873e847b)) (q (w 0x1bc3e142ab949e 0x2a7402c406f81b6 0xa92162c2090746 0x9bc01d82a70baa) (w 0x8143f4860f0efa 0x4f406542c5858a 0xbc2c140cb8256 0x32c16289330d4e)))))))) (q (q (q (q (q (q (q (w 0x1fa416282410fae 0x9bc13482668197 0x136a065c0cb058a 0x34c345412b87de) (w 0x9a62c785550f7a 0x592137c35f0679 0x25c069416585e2 0xf3c04983b4858b)) (q (w 0xe8e065811c867b 0xc0e3ba83030695 0xd2e25180cb0a49 0x1cfc3b688310d01) (w 0x160e275863e87df 0x9cc555807d0a81 0x32c1a5811d15da 0x269c18d8bf88697))) (q (q (w 0xbc13989610e2e 0xd2c02c80cb023a 0xd2e00482448637 0xc6a2a0c2731532) (w 0xc6e065811d0fce 0x173601580291145 0x203a2eac0231475 0x4443dd45e78856)) (q (w 0x91c3d185248c37 0x2a0c46146638412 0x91c0b587bb12ca 0x90c26e82250862) (w 0x1bca121c6630412 0x198e33c864311f2 0x1b0c13b89a30e49 0x1c5414182250642)))) (q (q (q (w 0x1fac38d867d0c8a 0x614251842314a2 0x1494104831b034a 0x2a40518af70f76) (w 0x2fb234fc2430c36 0x2bea350c2090242 0xa3e44a828f168e 0x1a841478a6117d9)) (q (w 0x186c57b80a30d3e 0x82429282430f76 0x34c33c42438636 0x18aa134c55504d2) (w 0x202446888af06e6 0x240c147c51f07fe 0x19d451b8bf712f6 0x8403782690ba2))) (q (q (w 0x126c045801b0052 0x25ec2ad828e86e7 0xa3e2e88675146e 0x1a2c32888c10e61) (w 0xa3c2c785550f7a 0xac0378bf70936 0x91c306812f003a 0x92413c8af906e6)) (q (w 0x6645f5849f1216 0xc6c14981970336 0x4a409080590486 0x161c3de8bee80df) (w 0x25ec07386c30ef2 0x2342147c675146e 0xdce1698b051582 0xdcc1248279051d))))) (q (q (q (q (w 0x1f145f584a300b2 0x200c13c8652851f 0xcd416384a50be2 0x18d401b807286e7) (w 0x68410583c7033e 0x147c1a183410916 0x16414781d107fa 0x2fac18d84a317ee)) (q (w 0xe444bd867506e6 0x1f14004859f057e 0x2a943b28523119e 0x1640008bf6851f) (w 0x128422b849f1736 0x13e4115828f0866 0x1d0429188cf057e 0xf94240428f8b3e))) (q (q (w 0x126c147434184f2 0x170c5f586070a4a 0x8840b680c88687 0x2413c83e5048a) (w 0xd0e2cf834302db 0x3e45b3828f0a49 0x149435b828e86e7 0x8da147c3730686)) (q (w 0x119c147852312fe 0x10741b983431386 0x211bc59f057e 0x148c34985e513ee) (w 0x2e6c219822b09f2 0x623387d100b2 0x45c2e8847f0021 0x1d941ff81d11336)))) (q (q (q (w 0x3ec00086b70832 0x28dc02c802f17ee 0x119c5cd87d117d6 0x1ad420e84331386) (w 0x1d0415f87610e9e 0xc3a000c22b0b3e 0x4bc12081bd04ee 0x120c258843f038e)) (q (w 0x283c494804908fa 0x172c30985d71076 0x12941ad899b0b8e 0x14943b0859f0eca) (w 0x2a945f582c7119e 0x17c451b401192f6 0x484485867504f2 0x2614008849d17da))) (q (q (w 0x2a945f582c70a4a 0x4207dc3ff12f6 0x3ec236830507e6 0x1d0415f841907fe) (w 0x4600082370b3e 0x1da07dc47308c1 0xf9428381030372 0x234428e80fb0616)) (q (w 0x12431a836f006e 0x19d416985310096 0x1643b28bf70b46 0xcd4251849b0636) (w 0xafc29288cf0022 0x4600082370b3e 0x16451b8aa914ad 0x2fdc16386751026)))))) (q (q (q (q (q (w 0x32c30380f90076 0x25ec0008aa50022 0x2aa40a240018e82 0xec1638675146e) (w 0x4602c87410c0e 0x152c12482a50e01 0x71c2a785350466 0x290203bc83101ae)) (q (w 0x7bc4b581f511aa 0x147a07dc1fb0c7e 0x15fc0cd87db0a7e 0x286411981870e82) (w 0x167c07d82a50492 0x320a2c6eb119e 0x151c29c85871552 0x94c2a5857f0fda))) (q (q (w 0x1bac09a814517ee 0x233c3a787110d6a 0x244025863500a2 0x51602c8675146e) (w 0x25120dcc4090395 0x167c00082b9080e 0x92458142378372 0x17b43c486530c6a)) (q (w 0x1643a083cd08b6 0x168c29288cf0946 0x147427183ad074a 0xcd418d8bf70eca) (w 0x2a941d782370ed2 0x106211bc40d134e 0xa3e4df83170742 0x289a187c9371325)))) (q (q (q (w 0x10b44ab834383ce 0xdce24e88090a2e 0x27dc26184910685 0x11b42ff846d093a) (w 0x28da1a1c59f1012 0x13d425b43a19192 0x24821d2c59f150a 0xeb62cf880908da)) (q (w 0x28dc2e882530f05 0xeb41e283e51632 0x1bac1d284c3038e 0xffc24e8761130a) (w 0x167c404846d0812 0x2fdc3a0866d01ee 0xdcc1a143a58fce 0xe821a1c59f074a))) (q (q (w 0xd4419682c70082 0x11bc26184bf154a 0x1bac51381e708d2 0x3e456c897b0e82) (w 0x261c5b386070816 0x10743f38bf70686 0x47a1a1c49d0b3e 0x83c0d88aa5058e)) (q (w 0x1d0451383cd03ce 0x3e456c897b0cea 0x2d9c303840b081a 0x47e1a18769083a) (w 0xf3412a89371219 0x24543758bf7041f 0x3e440c897b0e82 0x2d9c11286750816))))) (q (q (q (q (w 0xd0c3b4811f0a3a 0xb1c4c18aa4823f 0x16e45ca83b50c6a 0x104c2e885c70aaa) (w 0x1bac1e6809f01c6 0x102c07c897b0cea 0xffc1a187690c0e 0x19b43a0859f1012)) (q (w 0x28e208fcb67023e 0x149427c869317b6 0x2a040088aa48687 0x1494205869312f6) (w 0xd0c3b44373823e 0x49c4c5434386e6 0x2fb4111898a86e7 0x2d621d0c3730a3a))) (q (q (w 0xe9602d88cf06a2 0x1dc552835701a1 0x1b44008805b0362 0x19d43a08aa9146e) (w 0x181c205803b12f6 0x10741a186eb0a4a 0x2cea0d8c11f00b2 0x24455280d106ae)) (q (w 0x28dc008805b01d2 0x25ec33a87411552 0x1074303840b0076 0x71c292801180b2) (w 0x6e20d8c11f0362 0x2fac07e83e507c6 0x2c6207ec7e70b3e 0x289a0b1c3ff02c6)))) (q (q (q (w 0x29431a8373179e 0x194c0e7817f07c6 0x4d42a581ad035e 0x2d5428f41b98dd6) (w 0x26fc1ed43439176 0x14d42b581b90686 0x2242d1854f0aa2 0x233c2cf898701aa)) (q (w 0x16c2918499154a 0x6c424d8beb0cea 0x1f9c5fb811f00b2 0x148c45d85a28373) (w 0x158426243438362 0x145c1a183a51316 0x1d04285851109ea 0x102440483db08da))) (q (q (w 0x1642cf81b907fe 0x6c424d8beb023e 0x243c36741b98cea 0x126429181b90572) (w 0x2c320dcc1b10936 0x233c4048b55173a 0x4d404f87f68687 0x428886eb0492)) (q (w 0xd0c15b82b908da 0x16c29188cf0b3e 0xb1c08f80590cea 0x126c5f581b912f6) (w 0xd0e0d88499154a 0x194c1f284091619 0xf144878a470722 0x6e44bd82c70686))))))) (q (q (q (q (q (q (w 0x2a9429188cf0b3e 0x2fac33a805b0932 0x47c02c81b10936 0x10643cf81628373) (w 0x233c3b082b70572 0x2fac33a805b0a46 0x47c02c81b10936 0xd0e4bd81b90ed2)) (q (w 0xd0c404828f0a39 0x6c424d85230b3e 0x26fc42483168687 0x40c03c43a59012) (w 0x5dc023802d00ca 0x4844498143048a 0x12440c38bb680cb 0x19624d8065098a))) (q (q (w 0x17441ff83c51631 0x19425a8ba70a3e 0xb5c45d87c9060a 0x16c46787610152) (w 0x47c02c8beb0cea 0x126c1a183a5056e 0x148c0dc811d0b3e 0x1d043b480a70362)) (q (w 0x1960d885230372 0x1f0451b808f00ed 0x1bac09a85a305ae 0xd0c1d282b700ca) (w 0x2a945f5867500b6 0x148c24c849b119e 0x167c08f80590362 0x1c040be863480cb)))) (q (q (q (w 0x71c0e881d30ca6 0x1203bc83100ee 0x27c3298079920e 0x29e11582b7011e) (w 0xadc28f8a550741 0x1e615b8078823f 0xf14595897d0925 0x58c58c87410ed2)) (q (w 0x1d943b0841d07fe 0x233c032811f00ca 0x226c598411f834a 0x119c3b4821904b6) (w 0x1e42268a3708a6 0x1943b2859f083a 0x2a9416c822b119e 0x161c2e38aa5023e))) (q (q (w 0x1de409781350f0e 0x1d9406b80770a9e 0x194053822b119e 0xf343ce40778b3e) (w 0x2fdc24281a880f3 0x33422980ff0876 0x1e43b483e70a22 0x154427182270ad6)) (q (w 0x9241fb890d0a3a 0x1d8429a85d90466 0x4d401b80650eca 0x153c48640cd8f0e) (w 0x233c0a28741019a 0xd1c0d280a70456 0x18d41b7815d154a 0xb4c15c859f0096))))) (q (q (q (q (w 0x1dc024805b17d6 0x28640cc8046814f 0x1c0407d82a500e6 0x144838a370382) (w 0x5745528135014e 0x2fac31a836f006e 0x1dc024805b0096 0x1943b2859f034a)) (q (w 0x1de11582b9056e 0xdcc513820b00cd 0x1ac152406794e2 0x11c1aa40a7971e) (w 0x3360da8185056e 0x19c0da8a55014e 0x2fac0268635006e 0xadc03285250946))) (q (q (w 0x12403b80590456 0x17401b80cc80cf 0x2c2c0ff86350526 0x1d945fb850f04a6) (w 0x2fac51b808f00ca 0x2e3c56540cd8946 0x11f425884ab038e 0x3343a08a1d06b6)) (q (w 0x16b429284a317d6 0x19c06b85511076 0x167c4838a37011e 0x233c03287650ec2) (w 0x1dc02c822b056e 0xdcc10540678866 0x256428d40cd94aa 0x1208fc06b1472)))) (q (q (q (w 0x2a92033c22b00ce 0x1074002806713a2 0x19e03b80590456 0x1d040a2c35b11e1) (w 0x128c5198beb07fe 0xadc46780650eca 0xe4404f807700b2 0x149415c8067075e)) (q (w 0x2a94241891080cf 0xb416082d91156 0x194c0a480490072 0x22c048805901aa) (w 0x2fac1ad81450976 0xf341ff80650eca 0x175c2e885550e82 0x1da44bd81630b8e))) (q (q (w 0x1bac15c82b70002 0x1de3b088cf00ce 0x11440e383510965 0x18425181c3069a) (w 0xb145c641458292 0x51402c8bd3174e 0x155441d807705a6 0x19b42e885cb0b1e)) (q (w 0x1c4435a841d02c6 0x1943b287610e9e 0x2fdc3b4897b119e 0xae415b8001023a) (w 0x29ea03bc0670dd6 0x53c0d48aa508fe 0x1943b28761025e 0x194a0aec56b1076)))))) (q (q (q (q (q (w 0x1da4124826511da 0x12401c802c82c7 0x34c06a86530116 0x1ef42c387791182) (w 0x666032876502c6 0x34c06a80971719 0x5742c5855117a6 0x1d3c38886b50332)) (q (w 0x5763b480650eca 0x58c0e18a930be9 0x52403084a3028a 0xb4c336815d00b2) (w 0x4745fb80770832 0x1d9420e897b0002 0xae415b88cf00ca 0x18d2000c0670dd6))) (q (q (w 0xb4552805d0f2e 0x1d9420e814913a2 0x113203bc0a900ca 0x16422d8aa5029e) (w 0x1d045fb826500ee 0xf6c1838769023a 0x22ec4ff8a37078a 0x416b80a9120e)) (q (w 0x167c20e80670dd6 0xadc46780650eca 0x33428f40018d1a 0x167c000880900ca) (w 0x4404851e80cf 0x202403383270b3e 0xd1a03bc59f0002 0x18d41b782dd062a)))) (q (q (q (w 0x12402d804b17d6 0xe820a2c2bd0b3e 0x19c28f8495030e 0x19e2cf80011012) (w 0x23ba01ac0350c69 0x3540ec81d5012a 0x163c2aa82a101a6 0x2b2c27184fd0c16)) (q (w 0x1da412a8a530a3a 0x1c4435a820d130e 0x233c03287650e9e 0x167c00088090016) (w 0x2fdc33a80670dd6 0x13dc28e409597d6 0x167c000815d9012 0x18d20b1c095057a))) (q (q (w 0x12ac03985f516fe 0x147c24581a1065a 0x140c0bd83c11746 0x1d94229847502ea) (w 0x12c20bdca53119e 0x76c01a41998be6 0x25943a0835b0332 0x6d424581a1065a)) (q (w 0x5ec4c5851f0376 0x2540b1851d0a4a 0x233c032876517d6 0x1dc2cf80011012) (w 0xd65fb867500ce 0x18416e8315069d 0x14940da8b8e812b 0x17d45bf8a2482c7))))) (q (q (q (q (w 0x2b2c11288e9054a 0x1d04149816309ee 0x147c28e848b13ce 0x2fac01a829914a6) (w 0x1d9415e8675012a 0x440488cf00ca 0xd603380770b3e 0x18416e83a90699)) (q (w 0x3341c483171466 0x1dc0338035057e 0x167c000880900ca 0x19e054839e806b) (w 0x19e033823712f5 0x167c4048065057e 0x1dc04a81ca80ef 0xd42cf80011012))) (q (q (w 0x81415e815c80ef 0xe14513415d9416 0x200c102815d04ee 0x440480a91416) (w 0x202415180350b3e 0x14720aec59f0002 0xafc18b83890c22 0x1dc2cf80011012)) (q (w 0x2d4c01a407782ba 0x9120aec07700b2 0x164c0a782e10a12 0x58e0548525094a) (w 0xa8a0bdc05b0a61 0x2024032841d02c6 0x1dc01a859f0002 0x141c24a8b3282c7)))) (q (q (q (w 0x14c428e851f1496 0x21ac1898675028a 0x58c0e583150152 0x202446780650eca) (w 0x16401a859f0002 0x5160ae8bf700ee 0x2fac18b821d0ce9 0xafc03b80590eca)) (q (w 0x5144a2811d17ee 0x1942cf80011012 0x51415f8067006a 0x167c0008809006a) (w 0x28043de400180ca 0x600085a2806b 0x279c1338aed1395 0x299423d80db1766))) (q (q (w 0x1d041ad85230fe6 0x27c03287650c0e 0x25ec33a80cb0dd6 0x15d2033c0010816) (w 0x16401d8a371552 0x32c375809f00ce 0x25ec30380650eca 0x43a086750816)) (q (w 0x1640e8801080cf 0x429180650eca 0x239a008c06717ee 0x12aa03bc09f01de) (w 0x26c42298159063e 0xf14124824b0a22 0x2a945c58aac828b 0x289c14384690a22))))))))) (q (q (q (q (q (q (q (q (w 0x17d420a81450ef6 0x1ad420e85b10ba2 0x27c077874f0e22 0x2eb41e281db0c6a) (w 0x1dc1e687691552 0x2fdc00880f90dd6 0x1943b2835b00ce 0x25ec29186070cea)) (q (w 0x1de00087410816 0x1dc0a2c5551219 0x2fdc077840b12f6 0x1bac33a874100ce) (w 0x1de000801101f2 0x19c5fb80ef0289 0x4407c86eb0e82 0x4205897b0cea))) (q (q (w 0x2fdc077807709da 0x19d43a0835b00ce 0x1943b280010c0e 0xd6c43e899a8003) (w 0x428a875f0e7a 0x2a92008c5f50ba2 0xed416082c7088e 0x10451b80bb0122)) (q (w 0x123c27984190a46 0x167c20e851f0a3a 0xcd41d780010a2a 0x7e44d5404188de) (w 0xd441ae83c50c62 0x11bc1ff84150826 0x170400085150082 0x644008873d0ba2)))) (q (q (q (w 0x1d7a008c0010a2a 0x147448083ff1336 0x13140f9863080cb 0x1d7c1a8835d08da) (w 0x202428b899b082a 0x24243af406787fe 0x19c28f848b0922 0x14542cf873d00ca)) (q (w 0x1962fa85d10002 0x104c32783c504fd 0x2024236873d115e 0x261c27a807d07fe) (w 0x14542cf80650022 0x104a008c5d10002 0x3e61ff8077879a 0x428a851d0e7a))) (q (q (w 0x5760f684c282b3 0x193c14785230076 0x994229875f0c62 0xd441ad835d07fe) (w 0x105c20984ff09f6 0x174419a83af079a 0x428a87630c16 0x56439e816389c6)) (q (w 0x428a87630ba2 0x2e9a008c0110333 0x1ee409641b180b6 0x193c0d880590492) (w 0x1d8c12a86e704ca 0x1454008858f0542 0x22c401412d8002 0x92448680d30dce))))) (q (q (q (q (w 0x15540d882a100b2 0x428a80110b1e 0x7a44b08b8e8373 0x16c02680590c62) (w 0x1620e5c0010a2a 0x25842a08525036e 0x642017c0cb005e 0x155402c806515da)) (q (w 0x27c4da817f0b4e 0x72c01786e71316 0x6e437e807d0e7a 0x10a017c0010a2a) (w 0x147c55280cd0632 0xf1405d83ff1382 0x16b42e384171336 0x153c2a887790b76))) (q (q (w 0x1cf43af870d0d5a 0x262c0c28191075e 0x243403e80010a2a 0x10e00085150dce) (w 0x1bf405d817d0c61 0x1640e88a7d03a6 0x1d7c373809f0086 0xebc39e802f038e)) (q (w 0x322021c0010a2a 0x61401e829308f2 0x428a819108ea 0x24120403d8296) (w 0x1f401e813d0912 0xf1404482790a22 0x52c55282c7101a 0x1cf403e80b504f2)))) (q (q (q (w 0xf600085150b3e 0x1cf401e80bb11cd 0x18c40e88059075e 0x10c4b08bf703b6) (w 0x1454017875f038e 0x9e4401403d8002 0xf404580910c9e 0x25845fb81d100b2)) (q (w 0x428a875f0086 0x902017c02f038e 0x291c552403d8696 0x132c35486748087) (w 0x28dc000897b112e 0x4f60458bc680cb 0x9940a5c787112d 0x28c0698a370a9e))) (q (q (w 0x138c112823f0116 0x19d403e8a650ec6 0x2fb4505897b0292 0x428a85d3024e) (w 0x132c0a5854e82fb 0x2c3c13288f91182 0x19d40008515146e 0x2d9c0be414b92f6)) (q (w 0x8fa0bec12717da 0x6e6051814304ea 0x89c20483411011 0x25943e7851f1472) (w 0xa4c05181b90322 0x53c02141b98ba6 0x91c4bd806f0176 0x10241fa888d0a4a)))))) (q (q (q (q (q (w 0x61428f8a3900b2 0x174c149819112ca 0x14540dc8a370cea 0x1d8a021c59f0002) (w 0x2fb459e806f8296 0xa4c0218121103e 0x428a817d0372 0x33c14e40438b3e)) (q (w 0x74e45781cb816e 0xf439e80bb0492 0x1d8c2a285870b8e 0x25ec0a5854f0ef2) (w 0x22c054802701a6 0x5f40dc8a370086 0x167c2e986750cd2 0x1ba021c0010a2a))) (q (q (w 0x428a80a90012 0x265457940098086 0x28e40a58a4b158e 0x428a859f0ec6) (w 0x1be0048043040a 0x22ea0a5c4091519 0xf20bec2bf07b6 0x5f20a1c14304ee)) (q (w 0x5f605a814b070a 0x72c04d825d0275 0x161c2e382ed115e 0x1de42f888e70a8a) (w 0x230439e80bb0a9e 0x6240be897b0122 0x19d433481430322 0x167c51b800900de)))) (q (q (q (w 0x145438686ad0e8e 0x2602182050002 0x53c0b684090709 0x50c01e88030322) (w 0x1be0518205016a 0x1d7c3ce84550991 0x4bc0a78881154a 0x28c44982450322)) (q (w 0x1e1c00085150ec6 0x24124806f0bb2 0x8142cf80010a2a 0xcc08240918086) (w 0x17e443680c9018e 0x1d8c04885c902b2 0x14542cf824900de 0x10c10282990002))) (q (q (w 0x2464bd80090146 0xd44318803300e5 0x105c0e380690092 0x153c2e482a101aa) (w 0x52402c40698b12 0x12408c802d171a 0xa7406a818f02c2 0xe42c785550542)) (q (w 0x20242e882c1012e 0x14740ac83b1117a 0x140427184cb09ce 0x1a43c385bb09fe) (w 0x167c3b18a390342 0x145438686ad0e8e 0x1ba034c0a30002 0x244034806f84f2))))) (q (q (q (q (w 0x428a859f0e7a 0x25ec0218009040a 0xf34037876280d3 0x14542cf80690e7a) (w 0x25ec00480430002 0x6440be8ac680d3 0x1a40a588930a3a 0x167c00480a30cea)) (q (w 0x10c10280010a2a 0x2600085150ba6 0x5a425283d70321 0x2584292807d036e) (w 0x4742a083350fce 0x10e00085150636 0x2fdc00488990ce9 0x2600085150086))) (q (q (w 0x28dc289830f0ec5 0x2ec12981d28087 0x171c06680fd146e 0x1de419a85450b0e) (w 0x243418b87630a9e 0x1844193820f013e 0x38400486e712f6 0x147428f86750cd2)) (q (w 0x1a600085150e7a 0xef2037c3db06c5 0x114c0528a970d8e 0x167c42b84fd0c9e) (w 0x428a80090dce 0x26641de409185ba 0x34c06a808b0092 0x161c4ad8090818f)))) (q (q (q (w 0x31c2a787790f0e 0x138c33a866901c2 0x174c16e873d0a3a 0x1b9c12a849b00d2) (w 0x24600085150012 0xf7449b8993146d 0x1d8c12a8091078a 0x24373859f00de)) (q (w 0x19d400085150cd2 0xf74021406f80d2 0x1b9c2cf83c507be 0x145433482990012) (w 0x10e03486750002 0x89432780a50901 0x138c3b184f710ae 0x9243ab80588123))) (q (q (w 0x1b9c483835916ce 0xe2415f894f0012 0x10742cf80010a2a 0x193c0458480818f) (w 0x182c2aa899301a6 0x31c27b8091044a 0x2b941c482bf0086 0x1b9c2cf806f17d6)) (q (w 0x19a407085d30012 0x1474113851f0cea 0x1a400085150e7a 0x10e28f8009019a) (w 0x1d403980330205 0x1d635d892e80df 0x6d4292409183b6 0x244318805d00de))))))) (q (q (q (q (q (q (w 0x2fb404a8beb06b6 0xcb4247875f0526 0x1cf40348043092a 0x147424581a113ce) (w 0x174c14c80090a3e 0x428a866901c2 0x129c06640438cea 0x1a602184090012)) (q (w 0xc2a063c05f10f5 0x104c00283c505ae 0x1640d885d10022 0xdc0e384b903da) (w 0x114c1c0897a81fb 0x104c1e2830b077a 0x153c3bc85d90b8e 0x8455280d500b2))) (q (q (w 0x2214024805d004a 0x31c5f580fd07d6 0x1a43af890106ee 0xa6400486e7006e) (w 0x19d433480e10ba6 0x167c404840907fe 0x145439e83f5080e 0x1a602185170002)) (q (w 0xb4c066849b0689 0x1a431888df0e3e 0x19a407085d30012 0x202420483ff0cea) (w 0x1cf41fb84070b3e 0x1a600085150086 0xb4c02f836f11a1 0x1416b884681fb)))) (q (q (q (w 0x22c047809f0c9e 0x29b406441038dce 0xef405d8039023e 0x13f201cc3c50a36) (w 0x1d7c236876304aa 0x23442298beb06b6 0xe400d80210616 0x146c11384e30dce)) (q (w 0x1e1c478835100d2 0x171c20983c50a9e 0xfd408180d30ef2 0x242e984091012) (w 0x19d433480e10b3e 0x1454021873d07fe 0xfac082401b8002 0x58c06281c700ce))) (q (q (w 0x25ec05d8beb0022 0xb5c169801f004a 0x104c1e2801b0052 0x1de42aa83510b8e) (w 0x89c08180d311e2 0xfd439e80690a36 0x10c1ff84091012 0x19d433485d301c2)) (q (w 0x2400085150b3e 0x2d9c4e540118532 0x66c4b2818715da 0x1d200dc51f1316) (w 0x2543188beb06be 0x36c33a85d3064e 0x1d7c06681c703d2 0x2fb440c82a5054e))))) (q (q (q (q (w 0x6c0938223044a 0x167c28f851d0916 0x145400886fd0012 0xbf41de401b8002) (w 0x29cc37c824900ca 0x206459c81eb0986 0x145c0668a49094e 0x23c41a880110dfa)) (q (w 0xf142a785bb0f0e 0x34c3bc85c70826 0x102440483f50206 0x38c2cf80090ba6) (w 0x1cf41ff86690cea 0xe600085150036 0x7a40da8303149d 0xe405381eb0366))) (q (q (w 0x4437e829317da 0xfd408188f107ee 0x242e984091012 0x19d407183ff0b3e) (w 0x145400d86690e7a 0xd745f540398002 0x7ec25a863111fe 0x87c28d896f054a)) (q (w 0x23c41a8803913ce 0x19d42e9810301c6 0x1bf400483f507ee 0x202420483ff0022) (w 0x6c334873d0b3e 0x10e09380010a2a 0xd6c08080fd0e3d 0x23c43af806b050a)))) (q (q (q (w 0x40c47587d70336 0xa4433a85d30072 0x262c17380db07ea 0x2024203873d0086) (w 0x1bf400d83ff0812 0x14542cf80090022 0x465f980098002 0x1d8a00dc8730225)) (q (w 0x38c01788e7079a 0x181c3af835b0cd2 0x1454373809f0e7a 0x102c4bd86750002) (w 0xc9433440398012 0x2ce41248a371422 0x25ec2918bed1032 0x23ac00486750816))) (q (q (w 0x428a84a70df2 0x16412488188087 0x15542c08bc70462 0x19a407181590ba2) (w 0x10c0ff801b0a2e 0x4401c84a70df2 0x1b9c04f873d0c0e 0x25ec33a80010a2a)) (q (w 0x64200dc0090816 0x1d8c2dd89870082 0xfc4486820f0a9e 0x25ec30380390922) (w 0x2fdc373873d0816 0x428a801b1132 0x245f980090cea 0x74451a80588037)))))) (q (q (q (q (q (w 0xbc4e5812d1612 0x181c291875f06b6 0x2fdc39e840b12f6 0x145400d80cb1132) (w 0xbe00486750002 0x193c04582f50075 0x226439e898f101a 0x2a9416386750196)) (q (w 0x4424881910c96 0x107400d80010a2a 0x102c4bd8607005e 0x4f402c40398012) (w 0x5bc0bc8a77048a 0x71c01c83510986 0x66409683cd0aaa 0x25ec30385230ec6))) (q (q (w 0x22645fb873d0816 0x2433a801b0196 0x4401784910322 0x20e201cc0010a2a) (w 0x14c15f803d02d2 0x64401c80b504ee 0x167c017848f0922 0x2429180010a2a)) (q (w 0x2cda000c0110036 0x410283f116fa 0x1eec000c0090036 0x4613983a28013) (w 0x148425c8a950415 0x108414d883d105e 0x13c44af826d030e 0x173459b8123024e)))) (q (q (q (w 0x2ca00dc0010baa 0xbe0da81710bce 0x186431488f90c29 0x2c2c22f86808073) (w 0x198c01c835f03b6 0x82c196806f153e 0x2b428f80dd0342 0x90c08e838307ea)) (q (w 0x70c53a88c3093a 0x9240c3802f107a 0x175459b823b0116 0x2a400d80a30002) (w 0x4444a402f8012 0x460518b37005e 0x297c017c42f12c9 0x400d80110286))) (q (q (w 0x26000861b0012 0x10c43dd89650a3d 0x230c26e83e107ea 0x24451816b0e72) (w 0xefa004cb370002 0xe3426f40118816 0x2e9c2e0401b89de 0x250400040398762)) (q (w 0x6e00d8000807b 0x245455a80fb0551 0x1063f480db008a 0x136a021c40b0f59) (w 0x1274079404589d6 0x196250863880a7 0x156a033c0e7099d 0x127c16d406981d6))))) (q (q (q (q (w 0x1d607688de80d7 0x2a1a04ac4270319 0xae401f40a3824e 0x2461af8090807f) (w 0x83a053c0ef0975 0xf640c940ad81de 0x2d615d84ae8167 0xfa05dc0eb1615)) (q (w 0x3ac048403f86f2 0x12c0e7854c8123 0xf0c17084208197 0x102c1c789ed019b) (w 0x243406980050116 0x38602080090002 0xccc26f83c51105 0x29f416640e7871e))) (q (q (w 0x8d421b813908ba 0x16dc2c883870102 0xad42b985650bc6 0x100c1c9809b0b36) (w 0x1a075c2ef0826 0x1162079c28104f6 0x8c4109839d00f6 0x24c12d885f016e)) (q (w 0x17042c0854907a6 0x15e203dc5b90c02 0x3f609a80fb88aa 0x2fb427881eb12dd) (w 0x1fa4154819705ce 0x1812081c0010526 0x44e3a48a5b0c3a 0x202208ec3cd0c05)))) (q (q (q (w 0x30405f837f0616 0x1104221884101fe 0x294c2928bed093e 0x40c00482a507e2) (w 0x145c089842109d6 0x416584f109de 0x2b3205fc2930fd2 0x65c4b58b470366)) (q (w 0x113c012811a8183 0x5ac0bc85250892 0x66c0178b1117da 0x30415280bf0a3e) (w 0x13c414987e90842 0xb205fc0010596 0x3cc0bb82e3015e 0x4fc10582a5056e))) (q (q (w 0x12742518a2b0376 0x66c0178b1117da 0xfe428f81110a4a 0x2405f84e10506) (w 0xb2c27882930fd2 0x2017c001075e 0xfe429240bf821a 0xedc0a285c08183)) (q (w 0x12843ae82c701e7 0x30604f83830182 0x304392840d102d 0xfec01483468183) (w 0x9242e780330192 0x18dc1b78743129a 0x704024804b0caa 0x126c3b381d10a62)))))))) (q (q (w 0x1d544e18525164a 0xbc38180c100b2 0x10434780090dda 0x2fc1c6840d0112) (w 0x420884f1078a 0x216c04480c88053 0x1b3400e87f70516 0x1d9a00ec12f028e)) (q (w 0x542081c4990a62 0x1d740818451003a 0x16c2af82c1058e 0x1bb404f87030706) (w 0x1d80b2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,242),(2,14362787926),(3,1026919682631073927),(4,1499314),(6,239478555724302879372056982676053456799775627191435274),(7,1121498024256086189),(8,9150553451042148909206),(9,10847144907794660253719),(10,846849518089030855946956030024),(13,1745074),(14,1520404709549056851118407922530379230900875495808327483423),(20,7785458342092885139543),(23,12953469015),(24,16107610291),(26,279794095989347741577211330592),(28,26599578134324321804607502),(29,14966702233),(30,2040028),(31,72845750544066088493457553),(32,33),(33,133605428486346),(34,136905506963666),(41,133606837969077),(43,106115288473745),(44,1425454),(50,1040428282691068039),(51,2398324453952106733582),(52,2398328957002448101393),(53,614091710584567810178229362838),(54,589329282578638968977779466382),(55,62871226962398280093368455),(56,66800826302568819349110920),(58,436899746691670033),(59,12987052816778924843040),(60,113643491678320666228826199),(61,103669853657478479409840153),(62,16712073397),(63,103375628089503363965288518),(70,1288047087694585875),(72,4169450592853186306065),(74,277330306866150144393750085666),(77,123314123386407213708361757),(81,12416622766),(83,34155733486838174628306975),(86,66495384627767439293603871),(89,164715609380834053906844411840907626881046),(90,999917328266371207),(93,34155069282441684479819793),(95,2040019),(96,614082036779434193625005948959),(97,14966775942),(99,8892330556458223673479),(101,2398346971400554930193),(102,8375821726793006760071),(104,26599578080260235488075790),(110,12886147105),(111,125356406571176),(112,1288127359022981151),(114,79167052046361),(115,113647993129766750744682552),(117,144819968955466436776266768828562584764849401884943829866834477062),(120,8486322008206566809616),(121,26297162157928485549760534),(122,1085494517749383337),(124,12987503189936136970272),(125,36574175471421784959795225),(126,36574175471421784959868953),(133,526949196901974034),(135,1368198),(136,1400966),(138,1859718),(139,279807093454708262015361998880),(140,14905419600110310195234),(141,1384582),(142,36574286124867380379582496),(149,1099011914909606109),(155,2089335797133173826439968242941962),(156,10847144907794660253702),(162,1950106471098482719),(169,1035927981531660455),(170,9150512881256066572303),(171,16712098018),(174,8892402627796626956433),(175,589328375662908828270603133070),(178,297137347494756763937762803746),(189,53801368292831764477640735),(192,111234162421333863025606673),(193,2170465435547780508135207559380998),(195,11678351531),(202,207260089573398),(208,1941645),(211,14965915678),(212,11142342363015744405542),(213,931005871429744064899861381174),(216,1950102072515100703),(235,11806208971389213605905),(256,12987016787981637378080),(257,1378164161628233746),(259,8356949515742184425547805761994777),(261,131957301805228),(267,7626485626920758319577906935300162),(272,14228545685),(278,614061784984482822801965973534),(284,13624508557),(286,62870636657595015985479816),(289,133605562441806),(294,995414829023428760),(299,123323051700608133906350132),(304,1080977169931042897),(307,122607627550888),(308,130875075275160906681810966),(309,11437413719096663924786),(311,12322933991431280402446),(312,1117024663345430617),(321,133605831188658),(341,131955220938833),(346,14794739153262386675778),(353,33615875857147258226051416261281351975910085296162),(356,968389930576674995),(357,16376553650),(358,12027736546106405347334),(359,136905372303390),(360,1040450824827379878),(362,73450766964290252902662348),(370,1990837),(371,1026926829993549984),(372,569517707961641409315949715604),(395,999920077649854668),(400,1026919682631098536),(408,1080963428250927248),(409,133605160050823),(413,12322861933837510909966),(414,12618009843414642122777),(419,936862535504150670),(420,8560117965864955469854),(423,8191286724913870004366),(425,1396209346664513558),(427,1071983720074371111),(432,34155733468823776454246414),(435,11843201539279130247199),(438,2398324453952576544793),(439,1026937277300465809),(442,1085495067438227601),(443,1085492868750647441),(445,52778772979737),(446,133606770385068),(448,108202698242195238399959087),(453,133605092925618),(459,1117025764602486956),(460,113652751966364216383176756),(465,16644579511),(467,5030631862748276263157399928823974),(477,616567892525618061064776859854),(479,74961592138866218084008086),(490,133605831205045),(493,1121521666105204940),(494,1026940026482163865),(496,16309305525),(498,1121521666105114777),(503,4868209151534943706761883082211342),(514,30226576963107594317611036),(519,12322785372643577421855),(520,1999059),(527,968389382498336903),(528,1884387),(529,16040878255),(530,136355885244595),(533,124806650757288),(538,11806208971939774726173),(549,7564079388915934544008),(558,13282160193960348811304),(571,614091106047866530116337795272),(579,1026919682966642856),(587,134704738697353),(596,710614156725252678529719926816),(614,222109201236019),(616,113647623771502378138214455),(626,16376365165),(628,1675403390463148084),(642,292766964819157017),(646,9187577548526832779416),(649,1116998272919207993),(659,255041945181199821217651351566),(660,1860017436120989718),(661,14315123789751604543522),(662,282280554021248159845097685010),(663,14942159955973048975366),(665,15089887040847405711394),(666,3449143),(667,86744597003439445391958033),(668,3514655),(669,3547439),(670,15237447501882203758617),(673,11437274089914821189654),(674,3449113),(675,3514649),(676,3547417),(681,1116998272918749241),(682,3547423),(683,14499591230488700059682),(684,14499591248083033849922),(686,1116992767508553756),(691,34155069282443883503075345),(693,3481903),(695,72846193157825370428661928),(696,3186995),(697,14315123807345938333762),(699,16174997711),(700,4464580488031405129753),(701,1292586425543950368),(704,3547447),(705,136905507078321),(706,1097758),(711,3547457),(712,3187015),(714,3219829),(715,8523395679382683197575),(716,3318087),(717,14942313105852063088706),(718,15052993570294320398402),(720,255044967790932804961032200217),(723,14508844018487257410486286),(724,279805884750227058823260405774),(726,3481935),(727,3514703),(730,3187027),(732,3383639),(733,3449175),(735,3514711),(738,16107225200),(743,16644096120),(747,3383655),(748,3449191),(749,3481959),(756,436897547668414481),(759,9150512907648506642489),(763,20106601897586841678289148997976522786),(764,16443138197),(775,1026919683100868776),(777,3383631),(779,1121530461996646552),(783,16926990841650492131713038),(790,34155991763780352531103776),(798,12885696545),(812,34156139337730741036646417),(825,1950094376806252576),(840,34155991763778153507848224),(843,12214911030),(845,12885999680),(849,106115288629401),(851,1097824),(853,34156139261156903793066016),(857,2914918868503589281806),(859,16175128798),(863,1085497268139065425),(872,117659959230487),(930,1117012018358452376),(949,133605160050886),(951,9150666055327894225030),(952,12322934001327489499206),(953,125359158403281),(954,8781650092016033931406),(955,11142342353119804121105),(956,3383583),(957,4827646816974238990874512327958550),(959,1117019159009239136),(960,3088695),(962,19647110820264355939139598),(963,3449209),(964,299615645461891771489036132384),(966,1117012018828288152),(967,279803768576604373966018437152),(969,3383599),(970,15680196381248863199246),(972,36574286124865180886564896),(973,12986944725439260139551),(974,13872496542763753201752),(975,194065950040078),(978,36573843430029008950460454),(979,36574286196931022469922886),(980,1080943081916342302),(983,1026940026280878283),(984,589328375662890811123247399054),(985,1802357),(986,36574286124867380446887992),(987,11142297321521979711530),(990,11806425149669892284448),(991,14206428078128464511811598),(993,12886081569),(994,1466502),(995,11437526296992653131814),(997,1771099123350495289358),(999,16375980203),(1001,136905506832562),(1002,19647258394216945615552526),(1003,106115221569709),(1005,3514721),(1008,8486466127797655748697),(1009,299610809352780439751368302624),(1010,120959232483488),(1011,16712081601),(1012,229),(1014,3383607),(1015,1445722008624758840),(1018,1292563332980850710),(1019,195611453197918226425913270294),(1020,1876188),(1021,2810143),(1022,3247018808627060539423),(1024,2547999),(1028,15302631624),(1029,1117010367546597430),(1030,29319698144468883111936022),(1032,16309330098),(1033,83569393803297),(1034,14832533653),(1035,14899863727),(1037,136905506963634),(1038,1508759207657734176),(1040,136905507012824),(1041,4888650045273050160963861810184224),(1043,136354408366169),(1044,1085494517078286505),(1045,2941271),(1046,132504104575136),(1048,14508844000472858901004302),(1050,1044962122311188526),(1053,3481969),(1055,8523395675534191083655),(1056,1116994424628682904),(1061,417835),(1062,8781650092012006416455),(1065,2028404384168011861222355525255174),(1066,1693481561117065272),(1067,13872496542762679066649),(1068,1116998267818156087),(1069,1116976274834137143),(1070,1085492868750647503),(1071,13872496542762075086873),(1072,13208332681418425950255),(1073,11843354666614263267366),(1076,864757652734271518),(1077,1026942774925672648),(1079,1445686270402904086),(1080,19647258430258388293386262),(1082,1080962878159519856),(1083,932341341543014542),(1084,4665464298171224018782924482805782),(1085,8892330556458223648903),(1087,1085497268072218825),(1093,999917328870465671),(1094,68916963067816319242567830),(1096,1998941),(1102,1080943078694838302),(1103,9150454355355659141272),(1106,136905573728361),(1107,10201341985),(1108,12987016787981636993041),(1109,29319698112943136233275424),(1110,1094496769738989718),(1112,136905573990569),(1113,999917328870744214),(1114,19647110851799450076315670),(1115,6715263390866586460175),(1116,6715398548333900587023),(1118,3247018815222586794006),(1120,1288077324331507737),(1122,1085497268072161446),(1123,16926990841650492131688462),(1125,36574286084320138514333728),(1126,34155733486843123370377286),(1128,995409880751325326),(1131,1292586425275514912),(1132,3579064711049474465806),(1133,34155991763778151293124625),(1134,289712427268365146958739079202),(1138,2066283061724913590294),(1139,3579064711049474465814),(1140,13577312604388730871887),(1144,3579082725447983947798),(1146,1950157048700657686),(1150,297137347494716228791800496162),(1151,8781650092566125297799),(1152,16376537261),(1154,136905507078316),(1158,1288077325875019807),(1160,13208413754460270772294),(1161,100949106403997718168084494),(1162,1572897),(1169,12987052816778924392473),(1170,11437373169657520209951),(1171,16309387477),(1172,100949475365906288218857546),(1173,1121528814205984976),(1175,1288072926284996625),(1176,279794095952431733781381193750),(1178,130853696299178),(1179,1292654047455281208),(1180,1855604000876593208),(1181,1544855626588028984),(1183,255042247670909129261353975825),(1184,16712098012),(1185,5821648315285725622554399351242777),(1186,1121521666306441416),(1189,1094496769671291015),(1191,1085494518957662409),(1192,132504104468625),(1193,15839174835),(1195,1085498367919333552),(1198,133605831139541),(1200,136902151168176),(1201,1585381974309830744),(1203,113262583201825),(1204,1040456873080971463),(1205,11879694507),(1206,616567892931446430686386995406),(1209,14765629643),(1210,134156593627341),(1211,238046415151126),(1212,238054401114143),(1216,2066283055127843823638),(1217,1085494517279613073),(1219,16711909557),(1220,1949911),(1221,133053122248874),(1222,132502694854686),(1224,16175096030),(1225,1288059732078338073),(1226,130307027779789),(1227,1121529913180627159),(1229,12987016787981905813536),(1230,1990869),(1231,819754099772031030),(1235,15503966415),(1236,1080977166776803358),(1238,122105197422654854925770786),(1239,34156139369260888915304480),(1240,123616834470152191827386402),(1241,8296297843674519892463142905856032),(1242,10551929453568162258958),(1244,134156727894231),(1245,12987052816778589241376),(1246,15973671119),(1249,1892559),(1250,1949903),(1251,7600927850414807457873),(1252,131957301805225),(1253,1117025764602445996),(1254,7711175920355106873366),(1255,133605831155925),(1257,69520872399639044158505094),(1258,8781546491630270398599),(1259,8892402596457726746766),(1260,1080985971125272748),(1261,106114483224721),(1262,15532703509397612847192),(1263,932345188155777078),(1266,869292046204280984),(1268,4827785482278861670450123736801302),(1269,1085495067505336493),(1270,133605831139506),(1271,133605831139509),(1276,1697887849535651862),(1277,1896045683048497174),(1278,132504104665261),(1281,71939498793112199188775054),(1282,13873054991866326212696),(1283,134156727926962),(1284,1035927976296177703),(1286,113259361722383),(1289,12617969311018801094687),(1293,26296202859679909463449614),(1296,106115221528728),(1297,927847080649941007),(1301,8412584591307564245127),(1302,8412584591307698479279),(1303,71939498793112749145948328),(1304,8744756611015977320621),(1306,130853696299181),(1310,824256600088977543),(1311,864757654882017344),(1313,16040878287),(1321,15503966383),(1325,16175194339),(1327,16712098028),(1329,7600878270131204579382),(1330,16376529068),(1332,9150454355355390812312),(1333,8191327264458147283096),(1335,8781442908838773792903),(1340,8191322758108935446681),(1342,279803768576604364068803043350),(1343,106691651544554202632413198),(1348,136902151110825),(1351,16376430792),(1357,9150404799260976144438),(1359,136353804386393),(1360,7896134288640320413774),(1361,684613670324084766),(1367,8855364996965891448886),(1368,927841582420713487),(1369,119311374590104),(1371,96723215973969593341706272),(1372,1080995317645164591),(1373,86441110935733452277014553),(1374,1026919682631073959),(1375,1035941169831927838),(1377,136905507012792),(1383,1116991675178483832),(1384,100949475365900790123339790),(1385,708174244735713846544371671072),(1387,16174653557),(1388,16175038637),(1389,66526426882078),(1390,11142761241211866308650),(1392,8707782033883526414480),(1393,8855473083357954695207),(1394,8892398118700247040206),(1396,188030850195478),(1399,9150548930945954291766),(1400,13872496542763753201720),(1406,8818584120807644610764),(1407,8560311685525890449543),(1408,1080994217596698796),(1414,549711876110775980473448652814),(1417,122608969900166),(1418,8486430115490425069607),(1422,8855473062466562695215),(1424,255039526444008785631066185753),(1426,9150620988537844391975),(1427,133606300901577),(1428,133605092892873),(1430,12322780866295170981919),(1431,11437373169657520111647),(1432,9150684070823364837528),(1434,118208976855191),(1439,122601989398551),(1445,8781442908838773768327),(1451,8523395675534191108231),(1454,596759038434535576228230414471),(1455,1071953479747092526),(1458,1071953480082833423),(1459,16175055023),(1461,10588822942266880737311),(1462,1932092624492609558),(1465,10884029392041627942946),(1466,12618036865013211848726),(1467,2398328957551801262094),(1468,529900603208819065450215505934),(1472,569517102317698549896393785358),(1473,450656116691009473866453155854),(1474,136902151151776),(1476,1801504180029521972),(1478,122406174417886809864421391),(1480,15973335193),(1481,7969822186296535220247),(1482,10551893412126692392977),(1487,500915584819723041118006952914951292125218),(1488,50474424068028620913950734),(1491,238046415151118),(1495,1400667316559282207),(1496,14508844000472858901004305),(1498,3209985700644520198175),(1500,108202661326189092844003375),(1503,9150233632238566301712),(1504,871584749912597875665628561425),(1505,1071952930192629902),(1507,10551893420373096783894),(1508,86441406191725022686732313),(1514,8892357563211104788625),(1521,26599578134316075467399182),(1522,16712098015),(1526,11946803372),(1529,1933535),(1535,9150404794861318774800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568214 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30400e80290e49 0xe3420884f109a6 0xf1405f868f0dda 0xbc02080090002) (w 0xa604f88bc803b 0x104004868f0dda 0x1b6a00ec01d0706 0x30601486e902f6)) (q (w 0x30436b8a2317c5 0x14741978a5e8183 0x40e2758467057e 0x2bf200ec0bf0039) (w 0x8c3d840bf8a46 0xbec15b8317021e 0x4840a08186821b 0x113c08682670526))) (q (q (w 0x42708421017e 0x43617d8305056e 0x1c94024849f02bd 0x1642e880a7174e) (w 0x1d0c3b38a530826 0xffc28b887f17e6 0x1d5402082ff021a 0x108427784f10fa6)) (q (w 0x43e1e2800109c2 0xafc089c9950a3d 0x1d5440484df09de 0x47e000801d0fa6) (w 0x18dc091c1e500c9 0x61c3b381150122 0xa4c2458495091e 0x1034392851f04ce)))) (q (q (q (w 0x1d5415f8809023e 0x13c401787030d1e 0x10843e984df09de 0x246000801d09c2) (w 0x47e13389c917e5 0x400e84df09e2 0x1d0c0538058825b 0x4b418b83ff14a6)) (q (w 0xbc381868f0ece 0x7427084210fa6 0xcd404882b70002 0x16c0e38ba0825b) (w 0x145c02c8957118a 0xcd415b831716ce 0x2fb416c88288277 0xfc456c8acf022a))) (q (q (w 0x1040968a5b0276 0x1a3c00486ed013e 0x10843e984df09e2 0x244000801d09c2) (w 0x13844e184208123 0x1f4c04887250002 0x1a0200ec001003a 0x44a048c3ff023a)) (q (w 0x10c427782bf0a46 0x12fa096c00109be 0x2b64215846503ce 0xd6c473413b891e) (w 0x4f61e6813b0dfe 0x188209fc8690ced 0x10ac2f481150246 0x48e5c88293030a))))) (q (q (q (q (w 0x95409e803b0225 0xf3409f8123013e 0x10400485130aa6 0xafc2788421005e) (w 0x13e426f843109de 0x4b400084e1003a 0x182c2aa8bc68227 0xf3409e84ff00b2)) (q (w 0x48e36b86f5013e 0xa7417982110129 0x1e1c2c384fd09fe 0x1de408381c903a2) (w 0x1fdc3c28a1b0a9e 0x25604f805b178e 0x10ac0f280650229 0x9c405d862b0ef6))) (q (q (w 0x27c27c83af079a 0x4f60a2860a80cb 0x4ec032814389fe 0x196219809500b2) (w 0x1ba409dc48f1045 0x1b7c3cc835106b6 0xebc09180651016 0x4ec4d4406589f2)) (q (w 0x1a041e6879906a2 0x4b408980650cf2 0xbc0208009057e 0x13bc270842109c6) (w 0xcd426f843109e2 0x2fb2032c001003a 0xd7456c86191306 0x1a041e687991352)))) (q (q (q (w 0x44e19a801d0082 0x47c133803f0c41 0x24dc486892f021a 0x45416c80410012) (w 0x19415b83170226 0xcd421884f109de 0x137c27184e10842 0x113a01fc01d0002)) (q (w 0x153c0a6878710aa 0x202c54f890d0076 0x44c01f84f9075e 0x137c27180410012) (w 0x45416c80bf003a 0x108415b8335062e 0xfe032800109c2 0x534227846b04cd))) (q (q (w 0xb6401f85130076 0xadc18b80bf022a 0xcd4017800900ca 0x7427c84df09e2) (w 0xfe00084e10842 0x4fc03b81b10ba1 0x1bd2032c4f90aa6 0x24408e86df012a)) (q (w 0xfc4529805900ca 0x1084219803f07fe 0x426f84e309c2 0x7401780410012) (w 0x19604f8b74807f 0x17da048c3f5007d 0xa740c784290436 0x41c02d8785012a)))))) (q (q (q (q (q (w 0x1de42c387f70262 0x22f2086c09f178e 0xe62089c09f147e 0x158c2ca8559084e) (w 0xafc18c810d0272 0xb1c0ad82110ff2 0xedc150829d002e 0x16ec2c38b2f124a)) (q (w 0x153c3bc87870a6a 0xf441e4809f121a 0xa41e687090052 0xbc02084c70226) (w 0xfc1c68383003a 0x202a00bc0910002 0x24ec1d8410d875e 0x1e6208fc4f9021a))) (q (q (w 0x4b61ad81238f66 0x208c27183510f31 0x1ba44ba8499091e 0x162098c6d7025a) (w 0x30635b8a530182 0xebc40581310dbd 0x47c16386e509f2 0x2400b86e3057e)) (q (w 0xe0c00e802f0082 0x244000803f071a 0x1b941fc80c0802f 0x10449d83b1058e) (w 0xfc1c18335003a 0x202c01780090122 0x7427c83af0012 0xe0c02080f28183)))) (q (q (q (w 0x47e060809f007e 0x9c43bf80951069 0xf3427c83af0dea 0x25616382c108a6) (w 0x47c04a813d09f9 0x428e84e309a6 0xfc00e802f0082 0x147204ac0c10122)) (q (w 0x47e231844709a6 0xb04163873b0932 0xe0c020809501e6 0x5c0488001007e) (w 0x741e680c1013e 0xe0c02080c10052 0x4b43404017807e 0x47c15f40958d16))) (q (q (w 0x12641bb8823091e 0x18641ae81228183 0x2afc04a86810182 0x24e42dc83b10582) (w 0x1a141c68383066a 0x10400b8adb0cf2 0x401f801d005e 0x95408640178122)) (q (w 0x17a436f409189f2 0x95427c8bff0122 0x13040d0806e8123 0x16424e81ed0d2e) (w 0xb1c01c804900b6 0xe0c1bb86b70dca 0x29fa01cc6e3071a 0x294c02c805b03a2))))) (q (q (q (q (w 0x16e41d882c70dca 0x1ba41ad82010b8e 0x1b9c04886df0072 0x40208383027e) (w 0x5c12a803f005e 0xfc1fc8009003a 0x13e41d782551016 0xe6004801d002e)) (q (w 0x4fc01c81130dad 0x2401f8383002e 0x5e00e802f0082 0x13fc27d825901d5) (w 0x1de43c385350b8e 0x24343fe800b0a9e 0x137c271865d0d36 0x1bbc02084c70706))) (q (q (w 0x2436b809f0dee 0x4017801d079a 0x1b5c04f8041117a 0xbc37a83cd0012) (w 0x10dc1664039803a 0xfc04083b6807f 0x17f42b883990406 0x464299852b0b32)) (q (w 0xa84108829702b6 0x1e1c2dd8587053a 0x19942a787790016 0x24345da89810d4e) (w 0x1a944058553013e 0x10426380090e6e 0x5c27c802f075e 0x741e883cd0072)))) (q (q (q (w 0x2b400e400b8002 0x2436d8717007f 0x50a040c039002e 0xa41c184df09c6) (w 0x2c00e80410002 0x26c2c789b28053 0x474305829506ca 0x24627f88cb0f32)) (q (w 0x19ca04aca0509b9 0x26c4299860b052e 0x10041b2859d042e 0x30603b8417063a) (w 0x3042e487870129 0x131c21086e508aa 0x98c12f80410002 0x1a5436c84f90aba))) (q (q (w 0x95400486e90dc2 0x103400589a7003a 0x32a060c0390102 0x1842998059052e) (w 0x31c43d809b17fe 0x127c50340eb85d6 0x428c832d11fe 0x1ba40608090821b)) (q (w 0x1a5436c800b0082 0x434271865b0dc2 0x7401c80ad0d2e 0x20420683150012) (w 0x43424d8b5c821b 0x2418a80ad0d2e 0x103401c801b003a 0x3aa056c7f90102))))))) (q (q (q (q (q (q (w 0x32c49b821504c6 0x2e9c2e8807701aa 0x1884024806100b2 0x13e434b80c710f6) (w 0x1b8434a86d9081a 0x14742718090818f 0x196c06386e90182 0x2436c86950dc2)) (q (w 0x2c01c801d0082 0x1fe400d80ad057e 0x2e01c803f0102 0x74014c2550051) (w 0x2400586df0072 0x1b9404a86e88017 0x424f849b0842 0xfdc005403f8012))) (q (q (w 0x1dd402480d48103 0x1e1c01f8081081a 0x1dc2e885c90aaa 0x1b6c40586df1012) (w 0xebc02080090dc6 0xffc00b801d09f2 0x7401c80290016 0x10dc431829c8017)) (q (w 0x13a400a82950426 0x16d42fd838300fe 0x166c20284df0b22 0xe6c17884e30ae6) (w 0x105c28084ff063a 0x17042e8860b00ee 0x5c0208001098e 0x1a0c33d86790cee)))) (q (q (q (w 0x24017800b027e 0xdaa014c01d079a 0x26c429985b303ae 0x100418e809b0ab2) (w 0x126c35b84768073 0xe417583650d16 0x13e403b841706a2 0x1a0c33d86710d0a)) (q (w 0x1f1a01cc3cd0cfa 0x5404c84370216 0x95c1c182ef0766 0x138c29984df0b4a) (w 0x1e1c28084ff02c2 0xe42e385c90b72 0x19dc00d8001052a 0x5c0d386830ce2))) (q (q (w 0xa840c78581079a 0x19e4014858f053a 0xbc00e800b027e 0x195c34080410012) (w 0x38408a400b8016 0xf0c1708114802b 0x182c2aa80d30116 0x137c21084e309fe)) (q (w 0x104205838f13da 0x4004800b000a 0x27b41998114802f 0x4004800b000a) (w 0x760e38b648037 0x5e00b83c50035 0x27b421085970229 0x14289840b071e))))) (q (q (q (q (w 0x13e400080090016 0xb842c240298532 0xbe1c7840b0786 0x158c09c899104d1) (w 0x56c29685570006 0x102c14c82330462 0xe34186710b02 0x19dc001808b005d)) (q (w 0xa8421989ed098e 0x182c14a82970b1e 0xf1427184ff1196 0x27b400d84df0842) (w 0x2c0028041071e 0xa400b80010012 0x195c00a865a8007 0x138c27f860b0aaa))) (q (q (w 0x27b400d84df078a 0x240058005071e 0xe00180290002 0x1f5a00ac4a31379) (w 0xb9c1e180bd1082 0x294c149844317da 0x6c20588110a4a 0x137c27889ed0842)) (q (w 0x240058005071e 0x144c07340178002 0x153c1e18787166a 0x19e434d80e105c2) (w 0x10841c7840b0526 0x4005800513da 0x2427c80170dae 0x25cc05f40038006)))) (q (q (q (w 0xfb2014c38f0086 0x173c170829314f2 0x102c1c5868f021e 0x27b421084df0036) (w 0xe3c3e980170e06 0x4004800b000a 0x1fa406f40038006 0x5e4b083a28013)) (q (w 0x5c1d185830001 0x192200bc3a30fce 0x1a3a00dc8a706f6 0x2f1a017c6811246) (w 0x271c13040398fea 0x1a3a01fc2a503de 0x9543b3407f827e 0x1922040c6e90dfe))) (q (q (w 0x148c537406780ce 0x5d425e409183ca 0x19c36f40958982 0x2b60ff8bec80cf) (w 0x2f6345805b0e41 0x39405fcb950c55 0x31e0f3856e8183 0x24e2065c4a300b1)) (q (w 0x37e3e382550fda 0x3862bf82c116d9 0x396372809f0d0d 0x1bc2073c7e91011) (w 0x392075c6ff06b6 0xecc1d88a1314c6 0x214a072c3b1157e 0x26612c80a10132)))))) (q (q (q (q (q (w 0x16a2050c8a70d01 0x2bbc0d5410b88aa 0xf4c03d83b4821b 0x19dc368863b0cfe) (w 0x44e27588b0821f 0x3d208cc1ff0005 0x5c44f411f83ee 0x36640080d8825b)) (q (w 0x26a098c1d10961 0x26e20a879b0796 0x1ada09cc2e50001 0x2ed4340413b8816) (w 0x1e542a8413d8dbe 0x4fe5ca835d009a 0x252a0a1c0a50d35 0x29bc3e241458816))) (q (q (w 0x70c0018139157a 0x90c00041479786 0x52e0258ba68293 0xec20a7c96b0479) (w 0x12c3454151879a 0x71c0d141598c66 0xe3c000415b8542 0x58e24d89c482c3)) (q (w 0x126c493885d0129 0x21dc02c4095824a 0x41048002824b 0x5be0e8869082db) (w 0x1b7c32485790e85 0x5ee5c282e682e3 0x5f616383cd0769 0x105a0c3c25b0465)))) (q (q (q (w 0x16ec2e383b5109a 0x2cc20c6c54f0ef2 0x204c324418f802e 0x64e4f680008323) (w 0x6062f585c70301 0x24d40ccc2910005 0xb1c087868e8337 0x24fc310410f800a)) (q (w 0x174087861f1536 0x1b445c18b8116f2 0x6ec14981ff0f8a 0x36c26380050092) (w 0xb8a087c4a10946 0x147c016820b056e 0x2414882830236 0x13436d411b87c2))) (q (q (w 0x2bc08d41a18c42 0x5dc0b586a3002e 0x6f415283e10012 0x24275816b021e) (w 0xa9412486a314ca 0xf8424e84a30552 0x43e00b84a10846 0x46e1fa84d70a39)) (q (w 0x2b820bbca310a3d 0x136c0bb85170812 0x55c42080570236 0x108c08781850526) (w 0xa9400b85230946 0xdf400440578336 0x15c0f581e303ba 0x13ac53440578002))))) (q (q (q (q (w 0x43e00b87cf032e 0xa9c154800f113d 0x1a3a007c127002e 0x4f408e86ed176a) (w 0x18dc076874282ef 0x1e0449241978d1e 0x3b41e6862109fe 0x27c02580d88337)) (q (w 0x66c36f862b124a 0x1ea41e687b481b3 0x5dc0cb80d90d02 0xa4c28d81ff09c6) (w 0x924142819f07fe 0x20b44ed87e505ce 0x1fa400282a70552 0x15c00b8059024e))) (q (q (w 0x66e45c80d481b3 0x1ea43058bb50aaa 0xffc3cc84ff15b2 0x46409e8177079a) (w 0x3fc06d8057000a 0x5c142824901b2 0x68e5da819a82ef 0x227430c86590d15)) (q (w 0xf342e885550346 0xffc0ff813d00ee 0x147448082cb0916 0x140bb84e30a36) (w 0x15c00b80590002 0x92406c80ff01b6 0x1ddc35b876682ef 0xa4c597817f164a)))) (q (q (q (w 0x15440ff85350ad6 0x12c06b88c70a9e 0x1bb43478637013e 0x14124828502ee) (w 0x15c00b80590076 0x5de06c80ff01b6 0x68e31b8bc10e85 0x14dc504849f007d)) (q (w 0x1cf439f809f046a 0x68c03b86df0c56 0x153c3bc85350b8e 0x24340cd403f802e) (w 0xfe02c8017007e 0x1a1c23f849f15b9 0x60422a86590f26 0x1ea4344862d079a))) (q (q (w 0x186434586810d1e 0x297c1ff8525007e 0x7fc0e3819f0a3e 0x5dc3eb82a513fa) (w 0x16406c80db01fe 0x15c00b80050076 0x366510803f8002 0x195c041816711f9)) (q (w 0x2dc05c88e90ce2 0x152441d88c115a6 0x2de42e885cb0aaa 0xf1402484131706) (w 0xbac01b850b005a 0x4540818443088a 0xfc429288091386 0x13e40c487e9080e)))))))) (q (q (q (q (q (q (q (w 0x10cc52f848b07fe 0x1b44057805700b2 0x11427584210202 0xa343f389410236) (w 0x3641248121024e 0xa4c0ff800f01b6 0x14000803f021e 0x364124813d002e)) (q (w 0x3c14980db03fe 0x14000803f021e 0x1f9c482800f802e 0x244f28a88806f) (w 0x262c173800f007f 0x2be3f48037002e 0x87c28640d989ea 0x21a057c0d9015e))) (q (q (w 0x9f411440878756 0xa4c0bd8087007e 0x3c3f480d9015e 0x1fa408082e6807f) (w 0x7d401b80171316 0xfc4c380091512 0x212c463403f801e 0x3ec31740878b4e)) (q (w 0x12c30a863701e2 0x96c32640af82b2 0x20c40438b25026a 0x3f43434087815e) (w 0x18ec33b868b0d1e 0x14d41248b2e81b3 0x2c742a782a5026a 0x2bc04380d7038e)))) (q (q (q (w 0xd4a043c01701b2 0x1efc2a7817f0a6a 0x227a057c13501ae 0x43e15381038146) (w 0x56601f8057002e 0x1c943228b1501f5 0x3ee39086db0e3a 0x2fb40b3c22314c9)) (q (w 0x5c20bbc057001e 0x282439d873f08aa 0x25dc2e841718e86 0xffc4ec417b8826) (w 0x2a7c532842502f6 0x5c4007815901b6 0x15c02c80d90da2 0x5ee00b8005007e))) (q (q (w 0x16c07dc40d01f5 0x7d41528249118e 0x21e00b80d9010e 0x21c3748a7d01f5) (w 0x36c54f81ff02f6 0x3c0bb800902b2 0x16406c86d102e2 0x5c002803f00ae)) (q (w 0x21e02b800f17da 0x1a0206cc0170da1 0x1b7c324825b1302 0x16406d87431412) (w 0x15c00b803f02b2 0x58c04340fb81b2 0x5e4051800882e3 0x5de0fd8375054a))))) (q (q (q (q (w 0x2c54392825b1301 0x16406d81710cfa 0x15c00b803f02b2 0x2b4463417b81b2) (w 0x1a1c3ae805b04b6 0x96c4c640ad80b2 0x15542c08abb0466 0x4d416383b50b82)) (q (w 0x36c007817b015a 0x2a7c0ac808700b2 0x15c00b8005007e 0x5dc30a40ad81b2) (w 0x2bc02d804b0c8a 0x3c056864d0c76 0x564043805901b6 0x1b6a043c0d900ae))) (q (q (w 0x16433b81710b42 0x3ec02b8005153e 0x21c3728641007e 0x59c4e54087802e) (w 0x270c04340ad97da 0x1b7a057c0170db6 0x1b7a06cc337082e 0x16b42e380d90676)) (q (w 0x2e5406885510ef2 0x2a6c06d86d10cee 0x13c320803f000a 0x2bc02b80170d7a) (w 0x15c00b8621021e 0xb94056404f807e 0xfc007889f12a2 0x2b60278057002e)))) (q (q (q (w 0xd44051811f0011 0x171c0fd8417054a 0x2f1c53e87790dd2 0x36c36f86d10cee) (w 0x1af4057804f015a 0x15c00b80051536 0x13e043803f001e 0x16fc1da82c1089d)) (q (w 0x2fb40ff82310afe 0x38422640a38932 0xe5c0ff84d50462 0x28c1248bed14ca) (w 0xa94124816b02f2 0x4e400440a383ea 0x13c54f86d10146 0x1402b803f010e))) (q (q (w 0x13e080800f002e 0xa9c01f80170205 0x7f201fc057009e 0x5c0b481530d6e) (w 0xa9c01d80ff054a 0xfc02b800f0d46 0xfc02b8b90809f 0x1a041a4822c810f)) (q (w 0x27ea051c6870d16 0x23c42a786df1412 0x84468835101a6 0x2b61ff808b0162) (w 0x171c0d684131411 0x3542a887790ad6 0xf143b988d10092 0x129405180ad0192)))))) (q (q (q (q (q (w 0xffc40a84d5089a 0x14580851f0a36 0x36c0e380590fd2 0x5d4043804f0076) (w 0x46c0ff81fd02e6 0x5c4c580370526 0x3fc15280570662 0xfc00786a3054e)) (q (w 0x27c02583ee809f 0x2b636f8a090c56 0x22e40258bbf0ff9 0x2b8c0c080f0815f) (w 0x15443bc856b035a 0x28c05680af01aa 0xa940e38059002e 0x189a051c2a701b6))) (q (q (w 0x103c38b87210302 0x3542a887790b5a 0xd241b040ad8556 0x2b434586810cfa) (w 0xb04051849f141a 0x144c58037009e 0x36c0e3801700b2 0x7f40ba8331010e)) (q (w 0xa9402b82a701fe 0x25ac007803f0d46 0x3c35182a500ae 0x254c5f64037807e) (w 0xdc0fb84b50012 0x3c35182a5010e 0x2004c03f00ae 0xe0c20d800f89c2)))) (q (q (q (w 0xfe0268ad0806f 0x22027c7f51729 0x1742e740878816 0x40a280628147) (w 0x2b6051800900c7 0x312031c0a300c5 0x209c01080190bf2 0x173c082851d078a)) (q (w 0xd7400183f111b2 0x1c9434780490e86 0x9ba00cc1970c6e 0x76c2b3803f0586) (w 0x16b45b3876706be 0x1544128824b1076 0x1bb404f89b51436 0x1ae400181ff0412))) (q (q (w 0x1cd400080190e4a 0x65c056870300c6 0x1a3c02480a30c6e 0x6403085ce8033) (w 0x7940ef8a028033 0x15ec5ca40218a46 0x2a8c347403f86ba 0x28e26d800080c7)) (q (w 0x2056c4df0001 0x136400040af89aa 0x31627580008163 0x2064c4ef0001) (w 0x82400040d9871a 0x3864ae800081b7 0x2078c9270001 0x265c00040fb8ed6))))) (q (q (q (q (w 0x4164e780008207 0x2087c99d0001 0x206c000411b93de 0x5661998000823f) (w 0x20b3c9b90001 0x2b0c000417194be 0x5d6594800082e7 0x20bbc3e10001)) (q (w 0x1ac0004179964e 0x10e021800080d7 0x20bdc2d50001 0x20840004045808a) (w 0x6061ea800082ff 0x2029c0530001 0xa4000412b8256 0x65e26380008053))) (q (q (w 0x2089c1130001 0x22b40004095812a 0x5160a280008337 0x20abc1570001) (w 0x2ffc311400197ca 0x12c40b284ac8347 0x6ae1ad88aa82cb 0x1b5a0d8c2b70e89)) (q (w 0xdbc31041b38012 0x1744053814b0db6 0x2440584170dae 0x202432d817501c6) (w 0xffc1a886e3080e 0x1b6c4978620814f 0x1554371837106ee 0x52c05386e88297)))) (q (q (q (w 0x196c07184150ba2 0x19dc1a884071012 0x5fa053c6e307fe 0x1dcc05388090602) (w 0x235a053c6df0dc6 0xc5a0a5cbc9079e 0x6d602181610646 0x196c33b80e30dbd)) (q (w 0x6e61c180a2836f 0x6ee0bc81750979 0x2bc0dd800b0009 0x12441158a5b0a36) (w 0x9aa0e0c1291012 0x161c00587ed03fe 0x8ac37a855302b6 0x6b4025867882b7))) (q (q (w 0x13ec2f0845d026a 0x1e1c37b86990aae 0x9640d1824f0a76 0x4742e885c904aa) (w 0x6240ad83cd00ee 0x2c92025c22b00b2 0x27c5d8812f118a 0x138c02586370d1e)) (q (w 0x6743e180590a36 0x7cc0f881e1090e 0x49c11584a7038e 0xffc24881290242) (w 0x73c293404b85d6 0x1c9431b815506ba 0x8845c9823482ab 0xcf4005865503fe))))))) (q (q (q (q (q (q (w 0x177c2ee85810b7e 0x114c18283090702 0x1c0c0aa8379098a 0x1c94163822b0516) (w 0x1b543ae8b250012 0x1409081270e86 0x126424e849b0456 0xce20aac49112ae)) (q (w 0x10f424184530d7e 0x15f42d685db1772 0xb1c00581ff045e 0x1cf438b8a090e76) (w 0x13120adc22b0aa6 0x15fc22987db12c6 0x67612a87c70f4a 0x1540d784850df9))) (q (q (w 0x93c11a8bb90132 0x47429d85810bae 0x1dc27185d10b8e 0x1bbc34c863d0a36) (w 0x2c0ff819d0dee 0x4d41e683ff0312 0x12444ab849d00b2 0x15616381291012)) (q (w 0x259c04ccad70239 0x3dc04c41898bde 0x15433386fb04aa 0x2402c815b0312) (w 0x126c24e849902aa 0x8ac002804b12ae 0x20241ff849101e2 0x21bc55b404b8252)))) (q (q (q (w 0x21e43e280b510b6 0x1640e381f30f86 0x131424d849d03fe 0x64c4a7808b13d6) (w 0x22340bc81750376 0x704025840b02c2 0x1244094822b1012 0x5c4248851f0812)) (q (w 0x4c117404b8922 0x2f5403940138462 0xd6c1ae86e90c42 0x277437440558dc6) (w 0xc5c069849b0a9e 0x5e422686e50a4a 0x11437681b107da 0xf1404584e3036e))) (q (q (w 0x19dc0b380fb020a 0xf0c34b80a5004e 0x2232013c1610816 0x104c20485d112f2) (w 0x19dc0ac83c50dbe 0x58420581b70d2e 0x22aa04cc3ff0dc6 0x1b6c36f832900aa)) (q (w 0xf1408287af057e 0x56416b82dd003e 0xc341608697028a 0x46c04c8043004e) (w 0x9e37181b70326 0x15618b89cd107d 0x9c0b0840b0199 0x24ac10086e88133))))) (q (q (q (q (w 0x20fc4ca81b10db6 0x239c1a8842100aa 0x34c3bc86df0b8e 0x26404580a50cee) (w 0x6dc0a28159078a 0x1a5c2058161004e 0x266371880900ab 0x222c57f8a7d0d79)) (q (w 0x9c0db81150cee 0x5e41e286db0dbe 0x26415b888d0116 0x1b8c0b0840b00aa) (w 0x275c35e40998dd2 0x51444586211562 0x19dc08a807501aa 0x102c36d809914b6))) (q (q (w 0x17442aa802702c2 0xf140db86df0826 0x45203ac05507fe 0x9c205815f028a) (w 0x1d402a86e30ee6 0x1d601380751486 0x9c37189690841 0x9e03a80fb00aa)) (q (w 0xafa02acaa10e2d 0x1fa41ee40758fd2 0x1e3f480068133 0x2512066c7e907b5) (w 0x1fa408140f18fd2 0x40e3f4877281f7 0x183a082c7e907c9 0x1fa443541298fd2)))) (q (q (q (w 0x56e3f48a2c82ab 0x21720afc7e91455 0x1fa451741758fd2 0x6263f4832082f3) (w 0x5ea0cec7e917a9 0x1fa41bb417b8fd2 0x6b63f48a8e8347 0x31a0dbc7e91405)) (q (w 0x1fa403640c78fd2 0x51e3f4814680db 0x61a010c7e90041 0x7fc08f40938126) (w 0x61e27180a2823f 0x215a0ddc5531249 0x27c57441c189c6 0x21c35b41c78e0e))) (q (q (w 0x9417c8b12810f 0x50441480f50386 0x4e4063804b02f2 0x965b384990006) (w 0x231a07ac0ef0e11 0x144c36880dd00b6 0x102c000803b0cf6 0x16400181ff0d6e)) (q (w 0x21c1158705004a 0x54438340259386 0x5061e68708810f 0xd44229815d0c49) (w 0xcfc19c8439009a 0x2ba42de85ad0bb6 0xacc15782ad013e 0x136012870b0e0e)))))) (q (q (q (q (q (w 0x16bc1578b2d0cf5 0x1b0409a843f0bba 0x9438582ad0566 0x2624026867a82a3) (w 0x2d2c003404d893a 0x1f14063804b00c2 0x1c1424e80030272 0x9543774007809a)) (q (w 0x130c0b981f70e26 0x123c0ba807508e2 0x1c1424d8095021e 0x8bc094824902a2) (w 0xc09c81ff0096 0x4d421f85df0b02 0x9438580070d82 0x19ea003c2b3055a))) (q (q (w 0x1c3c37787bd01ea 0x1c140358086804b 0xac415782ad0ee2 0x22c38487130e1e) (w 0x1fb430985b90462 0x92026c1ff000e 0x13e412a804d0b0e 0xa22012c0070dde)) (q (w 0x119c0b9817f020a 0x29940d684090242 0x9438980c5007a 0x1c00181390456) (w 0x12b406288a4804b 0x8bc23f87130492 0x16042f587b70f8e 0x10fc2ef85d70a76)))) (q (q (q (w 0xab4012870b026a 0x1c3c37781d10566 0x9600181ff000e 0x13615982ad10c1) (w 0x9636080250e19 0xabc15687710e11 0xf14466870880d7 0x101c204817b07fe)) (q (w 0xab4026870b0052 0x1ac2d585d9055e 0x66a014c0070e1e 0x22c38987a7078a) (w 0x59c11a804509c6 0x160400181ff02c2 0x108409a804d0bbe 0xa4382849f0e16))) (q (q (w 0xacc15685230012 0x22014c0070e1e 0x1b0401480459312 0x5041d84025804a) (w 0xa638382b1055a 0xa200ac0150049 0xa638989111056 0x1c4c00088170049)) (q (w 0x71c2de85db1222 0xacc15680150cf6 0x56003870f0e16 0x13621080c502cd) (w 0x16ac2ec89110e26 0xabc15687090ee2 0x1c387870b0566 0x2072035c0150e0a))))) (q (q (q (q (w 0x197c3b8835b01ee 0xabc15683ff0e12 0x21c01e8028810f 0xacc15680570dde) (w 0x1c2c01280070e1e 0x1e03580150e0a 0x1740af87c30d65 0x19ec0e281bf0092)) (q (w 0xab43e2814d0522 0x270c38284a1055e 0x1c0018139004a 0x1c0b686d8800f) (w 0xa8400e80d6800f 0x18ea00ac58f0aaa 0x464118401d805e 0xb843e240258a6a))) (q (q (w 0x102c00181610786 0x1a2c071873e8053 0x1e0427f402f8cd6 0x1ae003818280af) (w 0xad2043c0070a5d 0x1c09b4095800e 0x3d60038b8c81c7 0x32059c0070165)) (q (w 0x1c04d400d800e 0x10c1958070800f 0x17a431980ff0896 0xf140a280990e7e) (w 0x7c20f872102b2 0x7e20581610786 0x3ec28e80c9077d 0x584205841307fe)))) (q (q (q (w 0x1cfc2e28159078a 0x19444c987790b8e 0x171400b86e9003e 0x14740e08766803f) (w 0x1cfc20983ff01f6 0x153c3bc87870b8e 0x22c05280d30ca2 0x56401783c5003e)) (q (w 0x171400b86e90cd6 0x23d4056401f8d16 0x104a017c4e30ba2 0x15142e380b7019e) (w 0x14144c9854f0ef2 0x1c60778253011e 0x26e06d80a9048d 0x77c0f2811b10e9))) (q (q (w 0x2f4037842100b2 0x5543198b0d0652 0xb842f48409036a 0x107c1e187210582) (w 0x194405a80a50132 0x1bfc077866b00e2 0xf140a2873f003e 0x222c04d86e902b2)) (q (w 0x1714345840b02c2 0xac0118346803f 0x6e00d80a08047 0x52a015c0ed007d) (w 0xf3c2d0403f81d2 0x1c604f80f280df 0x235a04cc4e30371 0x1fbc150409b879a))))))))) (q (q (q (q (q (q (q (q (w 0x2a61a889428143 0x2b620588b300e9 0x107a05ac1bd00b1 0x22c01440bd814a) (w 0x104c017811c819f 0xc7404a8b88805f 0x1404042808305ee 0x2e420b841310be)) (q (w 0x151c3ed8601016e 0x7fc118857f0fda 0xf6412d8003032e 0x102c0008a9e8107) (w 0x5fc23380e6810b 0x7fc01b4095807a 0xde09a8bb9046a 0x2a65e480a9007d))) (q (q (w 0xbc2e383830a79 0xd4410340b78826 0x5f440685b90173 0x24e2074c2c70a46) (w 0xc1ff81ff0a52 0x28d44cf40b7816e 0x3b629180c71052 0x682054c5230151)) (q (w 0xb040688049028e 0x2a402c80c701da 0x6cc36d80050a46 0x840a340a98816) (w 0x188402c80490043 0x12a405d80b301ae 0x1b9205dc6e10a46 0x2ec37480e90152)))) (q (q (q (w 0xc00481b30a26 0x1bb433b86db0272 0x10340028197010a 0x2a60b6840b0da2) (w 0x7fc05dc5131769 0x102c00280030012 0x2da063c0a902da 0x2a4063868f04b6)) (q (w 0x102c3688005010a 0x96c012408582da 0x16409c80208153 0x3044da8bc70092) (w 0x1c5c29180a90a9e 0x1b7c3a18681081a 0x5b400286d1010a 0x190200dc01b0816))) (q (q (w 0xc0ff80db0176 0x64420586470c76 0x102c004801b0c86 0x161c006401b8002) (w 0x8ca006c5470a72 0x244a00ac015025e 0x26b2042c6210342 0x160400a4087810e)) (q (w 0x102408240158a46 0x18da054c095007a 0xf3409140b7827e 0x1c9205dc68f00fe) (w 0x5f203bc99b00ee 0x30a060c0150b82 0x6c01d80db147a 0xae448802a8187))))) (q (q (q (q (w 0x622010c5230041 0x70c1d3818503ce 0xac09780af038a 0x640108637009e) (w 0xec291880b079a 0x102c002840d0036 0xc0ff81390186 0xd7404d8b948033)) (q (w 0x31e37686210137 0x13c05783571019 0x148c31b802b06ba 0xba015c00303fe) (w 0x143118bff1122 0xc05880af0816 0xed416089e8805f 0x2ffc00a85c1005e))) (q (q (w 0x31c015809b0c46 0x1400d803b0a46 0x6600c80c30816 0xae010805d0d2d) (w 0x86010805d0f89 0x4e400d803b0032 0xffc49c40198006 0x17443f68413005f)) (q (w 0x17bc1e680150462 0x6437887250db6 0x14206801b0076 0xc0ff80c30816) (w 0xac2f486208033 0x6404f86db1016 0x103400d803b0272 0x6620580c3000a)))) (q (q (q (w 0xa5c0eb8b730025 0x195c2c785810436 0x1e641ff85d10fc6 0x18641ae80bb1376) (w 0x4e400181ff0042 0x19dc03f81a7079a 0x1a0c33886790d1e 0x6c01d81a50032)) (q (w 0x30c20580050866 0x153c01080be8027 0x2cfc01281390006 0x1a0438b86df0aa6) (w 0x6c01d80130033 0x24d2009c0c3081a 0xec291818503be 0x4009402b8036))) (q (q (w 0xd742e389ba8027 0x13e04286210c26 0x6044cf80910d2d 0x1b94027802b0842) (w 0x103400d803b0dda 0x4c20580c3000a 0x13e05b875c8057 0x18bc3118bff0181)) (q (w 0x1404f804f0136 0x60400180210816 0x6c01d802b0842 0x13fa015c0c30026) (w 0x170430583b30132 0xf3404f80150842 0x1bc439286db0bde 0x103400d803b0056)))))) (q (q (q (q (q (w 0x30c2058013000a 0x2ec271812a802b 0x8430c835d0f32 0xf3421081390006) (w 0x54347807f034e 0x4c002801b0076 0xec00c80c30816 0x4061840d0036)) (q (w 0x2dac4da4001922a 0x102c00480008027 0x294a00ac6b70003 0x1ac200cc0590002) (w 0x2d9a00dc1070352 0x2abc4dd40218002 0x3e3e2800e8057 0xee4d7847d0355))) (q (q (w 0xf340be82010eb1 0x860108058809f 0x25b202ec0fb0129 0x40b080c501f6) (w 0x31407d83ba810b 0x274a048c00102c2 0x4251834f13aa 0x26600083c2812b)) (q (w 0x222a04dc00107f9 0x40aa40b18002 0x2ee000883e816f 0x2d5a05fc00114d5) (w 0x457240c18002 0x31e00081488187 0x632036c00100d9 0x445940d18002)))) (q (q (q (w 0x35e08a876e8003 0x16206dc1a502a5 0x56c02c406180c2 0x3b60db805881d3) (w 0x2fb2077c1a5029d 0x25402c40f3834a 0x1f6c020820080b3 0x25622a85010c12)) (q (w 0x45a04dc3830135 0xf40b883ff0916 0x1a04345867d007b 0x49407640f78cf2) (w 0xfdc28f40ed8196 0x1640768b5f033e 0x4e400187c500c2 0xa9202cc0cb0332))) (q (q (w 0x2bc412485ef01d2 0x2d2030c71d0e4a 0x3a43e281450162 0x80403040b582c2) (w 0x2da030c5c70c02 0x405680e712e6 0x29428982308003 0x1843f680010116)) (q (w 0x7fc3e28159078a 0x2440708161004e 0x2d4210816709c6 0x404588e480c3) (w 0x2d403086810aa6 0x9c0b080e10122 0x1640cc8421003e 0x18600181ff0272))))) (q (q (q (q (w 0x24a4038830d0135 0x13c1ff875d058e 0x16ec2d685c700ee 0x15443bc80810bde) (w 0x27c4868bb50a9e 0x1154163803a809f 0x1b9436d86e71016 0xee00286e90dda)) (q (w 0x1a3c03f83cd0129 0x13c345867d0d0e 0x1400181ff0076 0xec2a9813c8077) (w 0x55c002800303fe 0x16421080610012 0x1c9201dc16d0082 0xf34347875d00ca))) (q (q (w 0x13e00280e51016 0x1ba2010c0210075 0x64010403b821a 0x860dd86de8033) (w 0x8202cc3670539 0x1429a85bb009e 0x49c01880f280c3 0xde01b83b68063)) (q (w 0x6e084801b0d31 0x24c1e9825b00ad 0x19612f843480af 0x1c65e387fb02f9) (w 0x1de58a85430c89 0x190201bc2c7006d 0x231c5c086df00de 0x1a3c03d833c8127)))) (q (q (q (w 0x18ec3408677157e 0x1bc459086fa812b 0x26e32186790dae 0x2b634080630f1d) (w 0x1bc432180eb007d 0x94c36d403f8dea 0x9437440b58c8a 0x2f1c3c2854f03a2)) (q (w 0x1932012c01900b6 0x14d400c8253006e 0x1b9201bc5d90b76 0xdc36f864100de) (w 0xde00c8bc70a9e 0x8c405f80fb0a25 0xc09c81ff0592 0x153c29a808f00df))) (q (q (w 0x1bc436b86791576 0xfa065c0190c86 0x19e40658005002a 0x8d201fc0dd0032) (w 0x26c09a8513023e 0x14d401f84210df6 0x190c55d808f0a9e 0x6433c86d70de2)) (q (w 0xf4033403f81ba 0x16c042801f03a2 0x33c012403d8032 0x19e01e85130276) (w 0x198204dc1191261 0x1c8404287250106 0x191436d808f0136 0x6403387190e2e))))))) (q (q (q (q (q (q (w 0x24943de86e880cf 0x31606286168197 0x31412480150195 0x1bb2065c0050032) (w 0x1e6c24c86410172 0x2a7c0108025124a 0x161c2e380cb0a26 0x153c3bc81ff0a6a)) (q (w 0x1400c8bc70016 0x26c00a87208043 0x1b4401086450db6 0xfc06e801900ce) (w 0x2f1c400806e8043 0x58400840678032 0x108407080670116 0x37401f803d0042))) (q (q (w 0x23c4c0403d804e 0x191436d8b15016a 0xfc06e8019007a 0x7fc049403d8042) (w 0x6402d80370016 0x3201bc6d1000a 0x4c2bf87ed00a2 0x2c5405a805500ee)) (q (w 0x1c6434e86450db6 0xf400286d1006e 0xfc06e80190042 0x3dc056801e801b) (w 0x19f406e8019002a 0x18ec01f867704a6 0xbc00e4013801a 0x2143ed868f00c6)))) (q (q (q (w 0x8cc345857f0fda 0x18ec34082530136 0x244008401d8032 0x5dc07080030592) (w 0x4d400e808b0842 0x37400c80130d0e 0x4e006803f0cee 0x12c16780150129)) (q (w 0x14368809b0d16 0x3431d86770026 0x640cb80dd007e 0x3f4381400d82da) (w 0x190c36b86ff0df6 0x23407a84cc8027 0x19341d983950f0a 0x4d43f080a10d0e))) (q (q (w 0xec1188233164a 0x1fb42dc87870036 0x161c2c487790f26 0x4c36881d10f7a) (w 0x3200dc0050a26 0x86026801d9386 0x11541ec860b0a01 0x1bec381808f12ee)) (q (w 0x19e432186d70dea 0x3419a80c70a26 0x440458230805f 0x7fc01381610fda) (w 0xbc3de80030b0e 0xcd406385130032 0x10840708021001a 0x342bb801f003a))))) (q (q (q (q (w 0x2acc12680f0803b 0xa240b5811305a2 0x3419a80c7018a 0x1972010c01d00fa) (w 0x1b5c37a87030106 0xcd406386f70c86 0x2c0ff88e4805f 0x1b7c05986ec8017)) (q (w 0x6437086410dd2 0x26c3454037832e 0xbc01b800b0c76 0x144c00c86d1000a) (w 0xcd4063801d0042 0x10840ab4021801a 0x237201bc021005f 0x73450983950436))) (q (q (w 0xf4c03d80570392 0x1d9c571836d00b2 0x1ba4328874b0d62 0x144c009801b0d16) (w 0x1400c8021006e 0x3419a80c7003a 0x3740068163032e 0xd440608620801b)) (q (w 0xd1c08180428027 0x33416e8145062a 0x5840c980bf0f8a 0xa4a00dc335018e) (w 0x2c4077844d015e 0x125c18280ab028a 0x6c41f6878d0772 0x58405f81010022)))) (q (q (q (w 0x64018812d002e 0x2402e818f0192 0x4600680450932 0x125c023814500e5) (w 0x6743e281a30362 0x64c08080bf0096 0x5c0b0802702ce 0x1f9c096800901c2)) (q (w 0x1084006804500a6 0x11400c80111572 0x108400d401d801a 0x34a00dc00d0012) (w 0x2c9411a857f0a72 0x217a010c0170032 0x1e72018c25b13f2 0x84018864d032a))) (q (q (w 0x584000808b03fe 0x34004842101c2 0xc434740218006 0x22c1e280210c76) (w 0x5840ff8001017e 0x1084070801f0006 0x63c27180170012 0x11424d80110036)) (q (w 0x24013800d003a 0x36020800d002e 0x2ac40e88aaf0215 0x1bb437486db0dca) (w 0x2c92008c6d70dbe 0x2a4006401784aa 0x11fc2fa81648037 0x169c5d3824b0316)))))) (q (q (q (q (q (w 0x74404f8a1b0faa 0x1f6c2998006803b 0x1634128824b091a 0x27c14f88710d56) (w 0x6e00d802e800f 0x7e00681430051 0x3441b4805f0c45 0x1a6c04f890d11ce)) (q (w 0xf3453e86f1093e 0x6400f8005013e 0x7e37a86ff0e06 0x3401480a50f89) (w 0x1ae402d801c8043 0x22d442c82550bde 0x27c00181ff03a2 0x1c840408024805f))) (q (q (w 0x27c00c8433005e 0xf2c41d8b9e804b 0x243447380070aa2 0x12405d83510cde) (w 0x1d4c35c801d03a2 0x94412582550102 0x127c00580d710b2 0x84002809f004a)) (q (w 0xc0ff80190866 0x27c0148004800f 0x154c0e888b50116 0xc0ff80070e7e) (w 0x1e00d801f0032 0x2e558879f0055 0x4e4dd88a90025 0x29c06484e50261)))) (q (q (q (w 0x22dc05d806d06a2 0x172c5d3883b0092 0x1ba406b80130ba2 0x9c002800b093e) (w 0x9c40580190dda 0x1c00d86df0dae 0x2e0e888b4800f 0x2003c015000d)) (q (w 0x6401c80138116 0x1a6a00ec1ff02c2 0x743788143083e 0x3400c86fb026a) (w 0x5c463401d82c2 0x239200bc05b0072 0x7fc00c80170bde 0x58400984210326))) (q (q (w 0x64c00e842101c2 0x1c00d842101c2 0x4c05e87c48027 0x108400681610326) (w 0x2ebc11a4013800e 0x4d400181ff002f 0x7604f80190df6 0x5a00fc0f901bd)) (q (w 0x7fc04f8019164a 0x9545da40178006 0x7400181ff002e 0x6c0038013000a) (w 0x24ec2e480f88027 0x5e002804f00c2 0xc442c3806501c5 0x1acc32d87790392))))) (q (q (q (q (w 0x1b5c37080d516ee 0x25c1638ab10dce 0x1bb436f86db00e2 0x6400386e50036) (w 0x760098027000a 0x1acc3e58311010d 0x4cc00e825f00d6 0x1b9c36b86e10d2a)) (q (w 0x25c04e82c71562 0x1bb436f86db00e2 0x6400386e50036 0x760098027000a) (w 0x131406185170145 0xe0c229819d0346 0x1a400b87a50c42 0x202c37686df0dae))) (q (q (w 0x43c37286db058e 0x9c002801b0022 0x1c21080190026 0x7400181ff0272) (w 0x10fc241833e8023 0x15a42b685d90b5e 0x98c12f806b035e 0x1b5c370801d0022)) (q (w 0x2741638ab10dce 0x1b7c36d8071012e 0x1c372801b0dda 0x4c01380050032) (w 0x5e1c188bc8023 0x153c3c3818700f1 0x8e4039401d81a6 0x36c01181690242)))) (q (q (q (w 0x8600680330032 0xba200bc0170039 0x3406c83e90112 0xc540878074803b) (w 0xb4169801d016e 0xcc01080170116 0x9241a8862113be 0x11543c4816f11b6)) (q (w 0x1b7c210800d0032 0x202c00286e50dda 0xc3e28139004e 0x5c0b186e8802f) (w 0x4c00d86d7000e 0x22c00540078022 0x6400a80290d16 0x54345400b8cee))) (q (q (w 0xf3400c867d0f1e 0x1e1c268844e8023 0x1ef401a8589025e 0x4c0b1868a8027) (w 0x4424f858505be 0x19dc00c800b000a 0x294007400b83fe 0x43c00681610002)) (q (w 0x141e6801e8003 0x1f1c2bf87db0002 0x2c2108687026a 0x19dc00c800303fe) (w 0x1a04347807f0cf2 0x24540b6801b000e 0x4443e282928007 0x2941708098800b)))))))) (q (w 0x240068161000a 0x400440058006 0x284210006 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h55 h59 h61 h77 h93 h94 h95 h97 h109 h112 h117 h123 h125 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u78 := (R u109 (R u93 (R u77 Z654 77) 93) 109)
  have u79 := (R u109 (R u93 (R u77 Z660 77) 93) 109)
  have u73 := (R u109 (R u93 (R u77 Z663 77) 93) 109)
  have u69 := (R u109 (R u93 (R u77 Z664 77) 93) 109)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568214 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1251,Z2342,Z3858⟩,⟨(R u1 Z426 1),Z1437,Z2710,(R (R Z3972 u79 79) u112 112)⟩,⟨(R (R (R Z825 u78 78) u79 79) u112 112),(R u98 Z1837 98),(R (R Z3096 u59 59) u64 64),Z4076⟩,⟨Z1027,(R Z2062 u112 112),Z3579,Z1027⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1322 82),(R (R Z2537 u97 97) u117 117),Z3901⟩,⟨Z532,(R (R Z1631 u31 31) u64 64),(R u127 Z2850 127),Z3995⟩,⟨(R u82 Z906 82),(R u34 Z1923 34),(R u126 (R (R Z3228 u94 94) u125 125) 126),Z4110⟩,⟨(R u82 Z1121 82),(R u98 Z2151 98),Z3644,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1389 u95 95) u123 123),Z2621,Z3923⟩,⟨Z610,Z1746,(R Z2909 u128 128),Z4020⟩,⟨Z950,Z1987,Z3395,(R Z4138 u112 112)⟩,⟨(R Z1179 u95 95),(R Z2221 u123 123),Z3724,(R Z1179 u95 95)⟩⟩,⟨⟨Z345,Z1411,Z2678,(R Z3949 u78 78)⟩,⟨Z780,Z1792,(R (R Z2964 u123 123) u125 125),Z4042⟩,⟨(R u18 Z983 18),Z2025,Z3498,(R Z4159 u117 117)⟩,⟨Z1212,Z2258,Z3794,Z1212⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R u93 Z1274 93),(R u126 (R u109 Z2363 109) 126),Z3863⟩,⟨(R (R (R Z510 u66 66) u73 73) u78 78),Z1441,(R Z2723 u55 55),(R (R Z3976 u79 79) u117 117)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1841 98),Z3117,(R Z4085 u112 112)⟩,⟨Z1076,(R u109 Z2091 109),Z3616,Z1076⟩⟩,⟨⟨(R u65 Z129 65),(R Z1337 u94 94),(R u34 (R u18 Z2561 18) 34),Z3907⟩,⟨Z558,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2878,Z4004⟩,⟨(R u82 Z912 82),(R u98 Z1938 98),Z3318,Z4116⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2160 98),Z3680,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z300,Z1394,(R Z2642 u123 123),(R Z3931 u112 112)⟩,⟨Z615,Z1764,(R u61 Z2917 61),Z4026⟩,⟨Z960,Z2007,Z3439,(R Z4144 u117 117)⟩,⟨Z1184,Z2226,Z3760,Z1184⟩⟩,⟨⟨Z363,Z1421,Z2682,(R (R Z3956 u78 78) u117 117)⟩,⟨Z784,(R Z1796 u97 97),(R Z2990 u62 62),Z4046⟩,⟨(R u82 Z997 82),Z2031,Z3539,Z4165⟩,⟨Z1216,(R Z2270 u112 112),Z3823,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1293 18),(R (R Z2456 u47 47) u64 64),Z3875⟩,⟨Z519,(R u93 (R u77 Z1490 77) 93),(R u126 Z2794 126),Z3981⟩,⟨(R u82 (R u65 Z862 65) 82),Z1868,(R (R Z3122 u123 123) u128 128),Z4097⟩,⟨(R u18 Z1093 18),(R (R Z2114 u73 73) u97 97),Z3620,(R u18 Z1093 18)⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),(R Z3913 u117 117)⟩,⟨(R (R Z564 u73 73) u79 79),(R u34 (R u1 Z1668 1) 34),(R (R Z2883 u55 55) u64 64),Z4009⟩,⟨Z922,(R u98 Z1949 98),Z3327,Z4120⟩,⟨Z1156,(R (R Z2191 u47 47) u59 59),Z3688,Z1156⟩⟩,⟨⟨Z314,Z1399,(R Z2646 u123 123),Z3936⟩,⟨(R (R Z746 u13 13) u47 47),Z1778,(R u61 Z2931 61),Z4030⟩,⟨Z964,Z2011,Z3464,Z4148⟩,⟨Z1191,Z2231,Z3764,Z1191⟩⟩,⟨⟨Z401,Z1426,Z2692,(R Z3961 u79 79)⟩,⟨Z789,(R u34 Z1811 34),(R u126 Z2998 126),Z4067⟩,⟨(R u82 Z1007 82),Z2043,Z3553,(R u82 Z1007 82)⟩,⟨Z1223,(R u109 (R u77 Z2306 77) 109),Z3830,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1305 18),(R Z2461 u64 64),(R Z3897 u79 79)⟩,⟨Z528,Z1606,(R u127 Z2837 127),Z3987⟩,⟨(R u18 (R Z900 u2 2) 18),Z1905,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4106⟩,⟨(R u82 Z1108 82),(R u34 Z2131 34),Z3637,(R u82 Z1108 82)⟩⟩,⟨⟨Z176,Z1370,(R (R Z2615 u55 55) u59 59),(R Z3918 u78 78)⟩,⟨Z590,(R u98 Z1736 98),Z2898,Z4013⟩,⟨Z940,(R (R Z1979 u47 47) u55 55),Z3337,(R Z4134 u112 112)⟩,⟨Z1168,Z2205,Z3716,Z1168⟩⟩,⟨⟨Z318,Z1403,Z2664,(R Z3943 u78 78)⟩,⟨(R (R (R Z750 u13 13) u31 31) u47 47),Z1782,Z2958,Z4036⟩,⟨Z970,Z2017,Z3489,Z4154⟩,⟨Z1200,Z2242,Z3787,Z1200⟩⟩,⟨⟨Z405,Z1430,Z2699,(R Z3966 u79 79)⟩,⟨Z795,(R u98 Z1826 98),Z3071,Z4072⟩,⟨(R u82 Z1011 82),Z2056,Z3572,(R u82 Z1011 82)⟩,⟨Z1227,(R u109 (R u77 Z2315 77) 109),Z3847,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1260 u29 29),Z2344,Z3860⟩,⟨Z471,Z1438,(R u61 Z2717 61),(R Z3973 u79 79)⟩,⟨(R (R (R Z826 u78 78) u79 79) u112 112),(R u98 Z1838 98),Z3111,Z4077⟩,⟨Z1039,Z2064,Z3582,Z1039⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1323 82),(R (R Z2539 u97 97) u117 117),Z3903⟩,⟨Z546,Z1649,(R u127 Z2852 127),Z3996⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),(R u127 Z3260 127),Z4111⟩,⟨(R Z1126 u94 94),(R u98 Z2154 98),Z3649,(R Z1126 u94 94)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1390 u95 95) u123 123),Z2632,Z3925⟩,⟨Z612,Z1751,(R Z2910 u128 128),Z4022⟩,⟨Z951,Z2000,Z3397,(R Z4139 u112 112)⟩,⟨(R Z1180 u95 95),(R Z2222 u123 123),Z3745,(R Z1180 u95 95)⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z1412,Z2679,(R Z3950 u78 78)⟩,⟨Z781,(R Z1793 u97 97),Z2965,Z4043⟩,⟨(R u18 Z984 18),Z2026,Z3500,(R Z4160 u117 117)⟩,⟨Z1213,Z2259,Z3799,Z1213⟩⟩⟩,⟨⟨⟨Z88,(R Z1285 u73 73),(R u127 (R u109 Z2420 109) 127),Z3864⟩,⟨Z512,Z1442,Z2753,(R Z3977 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1850,(R (R Z3118 u123 123) u128 128),Z4091⟩,⟨(R u18 Z1081 18),Z2093,Z3617,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1341,(R u98 (R u82 Z2577 82) 98),(R Z3909 u112 112)⟩,⟨(R (R Z559 u73 73) u79 79),(R (R Z1657 u95 95) u128 128),(R (R Z2880 u55 55) u64 64),Z4006⟩,⟨(R u82 Z914 82),(R u98 Z1942 98),Z3319,Z4117⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2161 98),Z3683,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z308,Z1395,Z2643,Z3933⟩,⟨Z616,Z1768,(R u61 Z2918 61),Z4027⟩,⟨Z961,Z2008,Z3460,Z4145⟩,⟨Z1186,Z2228,Z3761,Z1186⟩⟩,⟨⟨Z377,Z1423,Z2683,(R Z3957 u78 78)⟩,⟨Z785,Z1799,(R u126 Z2992 126),Z4047⟩,⟨(R u82 Z998 82),Z2034,Z3540,(R u82 Z998 82)⟩,⟨Z1217,(R Z2271 u112 112),Z3826,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1297 18),(R (R Z2458 u47 47) u64 64),Z3881⟩,⟨Z522,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z2795,Z3982⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1877 u45 45),(R Z3123 u128 128),Z4099⟩,⟨(R u18 Z1094 18),(R u34 Z2122 34),Z3632,(R u18 Z1094 18)⟩⟩,⟨⟨Z172,(R (R Z1366 u31 31) u59 59),Z2594,Z3914⟩,⟨Z565,(R u34 (R u1 Z1669 1) 34),(R (R Z2884 u55 55) u64 64),Z4010⟩,⟨Z924,(R u98 Z1950 98),Z3328,Z4121⟩,⟨Z1158,(R (R Z2193 u47 47) u59 59),Z3690,Z1158⟩⟩,⟨⟨Z315,Z1400,Z2647,Z3937⟩,⟨(R (R (R Z747 u13 13) u31 31) u47 47),Z1779,Z2946,Z4031⟩,⟨Z965,Z2013,Z3465,Z4149⟩,⟨Z1192,Z2233,Z3765,Z1192⟩⟩,⟨⟨Z402,Z1427,Z2693,(R Z3962 u79 79)⟩,⟨Z790,(R u34 Z1813 34),(R u126 Z3003 126),Z4068⟩,⟨(R u82 Z1008 82),Z2044,Z3559,(R u82 Z1008 82)⟩,⟨Z1224,(R u109 Z2307 109),Z3831,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1306 18),Z2488,Z3898⟩,⟨Z529,Z1617,(R u127 Z2840 127),Z3988⟩,⟨(R u82 Z901 82),(R u34 Z1910 34),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z4107⟩,⟨(R u82 Z1109 82),(R u34 Z2134 34),Z3639,(R u82 Z1109 82)⟩⟩,⟨⟨Z184,Z1375,(R (R Z2616 u55 55) u59 59),(R Z3919 u79 79)⟩,⟨Z597,(R u98 Z1737 98),Z2901,Z4014⟩,⟨Z941,(R (R Z1982 u47 47) u55 55),Z3339,(R Z4135 u112 112)⟩,⟨Z1171,(R Z2217 u123 123),Z3719,Z1171⟩⟩,⟨⟨Z320,Z1404,Z2665,(R Z3944 u78 78)⟩,⟨Z777,Z1789,(R (R Z2959 u123 123) u125 125),Z4038⟩,⟨(R u18 Z971 18),Z2019,Z3493,Z4155⟩,⟨Z1202,Z2252,Z3789,Z1202⟩⟩,⟨⟨(R u1 Z414 1),Z1432,(R u61 Z2705 61),(R Z3967 u79 79)⟩,⟨Z796,(R u98 Z1827 98),(R (R Z3092 u59 59) u64 64),Z4073⟩,⟨(R u82 Z1012 82),(R Z2058 u112 112),Z3575,(R u82 Z1012 82)⟩,⟨Z1228,(R u109 (R u77 Z2320 77) 109),Z3848,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u93 Z1262 93),(R (R Z2354 u45 45) u62 62),Z3861⟩,⟨Z472,Z1439,(R u61 Z2718 61),(R Z3974 u79 79)⟩,⟨(R (R (R Z827 u78 78) u79 79) u112 112),(R u98 Z1839 98),Z3112,Z4079⟩,⟨(R u93 Z1051 93),Z2080,Z3613,(R u93 Z1051 93)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1329 82),(R u34 (R u18 Z2551 18) 34),Z3904⟩,⟨Z547,(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2855 u117 117),(R Z3999 u112 112)⟩,⟨(R u82 Z909 82),(R u98 Z1936 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4112⟩,⟨Z1129,(R u98 Z2157 98),Z3651,Z1129⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),(R (R Z1392 u95 95) u123 123),Z2633,Z3928⟩,⟨Z613,Z1754,(R Z2911 u128 128),Z4023⟩,⟨Z952,Z2005,Z3434,Z4142⟩,⟨(R Z1181 u95 95),Z2223,Z3756,(R Z1181 u95 95)⟩⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z1413,Z2680,(R (R Z3952 u78 78) u112 112)⟩,⟨Z782,(R Z1794 u97 97),Z2968,Z4044⟩,⟨(R u18 Z985 18),Z2028,Z3506,Z4162⟩,⟨Z1214,Z2265,Z3800,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1288,(R u127 (R u109 Z2422 109) 127),Z3866⟩,⟨Z513,Z1444,Z2757,(R Z3978 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1852,(R (R Z3119 u123 123) u128 128),(R Z4093 u117 117)⟩,⟨(R u18 Z1083 18),(R u109 Z2096 109),Z3618,(R u18 Z1083 18)⟩⟩,⟨⟨Z139,Z1349,(R u98 (R u82 Z2583 82) 98),Z3910⟩,⟨(R (R Z560 u73 73) u79 79),(R u34 (R u1 Z1663 1) 34),(R (R Z2881 u55 55) u64 64),(R Z4007 u117 117)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1943 98),Z3324,Z4118⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2163 98),Z3684,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z309,Z1397,(R Z2644 u123 123),Z3934⟩,⟨Z617,Z1769,(R u61 Z2919 61),Z4028⟩,⟨Z962,Z2009,Z3462,Z4146⟩,⟨Z1187,Z2229,Z3762,Z1187⟩⟩,⟨⟨Z378,Z1424,Z2690,(R Z3958 u78 78)⟩,⟨Z786,(R u34 Z1800 34),Z2995,Z4048⟩,⟨(R u82 Z999 82),Z2040,Z3542,(R u82 Z999 82)⟩,⟨Z1218,(R Z2275 u112 112),Z3828,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1299 18),(R (R Z2459 u47 47) u64 64),Z3895⟩,⟨Z524,Z1512,(R u126 Z2799 126),Z3983⟩,⟨(R u82 (R u65 Z866 65) 82),(R u109 Z1880 109),(R u63 (R u61 Z3135 61) 63),Z4103⟩,⟨(R u18 Z1095 18),(R u34 Z2125 34),Z3633,(R u18 Z1095 18)⟩⟩,⟨⟨Z173,(R (R Z1367 u31 31) u59 59),Z2597,Z3915⟩,⟨Z574,(R u34 (R Z1729 u2 2) 34),Z2889,Z4011⟩,⟨Z935,Z1958,Z3333,Z4122⟩,⟨Z1159,(R (R Z2195 u47 47) u59 59),Z3697,Z1159⟩⟩,⟨⟨Z316,Z1401,Z2652,Z3938⟩,⟨(R (R (R Z748 u13 13) u31 31) u47 47),Z1780,Z2947,Z4032⟩,⟨Z966,Z2014,Z3467,Z4150⟩,⟨Z1197,Z2235,Z3773,Z1197⟩⟩,⟨⟨Z403,Z1428,Z2696,(R Z3963 u79 79)⟩,⟨Z792,(R u34 Z1814 34),(R u126 Z3004 126),(R Z4070 u112 112)⟩,⟨(R u82 Z1009 82),Z2047,Z3560,(R u82 Z1009 82)⟩,⟨Z1225,(R u109 (R u77 Z2309 77) 109),Z3832,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1308 18),Z2512,Z3899⟩,⟨Z530,(R (R Z1629 u31 31) u64 64),(R u127 Z2841 127),Z3993⟩,⟨(R u82 Z902 82),(R u34 Z1916 34),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z4108⟩,⟨(R u82 Z1114 82),(R u34 Z2137 34),Z3641,(R u82 Z1114 82)⟩⟩,⟨⟨Z185,Z1381,(R (R Z2619 u55 55) u59 59),Z3921⟩,⟨Z598,(R u98 Z1739 98),(R Z2906 u128 128),Z4017⟩,⟨Z948,(R (R Z1983 u47 47) u55 55),Z3341,(R (R Z4136 u112 112) u117 117)⟩,⟨(R Z1176 u95 95),Z2218,Z3721,(R Z1176 u95 95)⟩⟩,⟨⟨Z332,Z1406,Z2670,(R Z3946 u78 78)⟩,⟨Z778,Z1790,(R (R Z2960 u123 123) u125 125),Z4039⟩,⟨(R u18 Z972 18),Z2020,Z3495,Z4156⟩,⟨Z1210,Z2253,Z3791,Z1210⟩⟩,⟨⟨(R u1 Z420 1),Z1433,(R u61 Z2708 61),(R Z3969 u79 79)⟩,⟨Z797,(R u98 Z1828 98),(R (R Z3093 u59 59) u64 64),(R Z4074 u117 117)⟩,⟨Z1021,(R Z2059 u112 112),Z3577,Z1021⟩,⟨Z1231,(R (R u109 Z2323 109) u125 125),Z3849,Z1231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u93 Z1268 93),(R u126 (R u109 Z2361 109) 126),Z3862⟩,⟨(R (R (R Z507 u66 66) u73 73) u78 78),Z1440,(R u61 Z2720 61),(R Z3975 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1840 98),Z3113,Z4081⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z2089 u45 45),Z3614,(R (R Z1072 u69 69) u117 117)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1334 82),(R u34 (R u18 Z2557 18) 34),Z3906⟩,⟨Z548,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2859,(R Z4000 u112 112)⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),Z3317,(R Z4115 u112 112)⟩,⟨Z1135,(R u98 Z2158 98),Z3670,Z1135⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),(R (R Z1393 u95 95) u123 123),(R Z2641 u123 123),Z3929⟩,⟨Z614,Z1763,Z2912,(R Z4025 u112 112)⟩,⟨Z953,Z2006,Z3437,(R Z4143 u117 117)⟩,⟨Z1182,Z2224,Z3758,Z1182⟩⟩,⟨⟨Z353,Z1418,Z2681,(R Z3955 u78 78)⟩,⟨Z783,(R Z1795 u97 97),Z2969,(R Z4045 u117 117)⟩,⟨(R u18 Z986 18),Z2029,Z3536,Z4163⟩,⟨Z1215,Z2269,Z3803,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u18 Z1290 18),(R u127 Z2425 127),Z3868⟩,⟨Z518,Z1446,(R u126 Z2793 126),(R Z3979 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1855,(R (R Z3120 u123 123) u128 128),Z4095⟩,⟨(R u18 Z1087 18),(R u109 Z2102 109),Z3619,(R u18 Z1087 18)⟩⟩,⟨⟨Z141,(R (R Z1363 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),Z3912⟩,⟨(R (R Z561 u73 73) u79 79),(R u34 (R u1 Z1666 1) 34),(R Z2882 u55 55),(R Z4008 u117 117)⟩,⟨Z917,(R u98 Z1948 98),Z3325,(R Z4119 u117 117)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2170,Z3686,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z310,Z1398,(R Z2645 u123 123),(R Z3935 u117 117)⟩,⟨Z690,Z1777,Z2922,(R Z4029 u117 117)⟩,⟨Z963,Z2010,Z3463,Z4147⟩,⟨Z1190,Z2230,Z3763,Z1190⟩⟩,⟨⟨Z400,Z1425,Z2691,(R Z3959 u78 78)⟩,⟨Z787,(R u34 Z1802 34),(R u126 Z2997 126),Z4065⟩,⟨(R u82 Z1000 82),Z2041,Z3543,(R u82 Z1000 82)⟩,⟨Z1222,(R u109 Z2303 109),Z3829,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1303 18),(R (R Z2460 u47 47) u64 64),(R Z3896 u78 78)⟩,⟨Z525,Z1514,(R Z2802 u117 117),Z3984⟩,⟨(R u18 Z891 18),(R (R (R Z1901 u69 69) u97 97) u117 117),(R u126 Z3220 126),(R Z4105 u112 112)⟩,⟨(R u82 Z1103 82),(R u34 Z2128 34),Z3635,(R u82 Z1103 82)⟩⟩,⟨⟨Z174,Z1369,Z2604,Z3916⟩,⟨Z588,(R u98 Z1735 98),Z2897,Z4012⟩,⟨Z936,Z1959,Z3335,(R Z4133 u112 112)⟩,⟨Z1162,(R (R Z2196 u47 47) u59 59),Z3703,Z1162⟩⟩,⟨⟨Z317,Z1402,Z2653,(R (R Z3940 u78 78) u79 79)⟩,⟨(R (R Z749 u31 31) u47 47),Z1781,Z2948,Z4035⟩,⟨Z967,Z2016,Z3488,(R Z4153 u117 117)⟩,⟨Z1199,Z2240,Z3784,Z1199⟩⟩,⟨⟨Z404,Z1429,Z2697,(R Z3964 u79 79)⟩,⟨Z793,(R u34 Z1815 34),Z3015,Z4071⟩,⟨(R u82 Z1010 82),Z2053,Z3561,(R u82 Z1010 82)⟩,⟨Z1226,(R u109 (R u77 Z2311 77) 109),Z3843,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1316 82),Z2513,Z3900⟩,⟨Z531,(R (R Z1630 u31 31) u64 64),(R u127 Z2849 127),Z3994⟩,⟨(R u82 Z903 82),(R u34 Z1922 34),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),(R Z4109 u117 117)⟩,⟨(R u82 Z1115 82),(R u98 Z2145 98),Z3642,(R u82 Z1115 82)⟩⟩,⟨⟨Z186,(R Z1388 u95 95),(R (R Z2620 u55 55) u59 59),Z3922⟩,⟨Z608,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2907 u128 128),Z4019⟩,⟨Z949,(R (R Z1984 u47 47) u55 55),Z3359,(R Z4137 u112 112)⟩,⟨(R Z1177 u95 95),(R Z2219 u123 123),Z3722,(R Z1177 u95 95)⟩⟩,⟨⟨Z333,Z1407,Z2671,(R Z3947 u78 78)⟩,⟨Z779,Z1791,(R (R Z2961 u123 123) u125 125),(R Z4041 u112 112)⟩,⟨(R u18 Z982 18),Z2021,Z3496,(R Z4158 u117 117)⟩,⟨Z1211,Z2257,Z3792,Z1211⟩⟩,⟨⟨(R u1 Z421 1),Z1436,(R u61 Z2709 61),(R Z3970 u79 79)⟩,⟨Z820,(R u98 Z1836 98),(R (R Z3094 u59 59) u64 64),Z4075⟩,⟨Z1023,(R Z2061 u112 112),Z3578,Z1023⟩,⟨Z1235,Z2329,Z3854,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
