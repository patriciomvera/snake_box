import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2546965 : Store4 := (node (node (node (node (node (lf 155655) (lf 91882494582086001678942224) (lf 16443449557) (lf 3473695)) (node (lf 927820697673220230) (lf 66524279136297) (lf 6510321741) (lf 3277139)) (node (lf 51129505521691) (lf 12953551032) (lf 13282196226605859799080) (lf 1179664)) (node (lf 7046832169) (lf 14832738445) (lf 136905641320629) (lf 123158187999296))) (node (node (lf 11208417415) (lf 102816485367955) (lf 119311441649815) (lf 3408175)) (node (lf 10403111059) (lf 1116998273120780456) (lf 6510338127) (lf 3440993)) (node (lf 1288081172622131214) (lf 47834057990151) (lf 6644391979) (lf 1490998)) (node (lf 102815948431499) (lf 13893181585) (lf 136905574121688) (lf 133055269191766))) (node (node (lf 11476885643) (lf 12148170901) (lf 136903762043093) (lf 3178809)) (node (lf 3691175943) (lf 846779546229620890) (lf 15101272225) (lf 3457387)) (node (lf 123158188531856) (lf 1035945575462789254) (lf 1657395039200706664) (lf 119857237147676)) (node (lf 15906349229) (lf 63227757764691) (lf 25636634718) (lf 136355683172466))) (node (node (lf 5301739535) (lf 1396146674501730326) (lf 12765570287405265141786) (lf 3195205)) (node (lf 3959644179) (lf 103916399599773) (lf 127008828350631) (lf 3449251)) (node (lf 100617059377319) (lf 6107553867) (lf 16443662515) (lf 123157516910646)) (node (lf 11745411214) (lf 133605361344659) (lf 3285391) (lf 11745411214)))) (node (node (node (lf 1204363) (lf 63225610018867) (lf 16443416725) (lf 3195173)) (node (lf 1204243) (lf 11511308765289750364200) (lf 105180088500219139439820828) (lf 3490135)) (node (lf 8117288054694580748428) (lf 630857) (lf 136904835915977) (lf 102264245534736)) (node (lf 15637881001) (lf 1504253957890457670) (lf 136355885252788) (lf 136352327729216))) (node (node (lf 1138699) (lf 837769598330101906) (lf 118761685827734) (lf 3211569)) (node (lf 14161240211) (lf 33539064422427) (lf 778331) (lf 3162467)) (node (lf 4362346525) (lf 12027736546106405347334) (lf 199018181902378) (lf 1753174)) (node (lf 102266125508746) (lf 16175079629) (lf 136904768684216) (lf 131956025983066))) (node (node (lf 86321394720907) (lf 16443187381) (lf 136904298930389) (lf 3391803)) (node (lf 118209782145171) (lf 35738222026781) (lf 194621209362531) (lf 3441009)) (node (lf 1482925) (lf 7047159881) (lf 16175177961) (lf 133051376877596)) (node (lf 26941189349391) (lf 63227757748243) (lf 1056833) (lf 26941189349391))) (node (node (lf 3154239495) (lf 101717107859607) (lf 14698504347) (lf 3342661)) (node (lf 6107389979) (lf 864795044384964764) (lf 127558852591782) (lf 3375485)) (node (lf 100617059360903) (lf 120410416455883) (lf 16309313715) (lf 105565599039546)) (node (lf 35737416622121) (lf 1089990970819895442) (lf 3449251) (lf 35737416622121)))) (node (node (node (lf 2617368583) (lf 63225610002451) (lf 48934106488855) (lf 3326245)) (node (lf 5570224147) (lf 106115288719529) (lf 121510733455517) (lf 3473755)) (node (lf 8117414157133615890572) (lf 1745097) (lf 136904835670185) (lf 119856431841296)) (node (lf 3959791659) (lf 13893198023) (lf 66527500640313) (lf 126457662455886))) (node (node (lf 2885902347) (lf 3825639475) (lf 66526426882133) (lf 3309875)) (node (lf 117108525670547) (lf 1414163272302936090) (lf 1843297) (lf 3424615)) (node (lf 6510092321) (lf 127008023060679) (lf 893005) (lf 1966192)) (node (lf 7315234859) (lf 15101141137) (lf 16242131130) (lf 131956428636256))) (node (node (lf 95118293082253) (lf 9002857885867424759956) (lf 1117015867454554312) (lf 3522875)) (node (lf 117659959222418) (lf 4094124061) (lf 57731273482311) (lf 3359091)) (node (lf 56628003282983) (lf 1777865) (lf 64329148555315) (lf 123156980039726)) (node (lf 1360113478899417102) (lf 12470512453668838203410) (lf 8657969249) (lf 1360113478899417102))) (node (node (lf 96216999387275) (lf 101167352135830) (lf 53332555817037) (lf 3342663)) (node (lf 102814874558603) (lf 35738221944865) (lf 62129454243913) (lf 3473789)) (node (lf 819750800968704134) (lf 119860459298954) (lf 66528306159701) (lf 123157785346106)) (node (lf 62126769446959) (lf 5704933397) (lf 3383707) (lf 62126769446959)))) (node (node (node (lf 4765048839) (lf 11289920815357093109778) (lf 12617996333166656798742) (lf 3326247)) (node (lf 10134659219) (lf 136902151184553) (lf 1008927827197329612) (lf 3342685)) (node (lf 1812127759) (lf 47834058006599) (lf 1117020816129196200) (lf 133050571571216)) (node (lf 3959775243) (lf 16174932173) (lf 13872528070709319761976) (lf 119861129461846))) (node (node (lf 10403029131) (lf 7852204085) (lf 66526963769429) (lf 3424567)) (node (lf 116560313417877) (lf 12685107371) (lf 12987084341976450695200) (lf 3309929)) (node (lf 123708011454621) (lf 127007486173319) (lf 132507057627309) (lf 102265050841116)) (node (lf 12684992683) (lf 1008919579920498832) (lf 1711438234930479164) (lf 133056342933606))) (node (node (lf 1171471) (lf 31339772698647) (lf 50033349713947) (lf 3473729)) (node (lf 3959660571) (lf 106115557187765) (lf 1612345298024710182) (lf 3342709)) (node (lf 56628003266567) (lf 1663051) (lf 1666395641519685682) (lf 105565330604086)) (node (lf 96218677297294) (lf 133604958691475) (lf 3187075) (lf 96218677297294))) (node (node (lf 113811198713999) (lf 35737953558581) (lf 6241869901) (lf 3457359)) (node (lf 120409073868939) (lf 11806492703664571285536) (lf 66528037642313) (lf 3441023)) (node (lf 3288670247) (lf 1679563) (lf 8121131093) (lf 136351925076026)) (node (lf 62125695672337) (lf 14832804051) (lf 3391773) (lf 62125695672337))))) (node (node (node (node (lf 141838208024582) (lf 91882494649641645356941328) (lf 14564368533) (lf 3490079)) (node (lf 1187857) (lf 66524816023605) (lf 53332555702301) (lf 3342675)) (node (lf 51131384569883) (lf 106115490054304) (lf 136905372803303) (lf 85771570872336)) (node (lf 7046897705) (lf 1695823) (lf 136905641074869) (lf 126456722931776))) (node (node (lf 13355901063) (lf 102816619585683) (lf 118211661586583) (lf 3457327)) (node (lf 12013723795) (lf 1116998273120764072) (lf 794719) (lf 3490145)) (node (lf 1288081172219478030) (lf 56630151012359) (lf 199018853187658) (lf 1523770)) (node (lf 102816082649227) (lf 16175079631) (lf 136905574121656) (lf 136353804124246))) (node (node (lf 13624369291) (lf 16443154611) (lf 123709622509769) (lf 3211577)) (node (lf 5838659591) (lf 1548349) (lf 123709823844512) (lf 3285391)) (node (lf 160532187676712) (lf 1646665) (lf 13577380161132188991536) (lf 123155772080156)) (node (lf 1062952877763674252) (lf 63228026200147) (lf 1056889) (lf 1062952877763674252))) (node (node (lf 43433863553039) (lf 1396146124410372118) (lf 14832853203) (lf 3227973)) (node (lf 6107127827) (lf 106115557138589) (lf 127558852821190) (lf 3539321)) (node (lf 127005338443943) (lf 50033081278475) (lf 134706483716307) (lf 126456051843126)) (node (lf 96218677297294) (lf 1089990970954121427) (lf 3293443) (lf 96218677297294)))) (node (node (node (lf 9799024774) (lf 63225878454323) (lf 1761367) (lf 3227941)) (node (lf 3422724115) (lf 11511308769138242388008) (lf 123709890978005) (lf 3211609)) (node (lf 8117414157133615939732) (lf 696393) (lf 136904835915945) (lf 105562780467216)) (node (lf 1400875) (lf 1504253957890457614) (lf 2039929) (lf 117661569302606))) (node (node (lf 1812062219) (lf 1089971177462849682) (lf 118211594469526) (lf 3244337)) (node (lf 14161436819) (lf 32439015923739) (lf 6376054863) (lf 3309923)) (node (lf 6509830173) (lf 12027736550504451858438) (lf 1941613) (lf 1785946)) (node (lf 1417261) (lf 15101173905) (lf 1990875) (lf 133055537627226))) (node (node (lf 95118293049483) (lf 12685058197) (lf 136904298930377) (lf 3440955)) (node (lf 118209782145159) (lf 4362575931) (lf 1884387) (lf 3457393)) (node (lf 12081004712) (lf 1646791) (lf 16175169768) (lf 136349911810076)) (node (lf 26941189316623) (lf 63228026183699) (lf 8658034801) (lf 26941189316623))) (node (node (lf 5301723143) (lf 100617327796375) (lf 990912328639266970) (lf 3162439)) (node (lf 85232590957988797898440714) (lf 1581121) (lf 127008761233574) (lf 3391869)) (node (lf 127005875364007) (lf 113813212455051) (lf 1099011914909499570) (lf 113262180548666)) (node (lf 26941189333009) (lf 5973385299) (lf 3482023) (lf 26941189333009)))) (node (node (node (lf 4764852231) (lf 63225878437907) (lf 47834326425623) (lf 3162407)) (node (lf 3422773267) (lf 136902151184567) (lf 121510733389981) (lf 3490139)) (node (lf 2214813719) (lf 1745101) (lf 1117024664621465800) (lf 123154966773776)) (node (lf 32438747488267) (lf 13893165199) (lf 13872528070710125199448) (lf 131955220676686))) (node (node (lf 5033385995) (lf 4094074931) (lf 53332287348809) (lf 3326259)) (node (lf 117110136283283) (lf 1414162721943142426) (lf 53332555800609) (lf 3457383)) (node (lf 35736342732817) (lf 118210990497927) (lf 892973) (lf 1982578)) (node (lf 4094042157) (lf 16174882961) (lf 7852630109) (lf 133055940280416))) (node (node (lf 112711552966797) (lf 1499191) (lf 1794139) (lf 3350935)) (node (lf 117659959222406) (lf 4362575925) (lf 1612345848116297798) (lf 3391859)) (node (lf 56628540153895) (lf 1908937) (lf 64329148424243) (lf 131953073193006)) (node (lf 1360113478899384334) (lf 120410953392339) (lf 8657969217) (lf 1360113478899384334))) (node (node (lf 113809185431691) (lf 101167352037526) (lf 6510321755) (lf 3342667)) (node (lf 120407060603019) (lf 35737953509409) (lf 62129454243881) (lf 3359103)) (node (lf 1035923583082487942) (lf 6241755211) (lf 66528306159669) (lf 126456320278586)) (node (lf 62125695688721) (lf 6241853525) (lf 3244303) (lf 62125695688721)))) (node (node (node (lf 10134610055) (lf 102816619602099) (lf 12617996332616565440534) (lf 3162411)) (node (lf 10403094675) (lf 864792845495992488) (lf 995415378645057692) (lf 3318163)) (node (lf 1288047087359016974) (lf 56630151028807) (lf 1117024664621220008) (lf 136349106503696)) (node (lf 10994520702001000833034) (lf 13893214353) (lf 136905641238745) (lf 123159664394326))) (node (node (lf 10403045515) (lf 7852236853) (lf 66526963769417) (lf 3473719)) (node (lf 1237015) (lf 12550824107) (lf 12987084341976450662432) (lf 3342697)) (node (lf 123708011454609) (lf 127008023044231) (lf 15906472108) (lf 105563585773596)) (node (lf 11611234445) (lf 1080977173958426768) (lf 1711438234930348092) (lf 136354877866086))) (node (node (lf 1140973579) (lf 30239992635415) (lf 12765570287955625001034) (lf 3522881)) (node (lf 6107144219) (lf 106115557187757) (lf 128108608643271) (lf 3252619)) (node (lf 56628540137479) (lf 50033081294923) (lf 1666395090623021106) (lf 113261912113206)) (node (lf 11745444006) (lf 133605361377491) (lf 3195139) (lf 11745444006))) (node (node (lf 113811198697611) (lf 66524279136309) (lf 6241869853) (lf 3490127)) (node (lf 837755303000948874) (lf 11806492703664302850080) (lf 66528037642281) (lf 3473791)) (node (lf 3825541159) (lf 1810637) (lf 8121131061) (lf 113262583201856)) (node (lf 35737416572945) (lf 16443416787) (lf 3359007) (lf 35737416572945))))) (node (node (node (node (lf 1138823) (lf 1466419) (lf 16443482325) (lf 3522847)) (node (lf 10805715087) (lf 66524816023593) (lf 6510321693) (lf 3424599)) (node (lf 85837127663781805736280084) (lf 12953551008) (lf 132506789404873) (lf 95667175669776)) (node (lf 12416524455) (lf 52232104534087) (lf 136355885498580) (lf 131954281152576))) (node (node (lf 13356032135) (lf 133603213631667) (lf 118761685926086) (lf 3522863)) (node (lf 14161207443) (lf 1531963) (lf 6376087639) (lf 3514795)) (node (lf 1318945) (lf 56630687883271) (lf 199018853187626) (lf 1572928)) (node (lf 102266259734699) (lf 15101190289) (lf 136905573990584) (lf 123159932829786))) (node (node (lf 13624500363) (lf 12685090997) (lf 136904298930391) (lf 3309881)) (node (lf 5838921751) (lf 35738222026805) (lf 1859683) (lf 3375473)) (node (lf 1417385) (lf 5973286983) (lf 1657395039200706608) (lf 126454307012636)) (node (lf 1433647) (lf 63228026216531) (lf 1056881) (lf 1433647))) (node (node (lf 3154239499) (lf 101717107957927) (lf 14832853195) (lf 3260741)) (node (lf 3959644171) (lf 106115557073053) (lf 127558852821158) (lf 3187075)) (node (lf 100616656707719) (lf 6107521035) (lf 134706483585203) (lf 131953610063926)) (node (lf 35737416622125) (lf 981902380739747986) (lf 3326211) (lf 35737416622125)))) (node (node (node (lf 1105927) (lf 32439284424723) (lf 48934106587207) (lf 3260709)) (node (lf 1812127763) (lf 106115288719541) (lf 123709890977997) (lf 3359067)) (node (lf 8117414157133615939724) (lf 178126521466952) (lf 136905372803273) (lf 113259361976336)) (node (lf 32438747504683) (lf 1504253957890424846) (lf 66528306077785) (lf 119860592590926))) (node (node (lf 2885804043) (lf 1089973376486105234) (lf 1777753) (lf 3162419)) (node (lf 7748434236364146507923) (lf 1414163272303001642) (lf 778327) (lf 3342691)) (node (lf 4362346513) (lf 118211393167559) (lf 925805) (lf 1835104)) (node (lf 3288703019) (lf 16174915729) (lf 1990843) (lf 136354072559706))) (node (node (lf 112710479093899) (lf 16443220149) (lf 1008925627905638600) (lf 3473723)) (node (lf 100065692762246) (lf 4094124085) (lf 1982691) (lf 3482023)) (node (lf 1368103) (lf 14564270279) (lf 1990771) (lf 105564793733166)) (node (lf 25841409253391) (lf 12470404365078758055954) (lf 8658034785) (lf 25841409253391))) (node (node (lf 5301985295) (lf 828762948696850582) (lf 1810525) (lf 3211591)) (node (lf 102814874558611) (lf 35738222010417) (lf 1908841) (lf 3416479)) (node (lf 127005338427527) (lf 120410416439435) (lf 2007157) (lf 117660227125306)) (node (lf 62125695688745) (lf 6241820755) (lf 3514795) (lf 62125695688745)))) (node (node (node (lf 2617434119) (lf 11289668611578937106450) (lf 12617996333166656897094) (lf 3211559)) (node (lf 5570256915) (lf 136901614297257) (lf 123709890928797) (lf 3244381)) (node (lf 2214813711) (lf 14228750536) (lf 1117024664621465768) (lf 126453501706256)) (node (lf 3959808043) (lf 113813011087502) (lf 13872528070710125199416) (lf 133054732320846))) (node (node (lf 5033517067) (lf 7852171315) (lf 66526963769431) (lf 3359031)) (node (lf 117110136348821) (lf 103916399648939) (lf 12987084341976450695256) (lf 3178857)) (node (lf 106113677893777) (lf 127008023109831) (lf 7584194637) (lf 2031736)) (node (lf 7315267629) (lf 16175079569) (lf 7852630077) (lf 136354475212896))) (node (node (lf 918820095555379338) (lf 31339772796967) (lf 51133398278219) (lf 3375425)) (node (lf 1269787) (lf 4362575917) (lf 1612345848116297766) (lf 3424627)) (node (lf 30239724199943) (lf 1646729) (lf 1666395641519816786) (lf 136351119769646)) (node (lf 1360112928808026126) (lf 133605092925651) (lf 8657838145) (lf 1360112928808026126))) (node (node (lf 96216999387271) (lf 100617260679318) (lf 53332555816989) (lf 3359055)) (node (lf 120409073885339) (lf 11806492703664571351088) (lf 66527500755017) (lf 3383707)) (node (lf 1035927981128999046) (lf 7315497035) (lf 7852679253) (lf 131953878499386)) (node (lf 35737416605713) (lf 7852499029) (lf 3277079) (lf 35737416605713)))) (node (node (node (lf 11208351879) (lf 100617462112403) (lf 119311441748167) (lf 3309867)) (node (lf 12013707411) (lf 1116998273120780468) (lf 6510338139) (lf 3375457)) (node (lf 1288081172622163990) (lf 56630687899719) (lf 7315677259) (lf 1277980)) (node (lf 102816082665643) (lf 15101190345) (lf 136905641107641) (lf 126458199326806))) (node (node (lf 11476787339) (lf 12416622771) (lf 12691900403601495457864) (lf 3506487)) (node (lf 3691175955) (lf 12550824091) (lf 15101305049) (lf 3359083)) (node (lf 105563922071696) (lf 963883583378350214) (lf 1974385) (lf 113260167282716)) (node (lf 15906218155) (lf 1080987069563076752) (lf 1711438234393477180) (lf 133057014022256))) (node (node (lf 1140973575) (lf 1396146674501828646) (lf 12765570287955625000986) (lf 3547567)) (node (lf 32437539397651) (lf 106115557187741) (lf 128108608643239) (lf 3375481)) (node (lf 10847144907794660253702) (lf 5302231115) (lf 16443662563) (lf 117659958689846)) (node (lf 96218677297294) (lf 120410953375891) (lf 3227907) (lf 96218677297294))) (node (node (lf 113811198697607) (lf 35737953558569) (lf 6510321749) (lf 3539279)) (node (lf 1286173) (lf 106115557171361) (lf 13282160193960348811304) (lf 3506559)) (node (lf 7046766631) (lf 1941709) (lf 13724918087124272185396) (lf 117660629778496)) (node (lf 62126769446953) (lf 14295916693) (lf 3408159) (lf 62126769446953))))) (node (node (node (node (lf 1204359) (lf 32439284441139) (lf 14832803989) (lf 3178789)) (node (lf 720655664502898824) (lf 11511056563710617616424) (lf 6241820701) (lf 3473751)) (node (lf 6936696433977169445004) (lf 12953518240) (lf 132506789404841) (lf 100065222246416)) (node (lf 15637749927) (lf 43435743043599) (lf 134706416484532) (lf 133053792796736))) (node (node (lf 109962438189190) (lf 133602945163411) (lf 118761685926038) (lf 3178801)) (node (lf 12013756563) (lf 33539064487963) (lf 6376087631) (lf 3539297)) (node (lf 2214830097) (lf 12027664488512367419398) (lf 199018852991018) (lf 1687630)) (node (lf 95669055742090) (lf 16174932113) (lf 1121530463204868280) (lf 126458467762266))) (node (node (lf 7453250302387237781643) (lf 12416622741) (lf 136903762043081) (lf 3359035)) (node (lf 10256777044238822162438) (lf 35738222026797) (lf 7718363235) (lf 3408241)) (node (lf 1482921) (lf 7047028807) (lf 1657395039200673840) (lf 131951865233436)) (node (lf 26941189349415) (lf 50033618214931) (lf 1056865) (lf 26941189349415))) (node (node (lf 5301723147) (lf 101717107957911) (lf 14698569931) (lf 3293509)) (node (lf 6107127819) (lf 851282596235411612) (lf 1044962122311188646) (lf 3219847)) (node (lf 127005875314855) (lf 12175256455500821782538) (lf 16309313747) (lf 136351656640566)) (node (lf 62125695688749) (lf 1089988771796639890) (lf 3350935) (lf 62125695688749)))) (node (node (node (lf 1543626759) (lf 63225878470707) (lf 48934106587159) (lf 3309861)) (node (lf 3422740499) (lf 136901614297269) (lf 123709890977949) (lf 3391835)) (node (lf 8117414155484147122316) (lf 1679561) (lf 136905372803241) (lf 117657408552976)) (node (lf 3154485291) (lf 12322848423038629232654) (lf 66528305946681) (lf 123159127523406))) (node (node (lf 5033287691) (lf 1482805) (lf 53332287348821) (lf 3277107)) (node (lf 99516339626131) (lf 1414163272303001626) (lf 778319) (lf 3359079)) (node (lf 6509830161) (lf 127007486189767) (lf 7584194605) (lf 1884262)) (node (lf 4094009387) (lf 16175079625) (lf 1794235) (lf 126458870415456))) (node (node (lf 112711552835723) (lf 16443154581) (lf 1117012018962530504) (lf 3506491)) (node (lf 117657878806662) (lf 4094124077) (lf 1892455) (lf 3539313)) (node (lf 30239724216359) (lf 15638012103) (lf 64329148555347) (lf 113261375242286)) (node (lf 1360113478899417126) (lf 12470512451469814947858) (lf 8658034753) (lf 1360113478899417126))) (node (node (lf 81605370723237347941498886) (lf 101167352135846) (lf 53332555817045) (lf 3293511)) (node (lf 120407060603027) (lf 35738222010401) (lf 66528037642343) (lf 3441021)) (node (lf 127005875298439) (lf 113263389532298) (lf 8121131123) (lf 119859250413626)) (node (lf 35737416622097) (lf 7852433491) (lf 3547567) (lf 35737416622097)))) (node (node (node (lf 4764917767) (lf 11289920813158069854226) (lf 12617996333166656897046) (lf 3309863)) (node (lf 5570453523) (lf 136902151184565) (lf 123709890863261) (lf 3293533)) (node (lf 2214780943) (lf 1630279) (lf 1080992019110232232) (lf 131951059927056)) (node (lf 3154468875) (lf 15101190349) (lf 13872528070710125068344) (lf 136353267253326))) (node (node (lf 9597722763) (lf 4094107701) (lf 66526426882121) (lf 3408183)) (node (lf 116560313360530) (lf 12685107379) (lf 106390194929471084095537184) (lf 3211625)) (node (lf 123705863938193) (lf 118211393151111) (lf 7584194605) (lf 100066027552796)) (node (lf 7315365933) (lf 1080987069697327304) (lf 1711438234930479196) (lf 131956831289446))) (node (node (lf 918828891648401546) (lf 31339772796951) (lf 51133398212635) (lf 3440961)) (node (lf 1946378251) (lf 4362575901) (lf 1612345848116068390) (lf 3506547)) (node (lf 56628540203047) (lf 15638143177) (lf 1666395641519816754) (lf 102266795671606)) (node (lf 96218744414351) (lf 118211795902611) (lf 3162371) (lf 96218744414351))) (node (node (lf 113809185431687) (lf 1515577) (lf 6241869909) (lf 3408207)) (node (lf 120409073868947) (lf 11806492703664571351072) (lf 66527500754985) (lf 3408255)) (node (lf 1384489) (lf 7315628109) (lf 7852679221) (lf 133053390143546)) (node (lf 62126769446957) (lf 14564368595) (lf 3244315) (lf 62126769446957)))) (node (node (node (lf 13355835527) (lf 133602945179827) (lf 119311441748119) (lf 3359023)) (node (lf 14161191059) (lf 1116994424628740264) (lf 6510338135) (lf 3408225)) (node (lf 1288081172622163982) (lf 56630687948871) (lf 7315480619) (lf 1425454)) (node (lf 96218878664843) (lf 16174932169) (lf 136904835801273) (lf 131955757547606))) (node (node (lf 13624270987) (lf 12685058227) (lf 123709622509781) (lf 3522871)) (node (lf 5838659603) (lf 12550758555) (lf 15101304993) (lf 3391851)) (node (lf 123156108116112) (lf 1035941177416278150) (lf 62129722695729) (lf 117658213859356)) (node (lf 12684992653) (lf 1728595) (lf 1056863) (lf 136355548954736))) (node (node (lf 3154255887) (lf 1396146674501828630) (lf 12765570287955624935450) (lf 3178821)) (node (lf 50031738724379) (lf 103916399665309) (lf 128108608413863) (lf 3424633)) (node (lf 10847144912192706764806) (lf 6107537483) (lf 16443662547) (lf 119858981978166)) (node (lf 11745443982) (lf 133605092909203) (lf 3260675) (lf 11745443982))) (node (node (lf 783705509597364358) (lf 66524816023607) (lf 53332555767837) (lf 3162451)) (node (lf 33537319477275) (lf 106115490054304) (lf 13282196222757367775272) (lf 3539327)) (node (lf 3825606697) (lf 1679501) (lf 136905641320661) (lf 119859653066816)) (node (lf 62126769446929) (lf 14832836821) (lf 3440927) (lf 62126769446929))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d4638981f30ea1 0x1d360f981ff0e99 0x1d3438281f10e15 0x1d361a883148e0b) (w 0x7423e1c34b0729 0x1bd435747c580be 0x1f2637a85fa8f8f 0x13bc3da47cb8caa)) (q (w 0x13bc39747cd8f5e 0x1f4637a86548f9f 0x1b7a32dc5ef0cb5 0x195e32b87d38dc2) (w 0x1b2636f86e10d91 0x187a3eac0e90ee1 0x1b8435047d78dea 0x128c25d46a18dbe))) (q (q (w 0x164a3ecc1310dbf 0x3a43b947db89de 0x1f2434e47dd8f4e 0x17023f0c1210fbf) (w 0x1b723f1c5f10de6 0x1bd434e47e58dea 0x1fa637a86f28fcf 0x1fb62e087eb8d3a)) (q (w 0x1f1c36e47ef8976 0x1fc627787db09a6 0x1aca323c6f50c8d 0x1fce26c86b38bd6) (w 0x17043f4c7e90db9 0x1f4430f47f58fb6 0x1f963f286348c3f 0x146a3fbc3530a35)))) (q (q (q (w 0xfc00547f9830e 0x1ff61bc874c8ff7 0x1bcc3ffc6f50d89 0xe6c1d083149003) (w 0x20162f786049007 0x1b12403c157039d 0x7c417d48098fae 0x203637e85c09017)) (q (w 0x18142e085ef0dfd 0x188c36686008c0b 0x204605d8270901f 0xe52409c0e9023d) (w 0x6540e848158ffa 0x4c40968712902f 0x1de421a87ee9033 0x151a40dc76d0ee2))) (q (q (w 0xbec25d881d8b22 0x207e32a869d0d8a 0x208638783350e29 0x208e3cc83350f4d) (w 0x181c316c6e50c59 0x972412c143042e 0xb2c17a482784fe 0x162612485889053)) (q (w 0x170c2bd82cd0b71 0x20b61be854a9057 0x20be0f684fb0a85 0x20c61a583510851) (w 0x1504357c7ff0d5d 0x170c29684ef09ae 0xcfc1cc83148fff 0x8f411448338696))))) (q (q (q (q (w 0x20d632386548453 0x198a3fec3f70ff9 0x122418686950db6 0x1a560b584e48cc7) (w 0x19962f086650619 0x1a7a41bc1a30015 0x1ba241cc6eb0dda 0x1a9435145f18be2)) (q (w 0x19e636686789077 0x1a9433d483d8df6 0x17a62f486388cf7 0x12e22f8c5f10bf5) (w 0x3cc00545fb8fbe 0x2a41fc0ef0c73 0x1a32420c0ed01e2 0x210e34e868d8dea))) (q (q (w 0x1922422c5ed0c9d 0x21262fe88478dda 0x1dba422c8450d25 0x1ba2425c841107e) (w 0x179c334468d8d1a 0xc52426c611061a 0x1702427c48d073a 0x5ac0ed46f98df2)) (q (w 0x214e1ed842490a3 0xc5242ac5eb0c45 0x12b43c54857872e 0x1bd431a4859895e) (w 0x1b8434246358caa 0x216e2f485fe8d0b 0x170431186cd0df5 0x189242fc1d310bb)))) (q (q (q (w 0x5ac13a46258bde 0x1d7421a876690c3 0x1bb4375475d8ec2 0x180e2f6860290c7) (w 0x1ed2432c1870295 0x219e3b0878104fe 0x50c32186e70c11 0x17b435184b890d3)) (q (w 0x8642f0862e8bdb 0x197c18645e18c1a 0x50c2f386108c1b 0x16a42c088648bcf) (w 0x18240a146118b4a 0x1dc424f876c8c13 0x1a8e1ee8426893f 0x83c432c5ab0e65))) (q (q (w 0x21b6263872e90d7 0x19d2437c2230015 0x21c634e86758dea 0xa2a439c6ed0d1d) (w 0x19e4300487590d2 0x1ed243cc38d10ef 0x1ed243dc5c70b86 0x1cc243ec5cb0ba2)) (q (w 0x1804090487f8b8a 0x1d3a311c6230bd6 0x12a43cc474f895e 0x5ac2744881895a) (w 0x22160b581e29107 0x221e3dc83c50f4d 0x170417c87d10de5 0x1dfc1e287868fa3)))))) (q (q (q (q (q (w 0x22262d785ad0f0f 0x1e5a445c4ef09ad 0x21a4144488d895e 0x1d0c06d87a48513) (w 0x223e0d181de90d3 0x188c0e9489180f6 0x224e1eb84268c47 0x22562a583530a31)) (q (w 0x225e12185610459 0x1bf244cc16103c1 0x181409046fd8d4a 0x1ec42e687be9137) (w 0xde41de487d90fa 0x1b2a44ec39506a2 0x11ec3d2489f8bd6 0xc4c1de48a18e86))) (q (q (w 0x1bd435e48a38622 0xac2452c6dd0d7b 0x22a616888a7832a 0xa7615081470539) (w 0xa860a28149053d 0x1b52455c1ef05f5 0xde41b846d58dc2 0x1b42457c395115b)) (q (w 0xdf429d46d18dea 0x624458c54b0deb 0x22d637a88949167 0x22de3af81570f4d) (w 0x1cb245cc3d30629 0x91417348bb8946 0x22fe36e8598917b 0x230617b8835055d)))) (q (q (q (w 0x181c461c6e50bad 0x65c462c1430006 0x1bb436948c7831e 0x232636886dc8da7) (w 0x148a465c19503a9 0x187c17c48cd86b2 0x16fc0f782cb03a2 0x17642eb80028c3f)) (q (w 0x17661a583408baf 0x1562363c8630d8d 0x1f942cc48cf8ade 0x17641ca48d184c2) (w 0x192437686208bb3 0x234e13f87348c93 0x51c46ac2e70601 0x6543aa48d7828a))) (q (q (w 0x65439148d98ef2 0x237611f822a91b7 0x194246fc39f0629 0x15bc2dd45ef8bde) (w 0x23860ab84d88ca3 0x1962323c6470dd1 0x1b022f5c6cb0bd6 0x1b0632686598d9a)) (q (w 0xaba365c1b903bd 0x1bb435f46cd841e 0x1492471c6370d7f 0xf9a360c2b10d82) (w 0xa4418048e587f6 0x23a62f782ac91cf 0x19fa404c80903a1 0x23ae32f867f8dca))))) (q (q (q (q (w 0x130c427c48b109d 0x1d4c0f7871691db 0x23c60e281f111df 0x16f2477c70511dd) (w 0x81413848f38a5a 0xcb421f831491eb 0xcfa47bc42b084e 0x23e62158427069a)) (q (w 0x1ac247dc52d0a89 0x8b413846b18dc2 0x23f619a83948dc3 0xc5247fc32d0629) (w 0xb4439d4901891a 0x84012842a9207 0x241e1ff8314920b 0xc523fec7fd0851))) (q (q (w 0x10aa484c43f0886 0x112c18a490b866e 0x243e1fc8314921b 0x16842d482490b0d) (w 0x240624589009223 0x145a489c4c70f05 0x24562d085a50312 0x215a48bc6590a4d)) (q (w 0x6140b94857873a 0x246e13a891984e2 0xc1248ec4a70e55 0x1c9a48fc307048a) (w 0x230c32f491d923a 0x231232fc30d0006 0x130a461c207041a 0xc52490c42707f2)))) (q (q (q (w 0x6543604923875e 0x249611282748d83 0x113c493c37b0985 0x168a494c30f0626) (w 0x98426a827709da 0x24b61d883149257 0x130a426c84d0285 0x37c39f492f86a2)) (q (w 0x55c39749318f32 0x24d61a6833c9267 0x2a49bc3db084d 0x169249cc03b003a) (w 0x1c1a49dc5a10312 0x17840a1493d80be 0x324065800a8bc3 0x25063ef84b6927f))) (q (q (w 0x165a4a1c6ed0bf9 0x15bc3f4c5c10fd2 0x1fb63f684b6928b 0x116c4a3c8730ded) (w 0xd8c32f49498b82 0xd2c274435b86b6 0x1114213436386a6 0x97c42d81209297)) (q (w 0x172416b82f6929b 0x130c09b83ba929f 0x148a4a8c3130622 0x3a408e49538a5a) (w 0x1a3e4a1868e92ab 0x250e074845f12aa 0x248a486c4491219 0x36c22f49238752))))))) (q (q (q (q (q (q (w 0x67c0a5495786c2 0x47c3ef84ba92b3 0x36408e47df80c2 0x1c04093871c92b7) (w 0x257e19a842a92bb 0x12da4b0c47308bd 0x10f2421c45d1086 0xc3433086e70d16)) (q (w 0x1a2e2788540887b 0x52a4b1c85b04bd 0x141c27249658532 0x1bf4344496782ce) (w 0x25a620c86fd8b82 0x1fb24b5c6f70b81 0x11cc3f6496d890a 0x1bac37686f692df))) (q (q (w 0x16dc37bc5c10dd7 0x19a6334830c92e3 0x16e24b9c2910295 0x15242d049758dd2) (w 0x1bcc3f384b492ef 0x150435784d28de7 0x1a2635286888fcf 0x1bae2e086eb0b79)) (q (w 0x1bfa4b4c0c512d1 0x170415989798bde 0x18fe32e863e92f7 0x19762e0825f0dfe) (w 0x25f62128023084d 0xc1a4bfc2d1055d 0x18fc131498184ee 0x25f419f84249307)))) (q (q (q (w 0x261e2168424930b 0x5ca4c4c4451229 0x262e13782710042 0x17024c6c0c50239) (w 0x13bc26948019002 0x13940c285a8931f 0x59c27249918a16 0x1394012833c9327)) (q (w 0xce4275499589c6 0x138c3fc84ea932f 0x266628185a08ff3 0x145a4cdc0e90565) (w 0x199c186499d830e 0x267e25485c08ccf 0x134c26c817d0a01 0x268e22289849343))) (q (q (w 0x12e2379c6f30b81 0x2696030838b10e2 0x1a4a475c8eb0619 0x25e42e046938d4a) (w 0x25e6062825e8d4b 0xaba4d3c057021d 0x1fac25c49a98d4a 0x11723f5c473133e)) (q (w 0x2a4a3c5c1128e 0xcd4212499f8146 0xe2441e85c09357 0x26b6030811e907b) (w 0x9ba4d7c3170719 0x47a4d8c2710042 0x169243cc06110f2 0xbac47749b38526))))) (q (q (q (q (w 0x1f6e2e587da91df 0x25523ecc5d50fb1 0x12744b049558952 0x20be2e5882e92c3) (w 0x12ea3f8c5cb0fe1 0x12544a849b58ba2 0x1f7e25787de92a3 0x210a4dbc49d12dd)) (q (w 0x12bc43c4843893a 0x26e625187ea90f3 0xa40fc5cf103d 0x179400145e38bc6) (w 0x176e2ed80028bcb 0xa2eec5dd0005 0x181c0a140038bbe 0x181e30581428bbf))) (q (q (w 0xc320a1c60f0285 0x1bfc2e0430d8cc2 0x170637d85c08c17 0x1aa22fcc6ed0bf1) (w 0x1b94335460f8dca 0x184e37286128cc3 0x176a30dc6e50c35 0x1b9c30445db8dce)) (q (w 0xc36373830c8c13 0x181a2eec6db0bb9 0x1b0c00146078db6 0x19ae34d866e8007) (w 0x178a337c69b0d2d 0x1a6c33345e38d36 0x186632986188ccf 0x1792319c6530c65)))) (q (q (q (w 0x172441445e58ca6 0x1a5e256898c8ca7 0x1f7a34dc4a91285 0x171c4db46a9825e) (w 0x1b6e25689688d87 0x206a372c5c71371 0x10c4333449f893e 0x4641c746e7886e)) (q (w 0x1a1433c84610836 0x25ac37c85c110e6 0x1bee0dc814a8ddb 0x25fa33bc8730ced) (w 0x99c11446ff81be 0x206e00e82748fbf 0x246a414c2c905ed 0x19524a1c007014a))) (q (q (w 0x20042a249698fc6 0x26362f1863092ff 0x47a4dbc0db0d2d 0x17924dcc38f10ee) (w 0x26f606189bb817e 0xb542f349bf8242 0x16f4346845e9383 0x270e168847b01be)) (q (w 0xc124e2c57f1331 0x17ac17c49c785ca 0x21cc4b549c98596 0x273623d89569397) (w 0x1ab24e7c0a507c9 0x69a4e8c4c90bca 0x1b1c2dc49d3807a 0x275e4b482fa93ab)))))) (q (q (q (q (q (w 0x10aa4bfc52d12fd 0x11244e249d98676 0x2034301811c93b7 0x277e161830493bb) (w 0xc0a4f0c6e90b75 0xa5c4b249e384ee 0x27964b482f692cb 0x11724f3c679071d)) (q (w 0x27a62dd86ff0aa6 0x10a24f5c2770601 0x81440849ed8176 0xc8418c835a9023) (w 0x27c633386b893df 0x27ce30486b709f9 0x131c3ed88a512a5 0xd8441e48a58ade))) (q (q (w 0x27d6171814a907b 0x14de29b85351099 0xc124fbc2050aad 0x20042a049f985b6) (w 0x27f6296854093f7 0x27fe2f286710651 0x109a500c5031329 0x37c4f44a03877e)) (q (w 0x11ec22e49e988f6 0x2ac4a14a0581b6 0x281e00f842a9287 0x2522475c8eb079d) (w 0x4c195494986c2 0x28260c184fc8657 0x16da505c5e50ce1 0x2941f44a0d8a5a)))) (q (q (q (w 0x138a507c429084a 0x284e1988a118a0a 0xe2250ac4c50aad 0xe22195c38b0656) (w 0x28242cb4a1786e6 0x95c10a4a098b26 0x28561028a149433 0x276250dc0a50015)) (q (w 0xc5c21449d98196 0xddc1b98522943b 0x28862f386ba943f 0x572511c56f1419) (w 0xd3c2724a258c2e 0x178c5124a2789d6 0x28a619d8428944b 0x472515c3330629))) (q (q (w 0x195417d45fb8bf6 0x7f41428652945b 0x28c616587d0945f 0x16ea519c31f0829) (w 0x7f417a4a358b1e 0x15ec2bc8537050a 0x15022bcc5bd0b76 0x10fc2614a378a6a)) (q (w 0xd2c5074a399246 0xcc45074a3b8622 0x2ec5014a3d8622 0x8141df85589407) (w 0x2906112826e947f 0x124624984910629 0xc02249c5ed1019 0x20e42de45ed8526))))) (q (q (q (q (w 0x121416884b91073 0x138c01281709487 0x8f41164a4589ca 0x1692523c27504e6) (w 0x2fc20d4a49885a 0x110418a4a4b8792 0x14242714a4d888e 0x29460658a28949f)) (q (w 0x294e271834d1329 0x266452ac4051221 0xdec3a64a578a06 0x1434488474d87fe) (w 0x161c2d24a598622 0x297616582f694b7 0x5c252fc2cb05f1 0x139c010818504d2))) (q (q (w 0x178c30b4a618852 0x199c35c89a094c7 0x16a2532c433085e 0x18540ae4a6194c2) (w 0xc441a9891094cf 0x177c30d819a94d3 0x1be436a855494d7 0x29be27684e294db)) (q (w 0x1692538c22304e9 0x9342c34a73851e 0x29de01d800a94eb 0x31a53cc2950b51) (w 0x151a063c0030bea 0x51c2c345f59392 0x86c0a549c98a2e 0x28ca53ec16714f7)))) (q (q (q (w 0x29ca37ec6fd078a 0xc4c2264a338b02 0xb6c1804a73861e 0x2a0600280cc94ff) (w 0x138a4f4c2d113d1 0x160c2d24a83866a 0x8043048628950b 0x2a1e1fd83148c53)) (q (w 0x1dc544c0730015 0x143c28181729517 0x15b413b85a6951b 0xc441968a0e951f) (w 0x2a4e064895e9523 0x19b2350c6a1096d 0x7f42f3466d861a 0x54c26a4a9583ee))) (q (q (w 0x314090415389ee 0x2a5e118882489ef 0x3de07b80f90015 0xc0a54cc01d02e1) (w 0x3242134a9b8526 0xe6446f4a9d87be 0x299e0bc8a66953f 0x852550c1c10609)) (q (w 0x5bc4cb4aa38c5e 0x5bc19c84e8954b 0x2aa61fb83e8954f 0xcd421480a51355) (w 0x2a4050895e9557 0x138c1ab87f8955b 0x1b5e34486d6955f 0x293a558c3650bc9)))))))) (q (q (q (q (q (q (q (w 0xf1420b4a4f865e 0x2ad61e284149567 0xac2422c8450561 0x140c2714ab78bde) (w 0x2aee1cb890c9573 0x29d255ec2990b51 0x2afe2d28303080a 0x52a41cc839096d)) (q (w 0x10042c34ac185b2 0x286a562c5a31587 0xcdc2144ac78042 0x19d44d784289593) (w 0xe541cd8370935f 0x2b3616885bc9597 0xcdc21483f71029 0x17ac47d4acf9216))) (q (q (w 0x2b4604988248bd7 0x2b4e17082df0295 0x2b5607080e50bc9 0x2b5e14182d305ed) (w 0x2b660f281e90bbd 0x2b6e07180e70bc5 0x2b7624b84950629 0x2b7e0f281e90285)) (q (w 0x782537c4c514dd 0xb940a54ae180ea 0x1f40054ae385c6 0xe52573c07b15cb) (w 0x6a40ed4ae980f6 0x273e1fb89ce95d7 0x42a576c92f089d 0x1e40f04aef81da)))) (q (q (q (w 0x2bbe0578aee95e3 0x26e086809b0221 0x76a579c18702e9 0xb6c5604af582c6) (w 0x42c0df80569583 0x37c454410b8212 0x36c254811e95ef 0x29de0508a7695f3)) (q (w 0x1b0257dc14d03c5 0x191c47946c185a2 0x135257ec2d11152 0x29542d04aff8d62) (w 0x24444e4891494ab 0x109456384289393 0x13b40a688d0958f 0x2252468c4e309d6))) (q (q (w 0x23242aa4b01828a 0x65440448c98fb6 0x2aa4214480991f6 0x2c160de814a9607) (w 0x23e2583c5330b71 0x6bc4624b0987ba 0x7fc2f58a5e9617 0x2c361b7846a8bd7)) (q (w 0x5c2587c16b04e5 0x5c627184eb030e 0xbe2588c6490561 0x10a2589c2c90266) (w 0x2c5619b890b07ee 0x1ec458bc3a70e25 0x1dc258cc1f103de 0xab258dc5af032a))))) (q (q (q (q (w 0xcd427546498c92 0x2c7e1988314963b 0x1b82590c33502e1 0x291c0b98147030a) (w 0x5640a888c48dc3 0x2c8e263855482a3 0x150a592c1f30e11 0x1694276856d13aa)) (q (w 0x19b419349d58b52 0x2c9e2d787228cdb 0x1562594c37b0779 0x18940e74b2b8da6) (w 0x2cbe107825c965b 0xcd447e87fd12bd 0xfdc20e88148ffb 0xd5c1a784289663))) (q (q (w 0x91417e829a869f 0x291a599c5a51276 0x75259ac6e1003a 0x7c27546498c92) (w 0x65430f4b37803a 0x2ce60f78a5e8c3f 0x1eba59dc4cd09d5 0x140c2724b3d82ae)) (q (w 0x2d062958894967f 0x2d0e10382cd0559 0x52a5a2c49510ad 0x14b42dc4b478386) (w 0x2d2e1a683409693 0x1c325a6c4c70aad 0x21625a7c06d00be 0xe325a8c8bb088a)))) (q (q (q (w 0x21740ea4b53863e 0x2d56036889a90bb 0x1dfa42fc15710bd 0x2cf43b04b578d86) (w 0x2d664b68746967b 0x1c2a5adc0c5082d 0x1caa5aec781025e 0x36439e4b5f88e6)) (q (w 0x3643a34b618ed6 0x3643a14b638eea 0x2d9e2e2854096cb 0x182a5b4c1f10ef5) (w 0x2dae16588e991d2 0x18725b6c06d0ef5 0x6a230ec19b0bc6 0x2dc60ed8b6f8372))) (q (q (w 0x24e60ef893903b5 0x8aa4d7c9af0d39 0x52a5b9c2c10b5a 0x289c19e4b75833a) (w 0x2de60c281da96ef 0x52a5bdc31709d5 0xfdc2284b7d851a 0xdbc23585b096ff)) (q (w 0x2e0e1c9842a9703 0x13225c2c18502e9 0xe225c3c5e70d5a 0xd841c54b8986c2) (w 0x125c1bf81109717 0xc5c4f386908223 0x5a413a469188b6 0xfdc2d683e893cf)))))) (q (q (q (q (q (w 0x2df25c6c42b0852 0x12143a04b8f8522 0x15bc3ca4b9188e6 0x2e562b787329727) (w 0x126a5cbc56f0e31 0x1d6a5ccc4c3124e 0x28c5b94b9b863e 0x131c3b14b9d8582)) (q (w 0x2e862d68732973f 0x78a5d1c2d90605 0xae45bc4ba5857e 0xe061c08056974f) (w 0x126e18783110935 0x24ba450cb911141 0xa641834b918936 0x11b421684c29753))) (q (q (w 0x109c4be80cc9757 0x2cdc0b681e0975b 0x2ec61d5892c975f 0x2ece00d802103c1) (w 0x16945dac3571339 0x26742d44bb78b46 0x2edc2c384010622 0x78401e81a89773)) (q (w 0x6160c2814516f2 0x28625ddc4ef0a85 0x248a50cc231011e 0x140c2a54bbd8622) (w 0x2f0626d8424977f 0xd84406867b0715 0xe9c09f4bc3894e 0x2f1e1b0845e978b)))) (q (q (q (w 0x2f121d9c3b30629 0x10145cc4bc58746 0xfec42b4bc98986 0x283c003833e9797) (w 0x14b44fd4bcd87d2 0xd5c28d49fb8b8a 0x14925e7c59f0312 0x142c2724bd1832a)) (q (w 0xcf400383e497a7 0x2f5e1498a7e97ab 0x1fce26387f30b81 0x22525ecc025158d) (w 0xa4c2d44bdb8382 0x1cd421a872c97bb 0x2f86148830697bf 0x90c2b280ab0459))) (q (q (w 0xc4418983ba8acb 0x2f965ef872897c7 0x2a5f3c56504e1 0xf40ed4be98192) (w 0x9bc051822c97d7 0x5ac44a4bed84e6 0x5140dc81c103b6 0x2fae5f581e097df)) (q (w 0x2fc61d183b5169d 0x2fce5f682b704dd 0xf1455986d70ab5 0x2fd60c381e08daf) (w 0x2fde18783710f85 0x215a5fcc50f1161 0x1b43ad4bfb887e 0x273e20f89ce97fb))))) (q (q (q (q (w 0x297a5aec81916b9 0x171447d4a5f8b92 0x2bbe16f8aee91f7 0x23ca328c5c30ca1) (w 0x12b45ad4bff8b8a 0x2ace2528ab296b7 0x255a4f3c0cb13cd 0x12a45024957894e)) (q (w 0x26b625789ac940b 0x28ea4e6c4a71399 0x12a44094a3b86a2 0x28f62238a3c9027) (w 0x2b5a525c4ad1495 0x12b427b4ad78b86 0x30062e884b889ef 0x1bf2601c5d113f9))) (q (q (w 0x171457e46fd894e 0x17ae2e985ea95fb 0x1fd25fcc14517f1 0x170c4a247f58b96) (w 0x1bce2e886f2928b 0x26fa2fac5c50be9 0x21f424f49bf895a 0x1bb625786ec893f)) (q (w 0x34a43ec5c513a9 0x1a2a068c0d1000e 0x171451b40d38ba2 0x27562528ab48d17) (w 0xe2a51bc4471521 0x16bc5c64a918942 0x2e362508c00956b 0x2ce2511c5cb1445)))) (q (q (q (w 0x12843794b398b92 0x252625389488de7 0x28c2521c5c71485 0x17245b54a318b92) (w 0x20262e2880896d7 0x1be2ee85f300dd 0x291a2f9c01b140d 0x1c07d4a0782d2)) (q (w 0x2dbc0ec40fb800a 0x300626384d496df 0x301601284df15e5 0x76c5f581bd0351) (w 0x30261468300980f 0x7824e1c3611385 0x13b44584c0b829a 0xc141728b8e981b))) (q (q (w 0x1c0b94c0f860e 0x8fc5f98c11845a 0x30561c984ea9827 0x225219fc33f0851) (w 0x9ca60bc16b02c2 0x21409f4c198036 0x1a7c4318bfe9837 0x30760b58bb68d3f)) (q (w 0xd0260fc52d0a49 0x1142ec434197ee 0x308e60e82729843 0x146a612c0411271) (w 0xa1a613c4e5144e 0x13fa143c6090c86 0x9342d146439442 0x30a603d800a9443))))))) (q (q (q (q (q (q (w 0x30ae2d1824304e1 0x1f02616c2d10ca1 0x13aa617c7b909de 0x2acc3cd4b7796ee) (w 0x1182618c7b30f4a 0x15ac3994c3386c2 0x1e862b787a0986b 0x166261bc3610a51)) (q (w 0x58413746a18d42 0x30ee16183009873 0x1a36502868d0b75 0x2e8a61ec023019d) (w 0x2e3a61fc14b171e 0xc1c1828c4185b6 0x31161fd85869887 0x1eb2623c56f0f79))) (q (q (w 0x29aa624c74b08f6 0x15bc3b341af835e 0x312e20289c894d7 0x1652626c3530a2d) (w 0xf6c4be4c4f89de 0x1b1e36388fa98a3 0xb02629c89f11f5 0xb0262ac2df0436)) (q (w 0x2f7262bc2dd01da 0x8c1394c59885a 0x2904010827098b7 0x29ec1384a41844a) (w 0x33a62ec02102ca 0x10840674c5f888a 0x29de00d8a7698c3 0x318e0518bb30015)))) (q (q (q (w 0x109c215834d120d 0x279e4f38be8920f 0x161a5f4c01d1831 0x315260cc2250436) (w 0x3241384c5581e2 0x319e0b5826e98cb 0x29f61388a7d04e5 0x31a62e186f70ca1)) (q (w 0x143c635cac517b9 0x27863f189e098db 0x168c561cac30b51 0x31c614c850b18df) (w 0xe3a639c20f04bd 0x1ca263ac80d0cf6 0x16b439144ad895a 0x31e6254872a98ef))) (q (q (w 0x219263dc8bb109e 0x12bc3934c7d8ade 0x1d6a63dcc7b18ff 0x9ba640c79102ae) (w 0x3643a04c83843a 0x321e08f8813190b 0x2912644c0c50e41 0x131c3d34c8b8a06)) (q (w 0x1e3c1b087a4991b 0x32160748c84991f 0x55c5e888e304b9 0x1a6e1b0869a91c7) (w 0x238e10784c711c5 0x14041ba83ef13e1 0x156c2ab83470302 0x73c26a84d90a52))))) (q (q (q (q (w 0x2154263819511c6 0x1b4c31d86590d66 0x55c107825d0c6e 0x5340c581da8c6f) (w 0x238e487897c8c77 0x1d5a487c0c50e51 0x2ec21349f1832a 0x324e2e684929923)) (q (w 0x1fba64ac2470295 0x145ec4c978b9a 0x740d481de97b3 0x36c39c4c99800a) (w 0x243e48787209937 0x1eb25c5cb8b0eb5 0x324e45d87a51926 0x32760e8880f1025))) (q (q (w 0x294a64fc05f0e01 0x304c4c54ca18842 0x327602f8c9c9827 0x214a596cb2d0c15) (w 0x1f82651c34b06a2 0x26e23f0cb8d00da 0x17142e049b9895e 0x329e0628260994b)) (q (w 0x74c0e7802d1615 0x162620085889953 0x50a655c1f105f1 0x9ba656c17b0472) (w 0x1b43c74caf8526 0x30c63448c309963 0x85c2be86330db1 0x15b45244633846a)))) (q (q (q (w 0xf401b8b469493 0x23c43828784807b 0x23c62968bd08e0b 0x1a324ebc27f13ad) (w 0x1a3616b847b0b92 0x117a5a3c5c512fd 0x5346134845908a 0x32d60ef871e9967)) (q (w 0x3a465bc05f023d 0x32760ca8c9c9973 0x2702333c47d0ccd 0x2a5436c49c185a6) (w 0x120423e86689977 0x8e465d857c997b 0x12ee21d84ba9977 0x2fb2333c4810ccd))) (q (q (w 0x1aac2644cbf8a9a 0x15bc2bd8b869983 0x265e0b68996970f 0x57a661c1830c85) (w 0x33160e781d10022 0x309a663c01502b9 0x179a664c4e517ea 0x1fa2665c28104f6)) (q (w 0x16d42a14ccd97ca 0x184c6624ccf8b2a 0x1c44474cc58bbe 0x334632c8524911f) (w 0x77a669c4730971 0x5a40f04cd580f6 0x175a66cc07d19af 0x140c2d14cdb81ca)))))) (q (q (q (q (q (w 0x2f4e0b18bd299bb 0x22c266fc0bb1135 0x3292670cbbf037a 0x182a671c52d19a2) (w 0x4c44f24ab7956e 0x12545d849e58946 0x2ec0a6826299cb 0x16f428f845e99cf)) (q (w 0x33a60c581de8a3f 0x782675c9db1245 0xa5c2d24ced80b2 0x17146694cef8b02) (w 0x33ce06085d699e3 0x17ea0eec18b03b9 0x171c25180e908e6 0x33de11e830099eb))) (q (q (w 0x10e43344cf9847e 0x33f600e8af299f7 0x130a67fc6130bbd 0x3332680c9230892) (w 0x1f0c5944ccd9176 0x340e30289ac9653 0x135426c83470a01 0x384106897a9a0b)) (q (w 0x75408c82629a0f 0x5540a788c49a13 0xab407282cf1a12 0x18945a18d0712f6) (w 0x341e30585ef0c7e 0x150a66dc0e119b5 0x336c2ef4d098a5a 0x33ce05e8cf29a17)))) (q (q (q (w 0x230a686c48d1219 0x6340c98155029e 0x344621d84b49a1f 0x2b8c0a582970605) (w 0x345623985ba9a27 0x22f2474c19511d1 0x1942f14d178542 0x6dc2a24d1980d2)) (q (w 0x34640a14d1b8366 0x347e0358ad49a3b 0x31a690c66715bd 0xeb41d940c7802a) (w 0x348e0ca82ac8767 0xac41568093152d 0x25664ac81de952f 0x2c3c1378beb18c5))) (q (q (w 0x90c5dc4c6382d6 0x131c2ad4d25976e 0x2bae5f58aea9a4f 0x34124c9c1891325) (w 0x9ba694c5e70d76 0x28c2695c23f048a 0x1b44094d2d83e2 0x34c668c8ade9a5f)) (q (w 0x130a699c16117d9 0x2ec1394d35921a 0x34de0ea8121029a 0x2c460ca8b11102d) (w 0x171c23989411971 0x34e62b787489283 0x233a69dc27f0e6d 0x263410c4d3d878a))))) (q (q (q (q (w 0x263623987ac8433 0x3ae2ee85f701d5 0x1776090880f03a9 0x1fca2fbc5e315bd) (w 0x78438f480f863e 0x86604982189a7f 0x9f46a0c1fb05f5 0x3144b186969a87)) (q (w 0x351616b873c92c7 0x3aa6a3c2790bbd 0x2efa6a4c06700d6 0x1f40f14d4b8382) (w 0x353e02f87029a9b 0x2b6a6a8c50b09d1 0x101460c4d5380d2 0x355e030889a9aab))) (q (q (w 0x27826acc5c50f61 0x6740ef49e188e6 0x357646987209ab7 0x4826afc8d30e49) (w 0x7c43e84d6180da 0x1a4c207845c9ac7 0x200640085469acb 0x277223ac4750925)) (q (w 0x35963f6880d1aca 0x203e3e0880f0f75 0xee26b3c4730e21 0xb5c3a34d6986f6) (w 0x1d1c06d87a89ad7 0x120c23f86689adb 0x120e21c860c88ff 0x35926b7c2d718d1)))) (q (q (q (w 0x3a44ee4d6581d2 0x1e3406f873c9ae3 0x35d60b38bec9ae7 0x204a6bbc195156d) (w 0x28c455b86030392 0x35e607482cb101a 0xbec0a6827704e5 0x140c2d44d7b83a6)) (q (w 0x1e64062875e9afb 0x3606071865e9aff 0xca26c1c60315f1 0x11c42494d85868a) (w 0x362653d898a9b0f 0x1d5a6c5c9c11979 0x7c44eb4d8d81d2 0x184c0af4d8f8b9e))) (q (q (w 0x17246bc4d9195b2 0x358e2e98d629af3 0x26a26c9cc190b49 0x14b43c94d95841e) (w 0x34ee69d874a9b2f 0x36663ad827f0f2d 0x10365c4840d1291 0x366e2a581c11161)) (q (w 0x2dea6cec5810b45 0xf0432f4b7b829a 0x3686095873a9b3f 0x152a4cdc1951335) (w 0xd942304da38382 0x203c3cb436581ce 0x36960ab8c00901f 0x1de222cc4590ab5))))))))) (q (q (q (q (q (q (q (q (w 0x313e3b98775189e 0x369e095812f0e05 0x1de43a58af70f59 0x36ae06c88a89b53) (w 0x1dd26d6c7790e96 0x18c4044daf832a 0x1daa404c78f0e26 0x6543244db180da)) (q (w 0x2c9659287748c93 0x36ce3c981f30e19 0x1c0a6dac1270e85 0x7cc6dbc70901b2) (w 0x4bc4a04db996c6 0x22c1f886329283 0x1bfc50289e90b76 0x211c4398863020a))) (q (q (w 0x49c57c85fd0bf2 0x1c92045c2d100be 0x4ac38e41058262 0x1eb4074877887e3) (w 0x27a602f87088bf3 0x1c9a6ddc4850e95 0x327c08f4dbd80da 0x1c7406c87229b7f)) (q (w 0x370e09a8ba89b83 0x1c026e2c135060d 0x27e40a54dc7825e 0x1e3403187109b93) (w 0x1c9c37987309b97 0x37366958bec8de7 0x2da6e7cd970b79 0x101e083810d080e)))) (q (q (q (w 0xc126e8c13505fd 0x2d844ee4dd3826a 0x9341804dd596aa 0x376620084269baf) (w 0x9cc215802511f1 0x377617283009bb7 0x3742669ccd30e55 0x368c1804dd185ca)) (q (w 0x9a421184ea9bbf 0x4d44fa83029bc3 0xdec24c49f59ba2 0x378e09a89c69ba3) (w 0x20c46f2c5670ff1 0x1c226f3c95f066a 0x47402f871101d2 0x29345ee4de98242))) (q (q (w 0x11aa6f5c5030732 0x30ac6354ded81e6 0xfdc54f4def8526 0x37c64af83350852) (w 0x2e062668b1d1701 0x23e42d8839108d5 0x11441ff83131702 0x2ac2158427069a)) (q (w 0x9d40038009014e 0x25143de40a7948e 0x11463fb8a82869b 0x250c52380250dc1) (w 0x37ce2138b818852 0x36226bac1471ae9 0x29ea6c4c29317ae 0x139a6fac98b14fe))))) (q (q (q (q (w 0xd343df44e7979e 0xc441ab8a5a869b 0x262c10d8c6b0a2e 0x59c5f94a5b8526) (w 0x37de1488301028e 0x31b6148814718d9 0x12da6fccb550f25 0x1a7e3a484850d3e)) (q (w 0xcd44d583fb141d 0x37f619a84289bf7 0x1e3245fc7e3117d 0x4740368db101d2) (w 0x13bc45f4dff8242 0x139e21084e69c03 0x2f74200839f0899 0xa4c2818cdd1bd6))) (q (q (w 0x51428388b08803 0x380e6368d889bd7 0x1c5c168805f1621 0x2c463ba8b630e8e) (w 0x24d601184211269 0x1dba702c5ab0e55 0x321c703c73901b6 0x32846f74e09823e)) (q (w 0x2ae4281840117ba 0x32862818bdc8803 0x1d2c3d680d90115 0x34da045c7790e36) (w 0x1c7269bc12f00be 0x34dc3808dc51b56 0x182c30186250bde 0x34de3918195101a)))) (q (q (q (w 0x2772352c6a51b59 0x9342f64def8176 0x38365dc8bec9c17 0x2fb2400c4ef1001) (w 0x27ea608c98b1822 0x311c5a64e0f89de 0x15bc5a44e118f7a 0x1ee63db87b91c27)) (q (w 0x11741af809711d5 0x211c439899b12c2 0x359421c843b0bfa 0x11cc4a080e91972) (w 0xc1438081251c0a 0x1c8c14987351bc6 0xa44146814b05ca 0x29a4a0c54d1a6e))) (q (q (w 0x189405d81d5029a 0x182c666889b032a 0xc14380812500be 0x1c8c13b84b11bc6) (w 0xa44146814b05ca 0x1cd44a087330ade 0x35da053cd370526 0x29c38e80d905a2)) (q (w 0x346431840a78e46 0x25543a04217842e 0xb74180494192b6 0x266e053829312c3) (w 0x12143f68a4912e1 0x1cc4296899b0e3a 0x12c42d684cd0802 0x2ffa200c293014e)))))) (q (q (q (q (q (w 0xb0c16e871d090a 0x1cc43f185ed0dd2 0x1cd420085ad1c06 0x25c2200c0a7038a) (w 0xb7454d499b8a5a 0x100409283f10e6a 0x30ec6344401814e 0x1c7424285ad0e66)) (q (w 0x258620080a712c2 0xc5c19a838d0e4d 0x10b433d80bb0852 0x2514666880d1136) (w 0x17c2d687330ade 0x10042c584b10e02 0x2926053896104ee 0x11d454dc5af0e55))) (q (q (w 0x29c5248de30e3a 0x258414682910296 0x29261df8b2288eb 0x1b4c44d80bb084e) (w 0xe9c3804c3b92d6 0x1b402f87310e4e 0x1b742ca8c3b0f9e 0x25143f18ccd085a)) (q (w 0x1cbc2d687330ade 0x162c05384b108ea 0x10064b082770802 0x52a23ac2dd0605) (w 0xa3414889619bc6 0x30ec23a80a69877 0x49409783f10e02 0x51446a40a78802)))) (q (q (q (w 0x11d65ff87a88803 0x23566358e0b0b45 0xc1261dc569166d 0x13b40a58ccd9b46) (w 0x21c1aa80269a6f 0x21e0e28704804f 0x2e221aac4ab16a5 0x12a41b24705894e)) (q (w 0x2d4e1478c2a86cb 0x202a5c4c14718e1 0x128425d480b8ba6 0x2eee2e58bba8977) (w 0x3442615c49d19e1 0x128c2fd4c718b9a 0x17ee25087e08947 0x27823f0c5d513c9))) (q (q (w 0x12bc5aa49e18b8e 0x2d561498c6a93cb 0x340a635c4a718e9 0x171c3f64c75895e) (w 0x1036255840c99e3 0x12ea255c5d30af1 0x128463844bb8b9a 0x15e62e38d148943)) (q (w 0x29a2253c4a7178d 0x12a465c4a6986a2 0x129625286d68953 0x278236bc5cf13ad) (w 0x2e3c183449d893a 0x1efc70887b693af 0x61c5f985ec93c3 0x296e46a8a5b028e))))) (q (q (q (q (w 0x17ce2f9801f1605 0x2bdc581c5ab0f49 0x1cb25c7c60b0bde 0x2c5c3c74bc7814e) (w 0x16e258bc06d00be 0x40e2968a230206 0x15bc3988dbf0e3a 0x1f8c30586e9100a)) (q (w 0x1caa638c7350e66 0x22c2593c0d9164e 0x164c27682771bbe 0x1f8c2b786dd0fd2) (w 0x36fa638c73318e2 0x180c3498a05164e 0x17c44d880d081e 0x1ca4638871d0e02))) (q (q (w 0x2f1c09c813b0e6a 0x36463b440f824a 0x203438e86031b7e 0x103c5e381390276) (w 0x37046df440f824a 0x296a593c80d0c06 0x103c14981c51c06 0x4ec09c8125164e)) (q (w 0x16bc3884a5b978e 0x1cc42768d0903e6 0x328246ac29311aa 0x36fc06d88d50982) (w 0x203444f86030e3a 0x4ec09c81250b82 0x2c9c52d8bc7081e 0x2f1c09d8139024a)))) (q (q (q (w 0x4e40928b26881f 0x2f1c20785ad0276 0x235606c871c881f 0xb0c2fe8847114d) (w 0x296e4fc8c3e914f 0x2c9e6348bab1289 0x11aa61fc3f708d5 0x122c4914c71807e)) (q (w 0x32e661f84c298ef 0x1cca62bc22318ad 0x103c1824d03928a 0x1ecc4508c689a23) (w 0x49c57c4d158f6a 0x1eac3a4805f1aef 0x9dc5934da38e32 0x36fe2078306964f))) (q (q (w 0x1cd418282c3164e 0x2c9e399840f178e 0x2c9c6e0c293060d 0xc7c3d34b27881e) (w 0x321a708c4191566 0x1c8a70ac80d0c06 0x344420783071882 0x36bc5b182b09c2f)) (q (w 0xb0c5be82e512fe 0x385c4b588470522 0x344420783071882 0xac44158ad092ff) (w 0x1ba429688e9032a 0x20ae4b588470fc6 0xa440a582e50d49 0x7b40f3882b1882))))))) (q (q (q (q (q (q (w 0x247c161854d04a6 0x2c9c688840f060e 0x1a9670b897f0e62 0x1e944e38af70e85) (w 0x10346b9482b8296 0x205c55b8dcb1262 0x170433c8855032a 0x20940f58700881b)) (q (w 0x103411a8ab70126 0x130c23688e9032a 0x13b445f8595085a 0x6ac4e38ccd1b52) (w 0x20ac1da83a30296 0x25ac36e88470b56 0x153405382530fc6 0x103c5f085ad0586))) (q (q (w 0x9dc70b8b270d4a 0x6ae6888dbf051a 0xad40ec8be9019d 0x2fb413782730446) (w 0xc040a3871f02c2 0x1f6a0f5c2910356 0x1caa11acbbb0d92 0x131c464440d8d86)) (q (w 0x1a964a287b2881f 0x1dc2364c16b184d 0x2a8a415c76d086a 0x251461748c98006) (w 0x2e542ca4931917e 0x25fe398872f09de 0x1ee2551c52d1775 0x2a8c3974ad185a2)))) (q (q (q (w 0x2a8e3f186c50e62 0x25fe3f186dd12fd 0x2c9e39a830104ee 0x1cc43978b950fe9) (w 0x1c74616873296fb 0x1334364871e985f 0x2c9e0f581ab164e 0x1fd42b7869f0f65)) (q (w 0x1a7c5ac87b08d3f 0x1f8c37487b917ca 0x1a7e1618ae3024a 0x2b8c3da8dbb0dd5) (w 0xb0c34f87bf0a5a 0x5ac6958bf28d3f 0x6ac38f869f0dd7 0x1a7e59382fd03d6))) (q (q (w 0x2e5c11c81f9050d 0x7e649887f502fe 0x256c2638411131d 0x2d22143c71d0e66) (w 0x1ba40fc82870f42 0x180c37c86b10fc6 0x1ba43dc8731101a 0x2b0455187230fc6)) (q (w 0x7e639a82c305d6 0x7e4143cc630e3d 0xbf434f81390276 0x6ac12981eb164e) (w 0x203c3d141eb824a 0x1cd43f786a483f3 0x2f94092830104ee 0xad466f826c8d3f))))) (q (q (q (q (w 0x58444c81db00b2 0x4940d5871f1582 0x20e2352c69f05fa 0x16e23d0c7b51b76) (w 0x1f8c4b686e91a72 0x1e84092852b0e5a 0xb0c09288950a56 0xbf435288d717ca)) (q (w 0x2fca352c1eb0d3e 0xb8c172814b02c2 0x6ac38f86eb0d4a 0x20234fc69f05fa) (w 0x994160803b178a 0x6740ed81df02d2 0x239c1808c090296 0x202352c13b0272))) (q (q (w 0xad41368bb30746 0x58444c81db17d6 0x4ec35282fd1582 0x2c042668b3684db) (w 0x2fac1d181bd0102 0x1c723d0c1db03c2 0x16e23dcc72305a2 0x1ba43dc880f972a)) (q (w 0x14ac5e281f90fc6 0x1e840a68c1702d6 0x4e44738c090296 0x6ac38f826d0276) (w 0x203a0fcc1eb0d3e 0x14ac39a87e30dd2 0xbf437588d7112a 0x1c7c13681f90586)))) (q (q (q (w 0x6ac0f5869f0272 0xc0a0fccc4303d7 0x36d4389426d851a 0x36ec479469f9b4e) (w 0xd3437489310f6a 0x21445f282c30fc6 0xc1c17382770372 0x7e4607891f060a)) (q (w 0x1bae0f581ab0e3e 0x11b437b8c2f0e45 0x1cd4681842d0986 0x7e4375897305ca) (w 0xc1c13b8305123e 0x2fbc38f41f983d6 0x7ac0fc89d7060a 0x383c39a41eb8356))) (q (q (w 0x9d20fcc72f0e62 0xa44364856919be 0x5ac0f0805918c6 0x6ac38f812503f2) (w 0x16ac62446eb83d6 0x1de43a5852d159a 0x1e84707872e8f43 0x7ac2d687e30dd2)) (q (w 0x1e863758c0f0e62 0x5ac1828beb16e1 0x16b438f86eb0f42 0x22d2375c1eb0356) (w 0xc0446b87a197b6 0x20343018e088f73 0x77c5508059024a 0xa440a58895037a)))))) (q (q (q (q (q (w 0x2baa407c7b9051a 0x20e645888b5030e 0x2f9409287ef0e59 0x20e440789c70272) (w 0x6ac2d6871f0b56 0x9d2407c1eb0dd6 0x5ac0f08bb31876 0x1de4350877091e7)) (q (w 0x1b8c40281208d43 0x1ed467a87ac8dc7 0x11b435086e30b32 0x2c405d80a1021e) (w 0x2f1454f827517ca 0x2c04082270746 0xc14092808511e6 0x13b413b81b90376))) (q (q (w 0x152c63181a900b2 0x301c0ed8beb03c2 0x16ac2d6871f02d6 0x7ac37581ab101e) (w 0x1ee417288388357 0x6ee2d6871f0602 0x7ae3d98e130f61 0x1a863db81f30e29)) (q (w 0xc5c47d86af09b1 0x224457246af872a 0x1bae18b89ec8dc7 0x203e3b98ad10e89) (w 0x1c7a498c671064d 0x328c5c8496d978e 0x27b610286fe92e7 0x2d9a551c1471a65)))) (q (q (q (w 0x16bc45045378a6e 0x29c3d9856f1336 0x2c740c3845095a3 0x2d3c44d44519506) (w 0x2c9e15b830095cb 0x4ec57280bb04e2 0x1334228812515a2 0x2b4638f81ab03f2)) (q (w 0x1c645cb81030e05 0x7cc65981d28207 0x2014374811f0206 0x133430587e30c4a) (w 0x29c396813b169e 0xa442668451024a 0x6ac0fc8ad10e3e 0x26b42d78d6c8207))) (q (q (w 0x4ec38b860b100a 0x1e4c3a980a70f62 0x133422881250206 0x318a081c1ab03f2) (w 0x40c36487198522 0x7aa081c1f9099a 0x1d0c3b882d10dee 0x1dc41688d1483d7)) (q (w 0x36e45a346f78e86 0x2d3c3058805023e 0x4ec3a9c4cd08a2 0x6ac38f80a703d6) (w 0x2b46081812503f2 0xaba572c2911ae9 0x13343644b499092 0x40c5728ad116b3))))) (q (q (q (q (w 0x181408f4ad183f2 0x4ec5b1871700be 0x49438f80a70f62 0x40c5728ad116b2) (w 0x2e3c3b8410383f2 0x16ac45046058e86 0x1d0c3b880d915fa 0xb4406c82ae95a3)) (q (w 0xe746f289aa95cb 0x32da57ec3350982 0x4ec32787170c06 0x1d1c5b187b11152) (w 0x2c945a34b718eea 0x2d3c70a4b8f8e3e 0x4ec5c785ab15fa 0x1c7c053812515a2))) (q (q (w 0x6ac0fc81030b5a 0x1c7c053812516e2 0x9d257ec1030b5a 0x15a65f58569127e) (w 0x5ac63182910d92 0x7e40d5810315fa 0xeea57ec3070207 0x10b405d89271062)) (q (w 0xd363d8834d1bf2 0xa4414681031b91 0x1d4c1a64b7195fa 0xd36266845112ba) (w 0xeac5d889091241 0x11b463487328ea7 0x1d4c13484e70986 0xd3426683050586)))) (q (q (q (w 0x9dc08181f903d6 0x1c7c05381ab15fa 0x2b443d841eb96e2 0x139e2c4856a869b) (w 0xcd427482691bcd 0xc144538c868b13 0x2c42453cb251b72 0x2d3c4ae88a7168e)) (q (w 0x19e41c68dce914f 0x24862fe860110c6 0x1c8c4908c850245 0x130c212846d062e) (w 0x1645d8890907aa 0x1d4c05d80cb004e 0xb0c45e81bf0756 0x29c1a68291060a))) (q (q (w 0x16242d588a70e3e 0xa441a689730a36 0x16b438f80a7060e 0x40c0fc81ab03d6) (w 0xae40dc88bc804f 0x5ac183830503b6 0x9e0fc8103004e 0x9c081c1390e59)) (q (w 0x52a0dfc71f014e 0x1dc20f5cae304da 0x6fc607426d9012 0x1c645ac4027804e) (w 0x24fa0dfc02703f2 0x15a40df434d97d6 0x9c0b587190d92 0x9e39a81f90356)))))))) (q (q (q (q (q (q (q (w 0x2ec1388a3f1bb5 0x25ac3698b4f1136 0x7e65e28026837f 0x7e4399856f037d) (w 0x6fe0d5871f024a 0x81448d8bd904e9 0x10b421383bf0ab2 0x368a0fcc56f128a)) (q (w 0x226c05d81f90b5e 0x6fc13b8bc5169e 0x1b4c4068603024a 0x9c0d5871f12d6) (w 0x37d413b81f8837f 0x17c369889b0176 0x29c38987b312d6 0x4e416e88e70e3e))) (q (q (w 0x6fe09281ab037e 0x9c405d8b170241 0x109c05d89e483f3 0x25145e2842d0f1e) (w 0xefc10281f904ee 0x180c36985550aae 0x20344b5856f098e 0x1c7c05387af0f66)) (q (w 0x4940df813b026a 0x6fe62180270356 0xc020fcc56f1699 0x235c4c58c11047e) (w 0x15a65f881208a37 0x10b42b480bb1be5 0x1c7c4068603128a 0x1d246d587768ad3)))) (q (q (q (w 0x146c13b85690b13 0x4e438f860b0bde 0x6ac013812512da 0x271c0f54753837e) (w 0x146c13b856883d7 0xed438f858912ba 0x2f1c013860b0bde 0x303c0df871f0356)) (q (w 0x1e3a0dfc7350ea6 0x1a4c05d89571be2 0x22843a1880d13ba 0x29f228dc7a510d2) (w 0x15a653f889b0176 0x25c439e847b0f19 0x152c18b852b071a 0x16542768a8309c6))) (q (q (w 0x368c2b7856904ee 0x203436e86030cf6 0x4ec5f881250fc6 0x13342d781250a36) (w 0x6ac01381bf014e 0x146e38f80a70206 0x1dc437b8b1b156d 0x1dc43a182d101b2)) (q (w 0x377a2b4c71f014e 0xefc173842b09be 0x8141808559047e 0x25ac369827104e6) (w 0x248a37bc89b0176 0x10b4213875387a6 0x2ec37b82770fd2 0x2fc4092856f1136))))) (q (q (q (q (w 0x182c2f785b10b12 0x1fa623d8c2c8b13 0x6fc0d585890ad1 0x40c28d871f004e) (w 0x1e5a081c71f014e 0x17f443989cd0746 0x1d2c2d787ad15f2 0x17f44238dac8a37)) (q (w 0x146c3bc80d9023e 0x1ed409c874b17e2 0x4940818755014e 0x37dc52d4103804e) (w 0xa3469b85948a37 0x1b742b786f704ee 0x2fc44ae87330fc6 0x1cb41da851b1bee))) (q (q (w 0x9c0d581bf0206 0x40c6fb81eb014e 0xed4045451b837e 0x31dc2368c4304a6) (w 0x29c3da81ab1472 0x1c7c28d81eb004e 0x22e0df8df70206 0x40e38f80a70c09)) (q (w 0x6fe0a382910801 0x1ce4384805f15f1 0x2fc464344018ede 0x49440686030802) (w 0x40c2d580270276 0x146e04585ad0e3e 0x203430184a91605 0x4e409a87710e26)))) (q (q (q (w 0x16b438f80a70a36 0x1c0a254c1250116 0x321c02f81191152 0x180c2f78de90802) (w 0xed44ae880d0c16 0x16b42d5871f0206 0x2f840f5808b004e 0x40af408b8952)) (q (w 0x630488250c2a 0x228464986e510d1 0x1a4c25387268207 0x324c0818bc5101a) (w 0x49401385af1142 0x2b0415b8c388207 0x3c416041eb85fa 0x5a413286e30102))) (q (q (w 0x4d40ed81df18ae 0x302444a8103160a 0x7ac47383010d4a 0x40e62180270116) (w 0x20e40de8c1b03bd 0x22c08181bf112a 0x1d4c47c41eb804e 0x301c0b48269178a)) (q (w 0x6fc44a85b10f72 0x6ac013808b03d6 0xf4c5c141eb8206 0x9a441883150772) (w 0x6f429c8c0703be 0x16c441c8b011bba 0xa461488aa28803 0x7ac09c81350801)))))) (q (q (q (q (q (w 0x9c04581ab0206 0x7ac55089d683d7 0x22c0818291112a 0x37642b54103804e) (w 0x994418831507aa 0x2c0429c8c0704d2 0x16b40dd84cb1072 0x22c0e281ab0206)) (q (w 0x2cdc0404027804e 0x2a4a081c4cd163a 0x2c04081bb87be 0xc14042810311e6) (w 0x318c146814b0372 0x76c0f08beb0e32 0x6ac045802702d6 0x23c1198216804f))) (q (q (w 0x22e5058326810b 0x1efc3cf84350f61 0x6ae41587788207 0x131c05d8a1d09a5) (w 0x10b438e873312b6 0xa361118c6483d7 0x2faa148c04503bd 0x89c632440182c2)) (q (w 0x146e06486a28953 0x15a611289191249 0x162611180c91235 0x1cc4302c52d16cd) (w 0x25fc5be86c50b22 0x1a962d686a38fc6 0x4143f685ab16bd 0x2a52351c6a3004e)))) (q (q (q (w 0x19a42598a3115ae 0x1954374868b0956 0x329416587e3113e 0x1c8c39887cf0e4a) (w 0x1a9435184390876 0x2b7c3e846a3804e 0x1fb465e86671382 0xbdc16587768d4b)) (q (w 0x291a371c58f0ade 0x1e3237bc2750156 0x1b8238cc76b1ae2 0x109c39447538a9a) (w 0x1caa3aac42d086a 0x2ec39187b992aa 0x20260988da08f9f 0x1e0a415c1310ef5))) (q (q (w 0x30cc3bd48398262 0x1a8c39a48a78efe 0x19de33b87048d47 0x22aa473c409021d) (w 0xfdc19f48ab92d2 0x1c7219fc3e90622 0x1c40ef48f381b6 0x1d044508d6e9233)) (q (w 0x24961e28d269243 0x164c14284f50d49 0x1f4c2b7894515ae 0x1a963f186550df2) (w 0x23e249fc7eb0e55 0xa146a0433f867e 0x25a60b081da92af 0x2b5c634843b1a41))))) (q (q (q (q (w 0x195416586a51462 0x16bc49f46a58fc6 0x1cbc352873292db 0x25b438f87250e46) (w 0xb2c39146a5804e 0x17641e98a9e92e7 0xfc148497f80f6 0x1b8c4b985ba93af)) (q (w 0xb2c28e85b88b77 0x131c3b987910656 0x1ba4536860d0cc2 0xcae406867b0fc6) (w 0x1ddc1658b410b71 0x11ac1df897f0656 0x275c2dd846d0902 0x100421d84390dc6))) (q (q (w 0x2c3f186e90caa 0x10d4394842d0a36 0x25b435287250fde 0xcae01386a3127e) (w 0x29b2200c9430dc1 0x1ccc0f584c70b1a 0x203430187230e5e 0xcaa0f5c6f90d62)) (q (w 0x1d52195c93f0b56 0x24612451d8f9e 0x1eac42589208b1b 0xa9425887eb0efe) (w 0x16ee2d8832b004e 0x7aa352c4850e75 0x3546f78755077e 0x2c07984350e52)))) (q (q (q (w 0x10b421a87290a36 0xcac2dd80f70fde 0x10c01d85d883d7 0xcae2d681ea8087) (w 0x1cac394843512dd 0xf5441984288b77 0x182c402851d0f9e 0xcac0f585bb0d46)) (q (w 0x3192195c40d085a 0x16ac195440d89ce 0x9c08241eb83d6 0xcae39a81eb83d6) (w 0x2942273c3c91b3d 0x22ea28ec8bb088a 0xda448645bb91da 0xccc49189c886d3))) (q (q (w 0x109c628842907a6 0x12b406584450a3a 0x147644083339176 0x111421483371239) (w 0x22ec199851d0196 0x8d629682348667 0x22ec1cb89091175 0x32c19b84290a3b)) (q (w 0xf4c51546e1895a 0x22ec484897d0852 0x1d5625787908dc7 0x1e4c5c98db30469) (w 0x22ec21683ab095e 0x8d45c0897c846b 0x1d54199888d0196 0x1b843718a070e9e))))))) (q (q (q (q (q (q (w 0x16ac25680cb000e 0xcce2578792846b 0x22ea11ac5af0469 0x8d463f86e18746) (w 0xcec1ed8b3a846b 0x12b411a816f13b2 0xfa4485423598f2 0x17ca371c007162a)) (q (w 0x8d400545f3800e 0x1fae2bf89888f9f 0x23da419c5ab18f1 0x23de1cb885707aa) (w 0x164c18b83bf130d 0x1b443e9898f1646 0x16fc37486ef0f8e 0x288c377c4ef098e))) (q (q (w 0x248625787948f8f 0x272449fc3d31309 0x22342b7840e9287 0x103e45d842d088a) (w 0x10923e3c56f0f8d 0x1474256496d9492 0x17bc454871e8a3b 0x1b3c0f187770e92)) (q (w 0x1f9c2a0814d098e 0x13bc2df852d0ffe 0x1ffe0f98cb48eef 0x10439885af0eed) (w 0x11ac06a87cf01e6 0x109418b83910726 0x12b428d883307a6 0x1dde45d88570a3a)))) (q (q (q (w 0x122c23188ff0849 0x1f3e45d848d891a 0x1abc47fcafb0e3d 0x1043a587ff0d82) (w 0x11ac09c839301aa 0x17ac1e98789084a 0x215c29684c706da 0x1f043bc800b0e36)) (q (w 0x1ddc1d281250f7e 0x8d445d87cf0986 0x147428d85af1066 0x1ffc36346af895a) (w 0xe4c0798041101e 0x1c541e9842508d6 0x22ec2df83a510ae 0x12341b687b70b5e))) (q (q (w 0x146c35787bb0016 0x20cc11a88bb0a3a 0xb4439e448d895a 0xd64235876b107e) (w 0x1fc445283bf070a 0x15bc263842d081e 0xc5c368896c870b 0xe142a087e70d8a)) (q (w 0x14b4377846d0b72 0x13bc263856f0f8e 0x1d541998921111a 0x8d42df84ad091a) (w 0x4f2199c5af1066 0xe44149846b0c72 0xf4c2c184251c1a 0xe941ce88571312))))) (q (q (q (q (w 0x12b4222851b0b76 0x16bc41982351176 0x215c45d43858666 0xe1645d83850916) (w 0x21645a88a691285 0x31e44198333070a 0xe1653483ba8667 0x2c22199c6e10665)) (q (w 0x212408d440f8192 0x1cf43b58b611152 0xcce1998c7e8237 0x150a246c4af0ed5) (w 0x12bc08d45bb83e2 0x5ac2dfc74f17e2 0x130c2d780bb024a 0xc541e984270916))) (q (q (w 0xea4484891d075e 0x22ec1d1833310b2 0x18e45f585be8c73 0x130c092851b0016) (w 0xf4c21380bb0916 0xea448483af062a 0x24742d78859046a 0x1c322dfc8bb0746)) (q (w 0x2fc430f44af895e 0xfc02288850e9e 0x3cc246872508d6 0xccc2df85af0272) (w 0x49428d800b07a6 0x122c42c89090986 0x8d41d483af062a 0xe8c1da84af123a)))) (q (q (q (w 0xf4c42b42359176 0x114422289ab091b 0xccc11a88bb099a 0x37842d244af98fe) (w 0x10a426689ab08a2 0xcd425789091bf6 0x31fc1cb8333046a 0x26aa11ac4ad1176)) (q (w 0xccc42b890907aa 0x8d445d8c7f072e 0xccc2d588808667 0x264c6ba4235846a) (w 0x240508b0c8667 0x16fe13f8720895f 0x2eb228ec51d18fd 0x10941c8846b0142))) (q (q (w 0x31fc11a83d3084e 0x22ec63f88570a3a 0x9fc3924235895a 0x8d611a8c78895b) (w 0x8d228ec0bb12bd 0x312c48a423598f6 0x1c7409987008c3f 0x1694114856a8267)) (q (w 0x2cca114c57f07aa 0x140c529463994ea 0x1b0629685268d5f 0x268a363cbf91915) (w 0x1b4622289c507aa 0x140c2c1829b0b51 0x15aa370c9991322 0x2622377c3f9080a)))))) (q (q (q (q (q (w 0x11141fc84051356 0xdc61b883948e9f 0xc123aac34b0849 0x230a3bbc3071a2e) (w 0x129a0c6c193031a 0x1dbc3b581938cee 0x1f066af87588cef 0xd2c2d0855f0849)) (q (w 0x8d4518455f86a6 0x1f3e2e482f68f8f 0x1d023f3c1f10e61 0xac4168873d094e) (w 0x25042fe884710e6 0x1efa3f8c235190a 0x9c3ffc5c30b8a 0x6543f8480f846a))) (q (q (w 0x78427086ee9067 0x2eb2270c99f0102 0x1c7c270883f8012 0x249c471846d1066) (w 0xed421380bb130a 0x2e641fc84250936 0x13861da895d097e 0x1d0242cc5c50f25)) (q (w 0x20f611a873d107a 0x1c9c395852d1385 0x20f4440c2350e62 0x1bba41ec3170ffe) (w 0x168426d82290146 0xfe421384250b5a 0x1094270883c8453 0x126c1fc89850452)))) (q (q (q (w 0x8a625f8b991792 0x1dbc39c80db0ced 0x1c7c0c5885089b7 0x16b426d88330fe2) (w 0x1d02270c3b512ba 0x3214440873d0326 0x8a427087310b8a 0x109c18b80bb09b6)) (q (w 0x2e641fc8985084a 0x16b4236849b097e 0x226c03087108453 0x8d438c82351ae2) (w 0x8d4074845c8937 0x1eb470787a689b7 0x203434984db0f52 0x1ffc1df856709c6))) (q (q (w 0xd4c1a5855f084a 0x157e24a892289c3 0x2ec411a84e10775 0x157c24b849508da) (w 0xefc4a444958452 0x1dd42e2834b084a 0x1dbc3b58add0abe 0x16b42368229092a)) (q (w 0x125611a880c8453 0x1e3a24bcdc70e59 0x4c43bf44e19056 0x64e07481928acf) (w 0x1cb22b3c5670f49 0x64c3934677820a 0xfe421283170e56 0x8a4236837b0932))))) (q (q (q (q (w 0x8a60c4814a8327 0x4d448f84999162 0x124a38ccde31b8a 0x33a438f4493846a) (w 0x1ba44ef8bfe8fe3 0x16b40c98722901b 0xffc25e8dd08327 0x20ce11a89ca9057)) (q (w 0x64a3a0c1290e81 0xb4442241939056 0x20ae1b0823501be 0x1fb241ec719092d) (w 0x2ea40a54845846a 0x1a3e34784a690a3 0x1fb43f088631469 0x21723f6c23512d6))) (q (q (w 0x29e242ec23502ae 0x4b438048818a1e 0x300c18b8a6e911b 0x1af444f87050a46) (w 0x14b437486f10cea 0x1f7a35ec36117fe 0x8d43f146f18146 0x1f8e094871c8fbf)) (q (w 0x2582452c52d0f61 0x8f418148bb9b86 0x24761b0895291c7 0x1c32490cb0f0e3d) (w 0x12e24a1c77b025a 0x4a43a144b9846a 0x177a404c8090f02 0x7c417a49618506)))) (q (q (q (w 0x25be092830492db 0x1c924bec5d10e61 0x131448e497f8fc6 0x264613b8c62930f) (w 0x1c724c9c5c30e69 0x281439e49c395f2 0x1e4c2e285b69397 0x1b442e49d79b2e)) (q (w 0x1c540ab870693b3 0x269611a89a493bf 0x1a3e11a868f023d 0x1a42475c43911d5) (w 0x8d42138429077e 0x282e0a084068d23 0x13aa515c1631aa1 0xe3a518c33b02da))) (q (q (w 0x269251ac23506c2 0xffc4c249a5825e 0x55c3b24a3f87f2 0x27643b24a498f6e) (w 0x171c6ac49d98f6e 0x296e202891494a3 0x17ec5c680bb135d 0x8d437c49af846a)) (q (w 0x29be05e85e48df3 0x251a53ac1310f69 0xd844d24947846a 0x273e4e78270934b) (w 0x64c4c28a3f1799 0x29e65c98796947f 0x1bfe3f486470dfd 0x191e15786470ca1)))))))))) (q (q (q (q (q (q (w 0x23023f4c9e704e9 0x2c3c13a8277040a 0x8d408e48c182d6 0x48611a8120823b) (w 0x12da20ac2350829 0x8d408f44b7846a 0x48e11a8122823f 0x117222fc23508bd)) (q (w 0x8d422d445d846a 0x12d611a84b488b7 0x106a20cc2350831 0x8d420b441b846a) (w 0x118611a8460882f 0xe2a40fc235103d 0x8d41c6438b846a 0xe2611a8388871b))) (q (q (w 0x226a1c7c235071d 0x8d4311489b846a 0x253611a894c8c47 0x25124dac2351369) (w 0x8d44ad4945846a 0x197611a865c92b7 0x25aa305c2350c15 0x8d42e0496b846a)) (q (w 0x25ee11a897a8b83 0x285a4eec23513b9 0x8d452149e7846a 0x1fbe11a87ee942f) (w 0x27ea521c23516d5 0x8d43f949fb846a 0x29b611a8a6c8fe7 0x2e2a3fac2350fe9)))) (q (q (q (w 0x8d44b84a93846a 0x2a8611a8c8692e3 0x26a2568c23518d1 0x8d436b49a9846a) (w 0x2be611a8c968daf 0x338a57ec2351949 0x8d428f4b03846a 0x23a611a88e88a3f)) (q (w 0x34b2584c235168d 0x8d43e84b0d846a 0x2c4611a8d068fa3 0x2cb258bc23519e1) (w 0x8d46b24b1b846a 0x217e11a885e9647 0x2ada596c2351b0d 0x8d46ab4ab7846a))) (q (q (w 0x2d1e11a8d789683 0x358a5a8c2351b1d 0x8d46ca4b59846a 0x29e11a80a696bf) (w 0x266a5b5c2351c01 0x8d42ee499b846a 0x2dc611a8e108bbb 0x37a24a0c2351281)) (q (w 0x8d46694b7d846a 0x22fe11a88be9703 0x37fa5c1c2351ba9 0x8d40134b8b846a) (w 0x7ae11a81ea804f 0x229a455c2351155 0x8d435148a7846a 0x200611a88008d47))))) (q (q (q (q (w 0x35825c7c2351ae1 0x8d41954b93846a 0x33742818ac2846b 0x2b0e6c184948657) (w 0x2e562e488331399 0x2af251fc901147d 0xa5c5424abd8a1e 0xa645628abc950b)) (q (w 0x1c92562c1470a1e 0x1a2420c4bc78b92 0x2fbe18f872e97b7 0x301e14984c1060d) (w 0x316a4e7c9cf0ad5 0x21cc4e64c0f804a 0x17f439b875f0eb6 0x1a6a4e6c11d12c6))) (q (q (w 0xc7c3a287a708f6 0x8142b583bf0836 0x32142ff89cd0d0a 0x1a6e39184cb1282) (w 0x16ac2d687290e4e 0x130c0928139121e 0x169413b89db1366 0x15fc18883a30da2)) (q (w 0x1ccc5e389230892 0x276e0a68d3e8da3 0xd5426b805917e2 0x309618f86790d66) (w 0x271a616c31f0835 0x1a6c5b04c2f8272 0x8144ae890f139a 0x1ca426582770ad6)))) (q (q (q (w 0x26cc4cc85a507f2 0x1b445e38bc91732 0x1b4234dc7330b5a 0xed434d49cd897e) (w 0x27341d189c70326 0x52c39986d1178e 0x1ccc5e38cef157a 0x12f45de86d11202)) (q (w 0x362460944bd8da2 0x320433c838a8d37 0x1b4609085dd0c02 0x309418f86870835) (w 0x740ba46878e5e 0x19f44028120939b 0x243c08d872f06aa 0x4ec5a7893f0e52))) (q (q (w 0x248c1d181250272 0x248a08dc9010986 0x2ef408d893f8892 0x153426685af0d8e) (w 0x17b208dc71f097a 0x133456286af0d36 0x46c14984bd0a9a 0x262c1218c10957b)) (q (w 0x2e661498ca11366 0x2e6422283a31579 0x153456285af0236 0xec638411b897a) (w 0x1b2c1fd81690102 0xa4c2f689b317da 0x2fac04081e0957b 0x1a1c3934b9982ea)))))) (q (q (q (q (q (w 0x13b41e9890f0e52 0x11ac1df83fb0b42 0x2e6400280fb06de 0xc4c542814b157a) (w 0x130c49181390276 0x153456285af1202 0x46c1d18bbd097a 0x12bc5d640fb927e)) (q (w 0x248c48683d3084e 0x5ac41689951202 0xe8c07d850309ca 0x1534266811b177a) (w 0x20fc4ca40fb897a 0x77c266816d0102 0x266458283fb03b6 0x248c1da890d150a))) (q (q (w 0x2e245df83a306fa 0x16c208dcbbd0a06 0x2b041804687833a 0x1a1c64c8965107f) (w 0x46c0ba801d03be 0xa5c41f411b97f2 0x76c343814b0352 0x46e5fc811b17d6)) (q (w 0x5d62fe887308b9 0x1a1e20d83c50e55 0x24fe0ed8cfd03bd 0x3ec25e854d0235) (w 0x2401c8b72957b 0x52416d81c300aa 0x3ec1da83a90b62 0xe625e854d185e)))) (q (q (q (w 0x1e2c3c683c51395 0x1e9c1aa879880ab 0x1544e5c38b06c2 0x17f430088730cf2) (w 0xfec4d1890f0242 0x13045f889771222 0x12f42a683a30a92 0x704182812501f6)) (q (w 0x30bc2668c8b0072 0x2ef425e854d028a 0x16c201ccabd0e3e 0x25de25e854d01f6) (w 0x326a5e4c0fb0e55 0x1d125f6c11d12aa 0x102c02a831f140a 0x2f9c4d94c11878a))) (q (q (w 0x18e41804be78526 0x18e622285a507f6 0x19e40ea838d1901 0x46c3634c1390aa) (w 0xd84640411b899a 0x270a368c5dd0da2 0x10a418b8c130c02 0xe40c586d10176)) (q (w 0x2af438f8b4f12ca 0x2f241d189a30c72 0x4ec09c81250236 0x12f42a68a5901f6) (w 0xa4c41f411b888a 0x1534562811b0c73 0xc0208dc977097a 0x2f5c636814b05b2))))) (q (w 0x2b1441f49c38526 0x20fe4bb84bd0a9a 0x304c1aa8c110f4d 0x180464088730cf2) (w 0x177609085dd0bfa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(19,136352395354240),(28,616566985646655286272089997441),(30,8707709978488175976587),(33,8486466158036507517062),(42,104580127140965141401460814),(55,23575750664013640577925126),(66,34456636605016344623243279),(67,1080969473349263407),(69,25994783138088232987738118),(77,8117414157133615882380),(83,869295341987176495),(99,3173083196499941277706),(104,14362787991),(105,13577312604388663763017),(117,27202970889757340920266758),(123,120409073868934),(125,9187564039927309541505),(129,9150666047630171045977),(130,12885696545),(133,544755278406032920444406988938),(136,8301958174457740894356),(141,75264524615082320741015681),(142,157232310468630),(143,157232310468622),(144,157232310435854),(145,157231907782670),(153,85771571175457),(161,222104838832168),(168,31131758528153741401669642),(169,13208413748962376736809),(184,8523413684433464967302),(186,1292583676697788442),(194,102266997956777),(198,17833685210873310782750726),(201,1094496220117393614),(213,9150593984536695742522),(215,18438258805648117498970122),(221,8966158069548157690003),(223,869296994946195612),(238,96218408665131),(245,74961887142613322904313953),(252,1666398390298927154),(267,34456378341592113434738703),(268,34456525915544701768908806),(276,128105521250476),(282,9150620989088540393569),(310,554659404142397892452449386543),(323,127005942538286),(324,4427475312559356477480),(326,968376736571383955),(328,111612175433867),(334,136352328261814),(336,136351858475181),(390,216059672625224),(405,9187568552323835166900),(409,8929264587446643253417),(415,599232500292500697545736077446),(416,569518312424582741825109966982),(422,968374536944009367),(423,128107534688406),(426,1504258906229694478),(429,27506161805062804009533446),(433,15503794342),(434,190221619183627),(436,9187491979034602627275),(440,8043712773423704948874),(448,995390085313699978),(450,9187568551772401795216),(452,183623744045126),(453,183623744045070),(454,183623744012302),(455,1504245711217672206),(473,16174973073),(504,10469777441),(512,599232500034115663481835536518),(515,56826155070416369027793036),(518,5030639288877022623496438497558675),(519,69521315270132644193656966),(522,1540279456911474758),(523,1540279456911474710),(524,1540279456911376406),(525,1540278906820018198),(542,4427619445341766123592),(552,9150666051479267893455),(556,111829881506892948152139803),(557,1558296054712647754),(558,1558296054712647706),(559,1558296054712582170),(560,1558295504352788506),(570,14020606479782770327612),(575,1837521980522823709),(577,14315218390085811142728),(582,1013430327111737551),(584,121510733349021),(585,70375254491168),(586,3506304),(587,15033565217),(588,132503567761580),(589,539804123670973337397513945110),(590,63778184716348),(591,74962256262186366174445600),(592,12987052816778924777545),(593,4722803382613182726166),(594,34760233285634986286137366),(595,1558296054712623130),(596,1094492919300546707),(597,940931148387079202435282509884),(598,105561236906039),(599,66499000698578074529357971),(602,1585337444088905816),(603,12987084341976316444704),(604,1585337444088905760),(605,12987052816778052313120),(606,1121528813466951794),(621,1558296054712647739),(624,1008919579114192929),(627,34759827421229969580310534),(635,1288077325875019790),(653,986407080079843475),(654,1040449725517127703),(655,940939006663066538414115741722),(667,111225344837127087998795816),(687,132506252451997),(690,134704335896755),(691,1008926176184057889),(692,73450729886136376067539078),(700,1711431636585504828),(708,69521167570066619963170950),(710,11745321099),(733,111225898279994892218802223),(735,100063678832697),(736,3473536),(747,213856219643910),(748,8486466158039661658246),(749,216055242899462),(750,2564882458286289395898248079600159734160867342),(751,213308745809960),(752,34456525915544702910005266),(753,222652312666118),(754,224851335921670),(755,224853617901608),(756,3449143),(757,508942495980453905),(758,136902151209143),(759,3547451),(760,3121439),(761,8929206034601757237383),(762,4169432570757692915744),(763,19646963250823611354791942),(764,1117012566838542363),(765,34155733486838173420224534),(769,3514655),(770,24696987752),(771,218256548134952),(772,216057524879400),(773,3539072),(774,213310893555784),(775,3187043),(776,9187573042176412975271),(777,3186983),(780,3350823),(781,3186987),(782,17531121683048928624328710),(783,75264561576132710787383496),(785,1771099121151471960078),(786,3547439),(788,33851841631294956146851856),(790,3186995),(793,36272091640008663909163026),(794,2629943),(795,297140370178339762276472905775),(796,1121502422638190760),(797,11744403495),(799,3547447),(801,36271648864101102147436584),(803,36574249208843640758485018),(804,2213875028714106175502),(808,1711434386572542012),(809,1441187618846343216),(811,3088705),(812,3481963),(813,3547457),(814,576491542320398358),(815,3099395317538511470598),(816,3187015),(817,29017651170518961222123548),(818,220457719136328),(819,222657614946376),(820,224306009833544),(821,3318087),(822,25995004526041467670028294),(823,3318109),(826,3383631),(827,15033958433),(828,3481935),(829,3514703),(831,3187027),(834,3449175),(835,12618554794363857715222),(836,3514711),(837,202317723664461),(838,522467590057500701),(839,3394610780561505206286),(840,534855082268526168386226962446),(841,3514715),(842,1044962122311065775),(843,1288077325875019802),(845,5050919223808635981951043103998120),(847,123155772473377),(848,8855473062466562695215),(849,9150666050926625685601),(850,864776896872423488),(852,4722803380417313587217),(855,75264524642109967430238414),(856,3449191),(857,3481959),(862,69819635483805240695316540),(863,3416427),(864,199019188535338),(865,53332421574688),(867,9187564043226314096814),(868,74962256293718160435437736),(869,103915594293390),(870,11585073225236054728730),(872,4665464295145552085760443200749582),(873,3416435),(874,3449203),(875,544971292731113504),(877,576509136654090295),(879,1585337444088872992),(880,616566985868164852638690050230),(881,8929206034605582499975),(882,6510305312),(883,1824024375511933004),(885,118761684787223),(886,38688983926947801589170246),(887,1094498969097773234),(888,102266997989527),(889,1080977166776893528),(890,1941676),(891,8929174493463661822102),(892,3440768),(893,103915929821352),(894,38689869442725882091987023),(895,4464630029826597994525),(898,183624549392454),(908,132504104444049),(928,981870486714064929),(934,1810649),(935,616566683415326501548989210824),(936,8264925050529462878257),(937,569508639874179046496250413171),(938,118761685926089),(942,9150593984536427307062),(955,9150454357554816614556),(963,8929206021953145167936),(976,1117025214175617192),(988,1288149344155074582),(992,1116998272918487097),(993,113813011112078),(994,1360113478899417105),(995,35738087718944),(996,3383583),(997,2629919),(998,9150621011627119288416),(999,1441187618913452064),(1000,576496490458251296),(1001,3449209),(1002,1008908577555570715),(1003,3383599),(1004,193520556769345),(1005,13872496542763753201752),(1006,1035947773545725979),(1007,3383424),(1008,53330676514872),(1009,10469515297),(1010,3088695),(1011,131945757810735),(1012,7932924208295196278922),(1013,616567590663134072626495529160),(1014,38690090776633717054472224),(1015,70375254458400),(1016,9529835563),(1017,576523981134807078),(1018,544999334170386520),(1019,136355549880488),(1020,9150666051479267770566),(1021,111610229284998),(1022,1040449725315334286),(1023,16644964481),(1024,576527280341049392),(1025,14228775057),(1026,3547423),(1027,11142297321521979711530),(1028,123158188490785),(1029,11806425149669892284448),(1030,1855589160087068764),(1031,136355549552823),(1032,101167351095319),(1033,1288079525166710798),(1034,977397681265098894),(1035,1360119526280519694),(1036,123154966519841),(1037,824256598411174023),(1038,111225898316026437010137136),(1039,124523824041332731275509792),(1040,7637848342013284106256),(1041,8043712770668483002454),(1042,34456378341592113233592338),(1043,11437526296992653131814),(1044,96718788228419618752167965),(1045,3394610780563317276701),(1046,16175136973),(1047,13577348635934796931113),(1048,14430052502),(1049,2842752),(1050,2629947),(1051,842269349062525062),(1052,1035933474257379361),(1053,3514721),(1054,1085490668451897377),(1055,9187564039925564637313),(1056,102814874558598),(1057,316941969902793790644325449754),(1058,576514084792107040),(1059,3416379),(1060,2580767),(1061,707150362641645626),(1062,3099395317540793450536),(1063,123709890977999),(1064,1121502422168338592),(1065,1094495120471548102),(1066,3481903),(1067,15101231311),(1068,131955220815950),(1069,2547999),(1070,4722830383870988599310),(1071,4722830383871055749134),(1072,1040432131183337622),(1073,3416445),(1074,1794162),(1075,9150593972441799458873),(1076,1008926173768187931),(1077,120400483115059),(1078,15435980899),(1079,842273747645841542),(1080,2892111),(1081,3416411),(1082,4427506839406015512616),(1083,2744607),(1084,355822855616938001),(1085,16644833409),(1086,75263602093174969743147056),(1087,1966209),(1088,1121528812863414441),(1089,1044962120432017583),(1090,1040432130981970062),(1091,8929260079443331440723),(1092,864793938631483456),(1093,13208413754460270542886),(1094,9664208929),(1095,102816082436235),(1096,113812004266123),(1097,972895731307430035),(1098,1117025214578606248),(1099,134702658117778),(1100,100617059377294),(1101,70370891841550),(1102,72543814295617704243101838),(1103,3481969),(1104,123159933321309),(1105,131956429463696),(1106,131956428611680),(1107,104580127104928642834628634),(1108,1414162721741709338),(1109,4722659247634904252433),(1110,14631395466),(1111,981898531508961418),(1112,16175136940),(1113,132503567696041),(1114,1117025214175477928),(1115,8486484158686758821927),(1116,986406530055766216),(1117,1121502422168215697),(1118,851282596570955932),(1119,576527279736946744),(1120,38385170492571267276562905856058064922),(1121,17833685210871661313736710),(1122,1918659564040838266886),(1123,1918673076490464280582),(1124,17531416866987303042629638),(1125,1360119526213337102),(1126,199025228611682),(1127,1666398390298755122),(1128,4685796227187843842207020426387478),(1129,136343804387383),(1130,10469466139),(1131,869296995013304476),(1132,1116994973847191595),(1133,12482633771),(1134,1089975025887764626),(1135,132505379922124),(1136,13208332681418425950255),(1137,869298094323687584),(1138,1103514963975757970),(1139,74054823978158554413744268),(1140,576493741612089391),(1141,2454453841690544221455374980022290),(1142,1013430327178813600),(1143,1080959577744744497),(1144,1630365194092240943),(1145,10469728283),(1146,101167351906355),(1147,1094498418939256982),(1148,8486470663288824971398),(1149,24696987696),(1150,1040449725315760270),(1151,93468018196519),(1152,123709890977992),(1153,864776894657568827),(1154,118211594215559),(1155,995413729243398294),(1156,123709622509772),(1157,968389382498336903),(1158,136904298930380),(1159,14362787863),(1160,1121529363693240532),(1161,1035933475129811008),(1162,9187577558973267247304),(1163,233653469265962),(1164,96218677125259),(1165,8486326530506415587462),(1166,1630365194092503119),(1167,12953493664),(1168,1040432681274490926),(1169,16175079636),(1170,13651108585133172252722),(1171,123709555318944),(1172,1117016417008984224),(1173,7261870236196289693586831184281622),(1174,123709286875281),(1175,123709823721632),(1176,15052930516600733884422),(1177,126447528566823),(1178,119310837670039),(1179,1094495120471548054),(1180,96218677207186),(1181,136905573990569),(1182,819734300642893839),(1183,1049465169229766826),(1184,10552519480646496944150),(1185,927847086018904097),(1186,66528171720760),(1187,576511335945879578),(1188,576511335945879631),(1189,1121520016703504534),(1190,2066283061724913516558),(1191,1441187618644819997),(1192,8855450584058294812829),(1193,199019188731978),(1194,1288079525166710806),(1195,96718788480624495413166097),(1196,810744151469572235),(1197,1288061931168702486),(1198,10470162465),(1199,1040449725517127830),(1200,14315218372491477352488),(1201,3209985700644520198170),(1202,136902151184556),(1203,1085494518957400233),(1204,100617059385513),(1205,3408000),(1206,96718788444595699669467183),(1207,12953550881),(1208,70376529690716),(1209,12482781245),(1210,1855553423006335036),(1211,9187564039925564653697),(1212,1396163716999209010),(1213,576493191252230170),(1214,16107184225),(1215,12886179873),(1216,12953321529),(1217,1950088878576943126),(1218,8486475169637500305608),(1219,1630427867261919311),(1220,75264635363109005894017224),(1221,8486331036855090659496),(1222,1117012562409168989),(1223,13208413754460270772294),(1224,127005875363897),(1225,2031745),(1226,8560329705974331457736),(1227,1040455772629491847),(1228,1121530463808970968),(1229,70376529731676),(1230,1080992019110232231),(1231,98416425255046),(1232,891425031574052344718489616454),(1233,75264118786712700272099528),(1234,4722803382617142583313),(1235,4462635249165255837419295248351370),(1236,576493741612089370),(1237,1040450275608510671),(1238,1288072926284955665),(1239,4381532822761387011928986321420302),(1240,101167352135815),(1241,1121530462130938039),(1242,1585329197751664672),(1243,10551947485560401297437),(1244,2914918868503589240846),(1245,1842020077893926918),(1246,224855966539786),(1247,15090724729618744590346),(1248,224854490456104),(1249,9187568552321285054647),(1250,9187573055923462799573),(1251,106114483224733),(1252,75264561576132710451806408),(1253,12323460989013405065230),(1254,1035927981128999055),(1255,604188189753717388217981264050),(1256,4206317070394803175430),(1257,95669055742095),(1258,12618090910408166268998),(1259,14020606473187311190094),(1260,594280738806801738289658585130),(1261,9529835559),(1262,70370891874326),(1263,8486322008206566809616),(1264,111834788989416825252872242),(1265,106115489857593),(1266,576504186167099414),(1267,1504253408134668358),(1268,837748699420811279),(1269,12953550905),(1270,1414228695392411677),(1271,27506272508047443628711954),(1272,837769589873303595),(1273,33853797224871843798024232),(1274,869295894427836561),(1275,1666430276203339874),(1276,106115422855328),(1277,925800),(1278,202318730371176),(1279,30830486416546749686562822),(1280,75264524642109967228846280),(1281,118761684885527),(1282,190221619183645),(1283,73146875099735434166681735),(1284,7627077366491404415415201427030088),(1285,4543735177019214817893665893122188),(1286,1711438234930520156),(1287,8929206035155875692742),(1288,1085494518957547718),(1289,1085494518957662409),(1290,1666456668710273139),(1291,486442090029645853),(1292,1378133375638200343),(1293,116008611299462),(1294,118761685434439),(1295,199018182058061),(1296,1121523863249158325),(1297,1711434386572714076),(1298,30829305680793252013359110),(1299,127008761258150),(1300,1040450275608019079),(1301,1121523314097250473),(1302,15200693613226860347424),(1303,11806461204855794393129),(1304,1040455773166362759),(1305,1121529912375042229),(1306,1504252308622983182),(1307,9187568539678377894089),(1308,1085491220020125856),(1309,133055538454729),(1310,9187568546825404866761),(1311,69521536658088626178605256),(1312,1094477526137757831),(1313,35738087735338),(1314,8560329705972183711912),(1315,8929061901822569136274),(1316,8855473083357954695207),(1317,1540294300318351379),(1318,136903762043084),(1319,1121523315976560841),(1320,16107962497),(1321,8560329705974532849870),(1322,1121529363693281496),(1323,9187568552323835470040),(1324,1121529364297220297),(1325,75264487744115471537578184),(1326,11806492703664504242208),(1327,1441187618846277664),(1328,616564265785070719723181228206),(1329,162179173138438),(1330,59485386977857125768675234441385836614),(1331,14462706747891402465286),(1332,16712089801),(1333,1116992770998689846),(1334,576524531696156754),(1335,1842002485707882502),(1336,842273746773524627),(1337,123159866687693),(1338,1117015860943790113),(1339,10403111055),(1340,1117025762320228430),(1341,842273747646120104),(1342,8523238036351483216022),(1343,106115422945453),(1344,100065692762251),(1345,1044962122311327951),(1346,1121515068766822581),(1347,134704336044232),(1348,932325396946477190),(1349,113809252556943),(1350,9187564044322335940742),(1351,1121523865060548665),(1352,1504255607157899278),(1353,12323352882822884278286),(1354,1842034374364004401),(1355,6368958884011645846577117779017768),(1356,819750800968704143),(1357,1531994),(1358,1094493471136735379),(1359,16174973135),(1360,10552519480646496944142),(1361,8929061902373466005673),(1362,1040455772629557383),(1363,1044962121035997319),(1364,1089990971155439762),(1365,1040450275608486035),(1366,1040449725315375251),(1367,9150666051479267909830),(1368,1842022280406908934),(1369,12618090910408166268950),(1370,968382784086392978),(1371,576493741612023834),(1372,1121528813870399686),(1373,136904298930383),(1374,75264524615070225375027329),(1375,75264561490556619406639264),(1376,106115557187752),(1377,576510782230208526),(1379,972895730300936330),(1380,972895730904776839),(1381,8043712770121613295754),(1382,14020102016151365050397),(1383,968387729405624455),(1384,66528171753532),(1385,103916399558813),(1386,224854087524358),(1387,1441218405574549536),(1388,1747432393037717551),(1389,222657211752454),(1390,123709890822301),(1391,1819489987075645487),(1392,96218408689799),(1393,106115557032093),(1394,172627285393437),(1395,113811198722191),(1396,932356186829086859),(1397,102266326843558),(1398,74961702841851407526166688),(1399,8117409665079062012051),(1400,113811198886033),(1401,1049465169229701254),(1402,127005338452137),(1403,1414180314733207581),(1404,66526963761184),(1405,96218677100583),(1406,3473521),(1407,1896072624640639014),(1408,1117025214578606253),(1409,7584104490),(1410,130304208887976),(1411,1711438234930085933),(1412,925744),(1413,18438037404183536125165574),(1414,508942495980576800),(1415,1040432681274695830),(1416,4722632225487585665066),(1417,96718788228419618215272465),(1418,968391031765778567),(1419,53332488683552),(1420,8265073642925665427503),(1421,576487143736950822),(1422,1040455773166624934),(1423,1040449725651321031),(1424,69823804979453883109982342),(1425,38689205310399632579715104),(1426,8855274904080005603375),(1427,106115422945459),(1428,72543814313632103021019278),(1429,1878064824006098994),(1430,576514084724908064),(1431,11437499272096421175334),(1432,977399330801049742),(1433,9187577545776375972001),(1434,599232499111764944048062873743),(1435,127008760782983),(1436,11806208973588639514641),(1437,133056410730662),(1438,8486511180284925698087),(1439,1121528813870399654),(1440,576504185160384529),(1441,1414162722278776874),(1442,123709890879645),(1443,409863304178425888),(1444,1292566082363998234),(1445,1035947225669755014),(1446,1666395641519857714),(1447,113259361722383),(1448,4464621008333423632416),(1449,1121523862846480534),(1450,9187568547373482696884),(1451,8043645160598039691296),(1452,508942496047685664),(1453,1540279456911474743),(1454,123158188392481),(1455,4722884429816101527578),(1456,927843788289327131),(1457,1080966175620202523),(1458,1008892084880891931),(1459,202317723697256),(1460,7600923311624432263215),(1461,4722911480553876947000),(1462,927847080649941007),(1463,6973707025611310088330),(1464,846820508149126327687409426454),(1465,56826413423925238221193362),(1466,842272098110234792),(1467,8523413693231168536710),(1468,101716571013289),(1469,127008760193063),(1470,86446239720610822038487062),(1471,1117015867454546120),(1472,1585386924192571424),(1473,62266542601580736218923030),(1474,1035929631335964806),(1475,4464639043075850993704),(1476,1121529363625943209),(1477,86446239810705904330080278),(1478,12987016787981905813536),(1479,576510784042172438),(1480,1013429776415981724),(1481,1288072927291637782),(1482,50033081196573),(1483,1089950282781990928),(1484,69520835506150896605200518),(1485,7600878270131204579382),(1486,56826413423925238221193367),(1487,1035927977571672118),(1488,1532018),(1489,869297544769216672),(1490,842269348727054478),(1491,851283146326794409),(1492,136902151053472),(1493,123705796304985),(1494,972895731106365586),(1495,127008761045127),(1496,15101231249),(1497,11745288327),(1498,1080992019110371495),(1499,9187577558973266985127),(1500,75264561576132708304060583),(1501,13577348635934797389872),(1502,16175079625),(1503,136905372827879),(1504,8597223194671640666322),(1505,70374851731470),(1506,132505044000924),(1507,1572993),(1509,134705275625679),(1510,4908912642396202648349303235002568),(1511,131957033476281),(1512,1630362445313171503),(1513,1121523315976298665),(1514,65894353330339971014918343),(1515,1121502422638190765),(1516,118761685573767),(1517,1932092624492609558),(1518,1121523865061171383),(1519,136354474958935),(1520,106115154387104),(1521,131955691208848),(1522,136354475982937),(1523,75263602214816145382760598),(1524,101167351849095),(1525,11745411211),(1526,10552375365460568571926),(1527,126449676312647),(1528,132506251026447),(1529,8929075413172348158118),(1530,128104850071694),(1531,981898531710288010),(1532,16712081577),(1533,123709622509775),(1534,927841582420713487),(1535,208914793332796),(1536,1612351895497400358),(1537,202317723664481),(1538,128106460790951),(1539,1121520016837583031),(1540,106115490046133),(1541,11745214503),(1542,16174645353),(1543,109413756493959),(1546,1040455772629418127),(1547,9150670557824788324519),(1548,1103498469489172659),(1549,123156108116111),(1550,75264635363083714307678375),(1551,199019188731946),(1552,69521130766643865874161798),(1553,75264635363083714307678358),(1555,9150666051479267508390),(1556,932341339932188806),(1557,1585329197751689248),(1558,12618036865013211848726),(1560,1062225701984066208323351543830),(1562,1099002567986659442),(1563,1630356947285434410),(1566,117661100073106),(1567,8117553800061904306330),(1570,134706416476340),(1571,1090003059340124272),(1574,131957033582760),(1575,7626800101776549144912080545464376),(1576,1094495120471548039),(1577,28522192944),(1578,6899906541816393212043),(1580,1121523863517585497),(1582,6899911046515666509959),(1583,9187491977930661314694),(1584,977390530680995974),(1585,127005942538415),(1586,968375087236792467),(1587,1040432681274720431),(1589,4722776353871411855374),(1590,9187568552321285021865),(1591,1121529363692978356),(1593,11437499272096421175318),(1594,576504185160417297),(1595,132506252452059),(1598,14697832565),(1600,8486430115490425069607),(1601,828762948898177171),(1602,119857236893723),(1604,12214525975),(1606,1035947768780972122),(1607,1008926177123631179),(1608,118761685925911),(1610,101716369670293),(1612,837765749502435463),(1614,3357573160184586698769),(1615,9664061455),(1617,133605361377481),(1619,1396163716999208998),(1620,6125438744705404038538038238920710),(1621,96718788444595699669393440),(1622,1819518574713471015),(1623,1121502422369714342),(1624,1008919572671488015),(1626,11409670190),(1628,68010194907120753219731610),(1629,297140974715081595626671513649),(1630,224306882388040),(1631,6863017558368784269427),(1632,222109000056931),(1633,36271648864101102483046444),(1634,6125540256393235927987932551790632),(1635,10847144907794660253719),(1636,74962256293718159898493070),(1637,1842038771873669164),(1639,7627097173532032967984400132669488),(1640,233653469462570),(1642,113811198918795),(1643,100617059156103),(1644,113811735830663),(1645,213858971246598),(1646,1121530463808970936),(1648,1121528813937549483),(1650,123709890470033),(1651,1396207703839662130),(1652,11745214507),(1653,1121529914053157089),(1654,11745411087),(1655,1121529912375124149),(1657,213858702778378),(1659,106115490029747),(1660,12953493683),(1661,15053088153034193207368),(1663,162181455118376),(1664,1121528813467697312),(1666,891425031574052344718489354278),(1668,1657395039200673840),(1669,2176950012070290743302),(1670,1121520017106231513),(1671,2176963526717933445159),(1673,9187347838004714799261),(1676,222654258888719),(1677,1657395039200321581),(1678,1918673077040220094479),(1679,1842015682263474191),(1681,1414163272303001647),(1682,75264561576132708304052391),(1684,7261399777570449922909246547361830),(1685,103916131229862),(1687,10551947481162623344672),(1688,2398310943704054120463),(1690,1121520017038999712),(1693,9150404801458388541468),(1694,13651135613328006242354),(1695,11141234734),(1697,96718788228417418722279441),(1698,927827290380312637),(1699,14314966166514163875880),(1700,27203745788116975902408719),(1701,1121528813870096557),(1702,932341341542989959),(1703,702640709861343247),(1705,1824007880018452495),(1706,1103503417291497651),(1709,102816082665614),(1710,136351656190009),(1715,981863890114289680),(1716,1008927826391924880),(1717,1080949679992610877),(1718,1080983767806246939),(1723,1288079523153321998),(1725,53175245572228331539964286925090848782),(1726,1121528813870317752),(1727,981902378725490711),(1728,27506161791550352840015878),(1730,12027736552154121953286),(1733,3579087224651779645480),(1734,837769592356388891),(1736,2068966728099994729561739118305286),(1737,75263602219316446341030067),(1739,131955220652110),(1740,9150512902143969075257),(1741,16175136957),(1742,1121529913448792245),(1746,13208386727914703872047),(1747,85771571437601),(1750,11585672273262237646895),(1751,1080966172666880043),(1752,927843781712404495),(1753,8855364976073895190575),(1755,837755302261776400),(1756,72542412068313880431288347),(1757,1116978477548707933),(1758,13824811023),(1760,136902151168160),(1761,1121502421430018193),(1762,106115221397649),(1764,869297544500674720),(1766,8929075414271926919334),(1767,114856808228357050339016764),(1769,106115489833105),(1771,134703127920821),(1774,106115221528733),(1775,1085495066498629805),(1777,106114483200145),(1781,16175128745),(1782,8117553796212875042955),(1790,1040450275608486038),(1793,616567288468572639522555617454),(1794,1990746),(1795,981886983817609243),(1797,1121531010343166133),(1798,616567288431679147526644490420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546965,get4 s2546965 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546965 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243c2ee86d10f31 0x2c145df8bc5169e 0x177625e81250316 0xa5c2ee80390295) (w 0x4e438f883f0532 0x46c4e180fb0276 0x2af425e854d12ee 0x12f42a689771386)) (q (w 0x3ee0a68d048073 0x48208dc0610241 0x6c2f945dd80be 0x1b46375838c8be7) (w 0x26646be82491889 0x20fe124829a8dd7 0x2af640987cb14b9 0x1d3e1ce874f10ad))) (q (q (w 0xa1a562c277050d 0x2b1417b4b0583e6 0xce459d4bc99956 0x1f2c08f4c1182de) (w 0x3192589c0d91626 0x324449421d843a 0x12e41bb85449127 0x2b222a2c69d0d8a)) (q (w 0x14345434ac98196 0xe32543c5a90b4a 0x11c425c4c1380da 0x108621085a8984b) (w 0x47a1a7c34f0a2d 0x240674c2f81b2 0x25432f4c33800a 0x5ec0e74c3987da)))) (q (q (q (w 0x540bd8b0a9877 0x74c0e8808d0062 0x20143128121023e 0xf744af4b0b846e) (w 0x310e61d8cc49883 0x196c17d8b0b05f1 0x196c3128d7a9617 0x125441d84b49893)) (q (w 0x182a25ac5cd086a 0x315e0918c4b900a 0x12aa62dcbdd004d 0x182c3ef865b0dd2) (w 0x25aa255c5c90596 0x18fc6534c6590c6 0x31c634c848898d3 0xe3263cc19512f5))) (q (q (w 0x329a438c6df10e2 0x1f1263dc5ff0bd2 0x206c48d47c583e6 0x30a66a68c289037) (w 0x1e2263fc87308c1 0x5a44374c8783d6 0x13aa645c27304e2 0x2e40564c9382d6)) (q (w 0xf144a340b987c6 0x326e18b8c12992f 0x1c4a650c3c508c1 0x18dc3b04c9d993a) (w 0x308231bc7af0f66 0x69e0d389d3000a 0x5344e9c1db0e3d 0x329610787749843))))) (q (q (q (q (w 0x1c7a659c90f0835 0x78c38f49399272 0x331634984a6996f 0x6de0db81b10561) (w 0x1c7a3e0cd5d0f81 0x2f341f14ccd8d2a 0xe2c43b89ac979b 0x6962d781a490ef)) (q (w 0x47a516c7df1459 0x217c3ab4cd380be 0x117266fc8170ee6 0xf1420d445d878a) (w 0x25045f6876e99c7 0xbdc3ef86549283 0x33c602c86ca97db 0x33d66d388190f01))) (q (q (w 0x2a34012800506e1 0x33f631a8ca686e3 0x340e4ca834b09c5 0x1702683c27f194d) (w 0x36643bd4d11913e 0x28b444f881c9a2b 0x1a2420d481d8b82 0x48c209838e9a2f)) (q (w 0x7c451644138cf6 0x2cae595896a9a43 0x11dc23083651b01 0xc8418c887308f2) (w 0xd84376896b1292 0x5845f580808633 0xf1418c43219132 0x349e03681228633)))) (q (q (q (w 0x118409183870835 0x31d60938c74870f 0x12da48bc9170b81 0x9145104d2d88e6) (w 0x34ce14b8d9c9443 0x20fe2d0883f0b51 0x170269bc2970601 0x1f7c4ba4d398cb2)) (q (w 0x76a4bac52d0b8a 0x8aa4e6c1df139a 0x8cc2f04d418156 0x35360ff88fa8bc3) (w 0x27ca614cc2903c5 0x19ec24a49f38302 0x355e0f787d09aa3 0x229a48bc361122d))) (q (q (w 0xd8423047878f0e 0x16f26afc3c51ab3 0x6545924c6598ca 0x23126b0c1d303aa) (w 0xac4016800f0322 0x125430189dd023e 0x19a26b1c96b108e 0x21da6b2c42f0866)) (q (w 0x1214249487780c2 0x2f6c24a4d6f8b8e 0x31926b8c31f17b7 0x15bc4b84c658596) (w 0x7d40fd89609ae7 0xac20fac2f905ee 0x211c43988630a3e 0x1dd416888130bfa)))))) (q (q (q (q (q (w 0xd8443b41fb8b5a 0x20a228fc7170f26 0x2f1c4b548298252 0x35d63a0877e92c3) (w 0x1062294cd390a51 0x1da24eac9d51afe 0x1dd269cc77904fe 0x1e026bcc7a901d2)) (q (w 0x260c3054105820a 0x35ee14f83009307 0x25ea6c0c9cd0e3d 0x7c40e74d83841e) (w 0x36264248ae49b0f 0x18d6639863514b9 0xf421dec3510779 0xf4620c841b07d6))) (q (q (w 0x31942dc83f50af9 0x15f63ef86e90596 0x9f41638d0b023d 0x1f4440280c104f2) (w 0x2f1c305889b145a 0xb142ef4d8f85d6 0x365608c8cf3055e 0x277432e8cdb1a8d)) (q (w 0x182c2f788c31b2a 0x1ac6a3c2eb178e 0xb1c13e8d9580ce 0x195417c82fb1b1e) (w 0x363e1758bc70fbe 0xe3a1dbc951076d 0x4b42ee4d9980da 0x2bfe57f86f88bbb)))) (q (q (q (w 0x52a593c267164d 0xd5c6c94d9d94fe 0x89463785170622 0x9ac0ed43578436) (w 0x68c0ed4d938346 0x368615d81e29b3f 0x1e2a6d1cbc713c9 0x1e343ca8791124a)) (q (w 0x49418386768f2b 0x36a626387ae9b4f 0x1ecc3cd84a50f49 0x23ee0f888fa894b) (w 0x1e526d5c5e51ac9 0x368c37c86d5115e 0x368e5e384cd09d6 0x2fa413580bb040a))) (q (q (w 0x8942d780230196 0x36d6133886f1b4e 0x9ac6da8da10e3d 0x36d6437826717d2) (w 0xad60ec82b50601 0x1c7c396897d014d 0xad411289c312fb 0x9ac4378be91b6a)) (q (w 0x4dc69a42b584ce 0x338a4e1cadd0756 0xdfc02b4ce3863e 0x4944bf84071386) (w 0xd5c6d181450a22 0x13ac15e8bf30e3e 0x81463785af1b42 0x9ac05d821b0446))))) (q (q (q (q (w 0xad401180cb17d2 0x13344378b2704ce 0x34442a34407844a 0x25fc56e8d009a23) (w 0x368438f8da3024a 0x814637850d0b5e 0x9ac05d821b044a 0x99c01180cb17d2)) (q (w 0xad4203886f164e 0x101e52680ce856b 0x1d22286cb4d0f55 0x1d2628680db169a) (w 0x1d243a280db0f4d 0x2f1c4b089dd0da6 0x16942b6897f0e93 0xcac70180bb040a))) (q (q (w 0x99c6cf82250436 0x1eae2d7826b056a 0x101c02785390385 0x68400282230f56) (w 0xad4637850f0296 0x9ac133822517e6 0x239c60c404f8436 0xecc50541a19aaa)) (q (w 0x169462f84070626 0x2fcc027804b0342 0x143c701814b057a 0x88c1128c6f0656) (w 0x99c6cf80050436 0x2272027c26b056a 0x36a425241c38982 0x171c05342bd8f66)))) (q (q (q (w 0x14e65e38494894b 0x1e043d888a50b75 0xf1428645bb978e 0x2dc43c6450d8ab2) (w 0x22766c982b48f57 0x1c7a473c3fb07d1 0x1241c24a0b913a 0x3c456e810d009a)) (q (w 0x4942888b4d92fe 0xd5c2848b4c8a23 0x86c1128c6f0a22 0x494181804f056a) (w 0x14461338da704ce 0x2792347c68f0f51 0x21143c74b4d94a2 0x2d362d2842d169a))) (q (q (w 0x282c05d846d1aaa 0x13c52882670a22 0x169420180b697e7 0x86c11181a1021e) (w 0x1245a7889a8343 0x282c05d80f10342 0x2fcc0278a510a22 0x1d22024c267056a)) (q (w 0x16bc4508b4d0ada 0x142c180804914a2 0x144450580bb040a 0x86c1338c6f009e) (w 0x26bc4344049844a 0x17ec647450b9ada 0x1b4285868f1372 0x275c2f8811c8a17))))))) (q (q (q (q (q (q (w 0x142c3c6873d01b6 0x16942d7856d1142 0x13ac05d8317126a 0x142e00284cd019e) (w 0x142c078804b0341 0x2fcc024814b06ae 0x9ac10d8223044a 0x282c133804f056a)) (q (w 0x35ac17c40498a22 0x19542a1804b8f0a 0x68630087c9113e 0x1e4c3bd8d4510f9) (w 0x365a0d0c1a11726 0x151c02543579726 0x18043e4889f0caa 0x12e05d81a106ae))) (q (q (w 0x19e40678c9b0849 0x68605d8b930c02 0x6841abcb690f25 0x311463784ed0096) (w 0x12e0028c5f0b4a 0x282a0d0c2670601 0x124288804f0096 0x894111821b056a)) (q (w 0x25440d08bc704ce 0x88c62f85a51832 0x13c15a800504ce 0x239c2d240498092) (w 0x317c2d2404b9552 0x12615b80488343 0x72c26385470f79 0x208a285c4d709a6)))) (q (q (q (w 0x1ac42dd850b08e6 0x1f7c37c889b0d8a 0x3554261450b862e 0x99c11181a118be) (w 0x99c6d382b5000a 0x133458e4511824a 0x17ee02c889a8be3 0x101e002839b080d)) (q (w 0xe9428584b90b75 0x2ec2058407084a 0x14e441d8c6f09da 0x12c5e387df0d8a) (w 0x1c5a203c005019e 0x21c44d805f1a12 0x1f7c36285af080e 0x144415a80bb0446))) (q (q (w 0x99c63784ed178e 0x894593871f0436 0x126027889d0092 0x13e14a850f18dd) (w 0x13c1398a7d1a49 0x86c112814b052a 0x312c409404f8092 0x99e23989a4844b)) (q (w 0xad605388e90ee1 0x188a203cc9d0f49 0x171c396450b969e 0x130c224892c8a23) (w 0x4dc2ddc3ab19ca 0x1a3e5e389fc826f 0x33723a4c4731645 0x5241d9857f0536))))) (q (q (q (q (w 0x160466e429b828a 0x273c51947bd851e 0x1606147821f0b02 0x10a411c13b060d) (w 0x70a020c041110a 0x5ac38f404398c2 0x2c3c2b08d2490fb 0xa4c13982711846)) (q (w 0x5845754885804e 0x11ec0fd489d8296 0x16ac3d48d6d0e8e 0x22742fd86ca83f7) (w 0x2ec2d584cb0b02 0xc04183812518c6 0x38322fdc0270526 0x17ec6e68c1d049a))) (q (q (w 0x9c1498c630602 0x10c62d45fb910a 0xc541b5839509be 0xe52021c0210016) (w 0x2bdc381436b86f2 0x17c42387090e22 0x4e45be86230bfa 0xdac26f8c5b089a)) (q (w 0x293c18a80430192 0x2ec013857f0aba 0x10e2d58125029a 0x26cc2d184dd139d) (w 0x9c14985ab0086 0x70a021c26b0e3e 0xa4c4d985a309be 0x256c3ba41c3804e)))) (q (q (q (w 0x2292226c1250e8e 0x150408e8db90276 0x1b14301844d0a8e 0x49438f87df092a) (w 0x13b418082e5060e 0xa4c38f80a718b6 0x7cc380444d804e 0x11240e185870086)) (q (w 0x52c226871f0276 0xa4c18380bb02ce 0x1c7c053872d004e 0x161c02f81fa8087) (w 0x4ec22481c30e2e 0xb9422680430f62 0x1c7c05381670296 0xc1c09283010176))) (q (q (w 0x101a021c0270526 0x16ac3b887b10ea2 0xb9c63781350272 0x10c4c58145030e) (w 0xa4c1838301024a 0x9ac38f80a7004e 0x382c0e183068087 0x27720e1c0270526)) (q (w 0xb963b8874301b2 0x247c092813b026a 0x51c0b981c3014e 0x8405d871f0086) (w 0x70e09d82e48087 0x1ec43a881951635 0xb9c09c871f0ee2 0xc044c58307028a)))))) (q (q (q (q (q (w 0x53438f80a70526 0x1d4431142e584d6 0x2f2c4d544078f62 0x101c62f81a11866) (w 0xc1c092807f0012 0x840a680bb0526 0x934172407f80b2 0xa4c03f8301176e)) (q (w 0x70a03fc71f014e 0x4d405d80a7024a 0xa4c021807f060e 0x256a021c71f004e) (w 0x8c40a407f9b12 0x26cc0d0844917d2 0x17b401341c3912e 0x9c14981c285cb))) (q (q (w 0x22845ff41c38146 0xb0c0e182b4889b 0x9c657820505ca 0x752021c71f0086) (w 0xab43268855193e 0x73a0e1cb25032a 0x211c69141cf832a 0x70c39181cf0c42)) (q (w 0x53416183070276 0x9cc38f85ed040a 0x10c013829304e2 0x10e38f80a70e5a) (w 0x2d845a78b49185d 0x49409c82c30e7a 0x1dac14983070602 0x29c3c78027040a)))) (q (q (q (w 0x70e2fd871f0086 0x53418381250a15 0x70c1388caf0176 0x10c01382931b66) (w 0x1e3c41185fb0e3e 0x17ec38f80a70086 0x32ba021c0270526 0x87c6778d33176a)) (q (w 0x10e43f80428387 0x73e02189770a21 0x73c10fc3a310f5 0xb0c15a41cf8086) (w 0x26cc10285ed180e 0x9cc01380a3112e 0x73c0138293195e 0x93466e898a839f))) (q (q (w 0xad614985ed047e 0xb964c58d4b0295 0x2fa42d5839906e1 0x377c6a58a8d0d36) (w 0xad414985ed0296 0x1376617871c856b 0x87c013450b8c06 0x1c7c0e782b5043f)) (q (w 0x137439141cf8086 0x150643d8026856b 0x6fc5f0813917f2 0x6fe3938043039e) (w 0x73e4ee88111351 0x2f1210fc293043d 0x87c183830105c6 0x52c6ee8bc48b0f))))) (q (q (q (q (w 0x87e10f83070b0e 0x87c0a381451139 0x10e02181bf0e4e 0x52c137818716a9) (w 0xa4c16d82b705b2 0x6fe2f685ad0a82 0x302210fc0430a82 0x5842a0c14b05b2)) (q (w 0xa4c53f804f04de 0x2d540c38d9c8b0f 0x26ca2fdc2931c16 0x203c6e085fb0982) (w 0x9ca10fc043043e 0xa4c65785fb8092 0x10c407821f0c47 0x10a10fc0430b5a))) (q (q (w 0x31b42a0469b8b5a 0x87c0218bd70d36 0x9e4c980268087 0x202c39840438086) (w 0x231a10fc60b0cb6 0x10d425b454180d2 0x17ee2fd826e8d37 0x33a0b2c165052a)) (q (w 0x36ba1f0c3e107b6 0x49c385473d83e2 0x2f1a093c1330e76 0x1c2c440398072) (w 0x103e003840e8267 0x32aa2c4c5c914b9 0x174425c480f8ba6 0x21ee2e38d2c9023)))) (q (q (q (w 0x20aa0f5c5cd03d5 0x17442a2482b88f6 0x173e2e789568a8b 0x12ba3f5c3110fd5) (w 0x2f1c64344af814a 0x225e2e48abc910b 0x2c4a055c0ab084d 0x172431a492d8252)) (q (w 0x10601d80408c6b 0x266a42cc8591b9d 0x172c40049578b8a 0x174e2e98bc89003) (w 0xeda4bbc40b13a9 0x17543f743b78622 0x26962e58cce9337 0xbe22eac5d50fd9))) (q (q (w 0x7aa3f6c2eb178e 0x2b045e341eb8b16 0x26e62e58b6a935f 0x21c2195c1490655) (w 0x28c05548718ba2 0x273e2e18d728157 0x1022e4c5c918c9 0x17443f74041800a)) (q (w 0xede18983b68ba3 0x22c235ec4730d79 0xa6c37a49d58a06 0x70429d429b977e) (w 0x14ee0628c2c8383 0x2c1a2b1c5630849 0x4e426149d7859e 0x181c315820293fb)))))))) (q (q (q (q (q (q (q (w 0x18ae36583048c0f 0x9a505c1610e3d 0x35c43974a339b82 0x10b4021887f0e52) (w 0x2eda52ec027088a 0x9c41398d250ac2 0x9c1498a5d0176 0x29f617385ec94bb)) (q (w 0x272428b81c3028a 0x10c1c18be306a6 0x4e401382930b52 0x297652e8a330276) (w 0x36455ec2d1039d 0x1dd45b18abc95ef 0x9c43f82930e8e 0x2af65198139024a))) (q (q (w 0x49415a8c530c01 0xa4c55e8b050272 0x28cc0308a5d004e 0x2bdc3844a5d8086) (w 0x21fc1498a5d0e06 0x4e409d8125004e 0x18e40134a5d9466 0x29742fd81670c73)) (q (w 0x9a55ec0270526 0x16b45dc4af78bda 0x17ec55e8af705b2 0x2976013829314ba) (w 0x2fa40f0497d92fa 0x5ac6338b0f133e 0x17b255ec0270526 0x188c1498be916de)))) (q (q (q (w 0x28c005802712fa 0x9c1498caf04e6 0x1a7433a89ca8147 0x7ec064872d171a) (w 0x16ac45082710016 0x22745dc8ddd0ac2 0xc1c31c824d024a 0x10c43f80590bda)) (q (w 0x28c5db816902c2 0x25f452e8abd0526 0x14b450b41fb804e 0x52c36585ec8ac3) (w 0x28c0b080270386 0x70e0fd897d157a 0x2edc0e18dd71771 0x28c0138abd0526))) (q (q (w 0x35bc38e40a392fa 0x7ee6a883548387 0x226c05d834f16a5 0x9c1498e0d028e) (w 0x3a443b434f90fe 0x16ac1c187a5191e 0x1840fd879b069e 0x21fc38987710f5e)) (q (w 0xd3a43bc04314ba 0x10c030897d8b56 0x90c3088bb8942f 0x33c4d9827104e6) (w 0x1cfc3f78ddd085a 0x285c39781fb0ac2 0x2400280270526 0x18443f88770146))))) (q (q (q (q (w 0x35444e545618086 0x10b45f388f88c23 0x1a7408d89b50176 0xe0c33e8675100a) (w 0x308a33ac0270086 0xe0c13888f90aca 0x1401382930086 0x13b460145658146)) (q (w 0x1a744da842d0b52 0x48430087c9113e 0x158430885650176 0x29c38f80270526) (w 0x10c030887f10ee 0x1ea46bc851e8ac3 0x147e2b080430706 0x25f43db81fb0f3d))) (q (q (w 0x10c03085610a3e 0x13b462c451f90fe 0x21dc01389fb0fde 0x147e28f871710fe) (w 0x16ac54883610edd 0x7ec3b6834f0cea 0x21fc43b80a3000a 0x1c2403087730eea)) (q (w 0x15a20fdc51f0086 0x2d3c5dc84070176 0xe0c38f8e0b014e 0x1452e887f0086) (w 0x17ec5db814d0146 0xd3e013829303f6 0x5840a58c55027d 0x28c1a781a314fe)))) (q (q (q (w 0x7ec2fd8a5d1b82 0x6fa0fdc0270526 0x25620dfc02714ba 0x1c45db8161049a) (w 0x9c14985ed0146 0x67c173416183f6 0x4d40b08d2b03b2 0xa4c03885ed060e)) (q (w 0x6fc0fd80a3004e 0x4d403f874282c3 0x9cc6e082050176 0x1dc40138293195e) (w 0x5146e18a7c80ff 0x29c03f8173028e 0x7ec0df81610e3e 0x1452e887f004e))) (q (q (w 0x49418340a38146 0x9c14980a302c3 0x3704092807e8147 0x9b203fc0270c46) (w 0x1ec403f81bf8ea2 0x10c1c1871f014e 0x9c3118a5d10fe 0x28c013829318c6)) (q (w 0x10c1c181be80ff 0x5ac38f80a70f62 0x297443f80a300fe 0x121c2a88632837f) (w 0x23c45ff85b901ba 0x1afc43188a91a46 0x75206ec2d1108e 0x65406e862100da)))))) (q (q (q (q (q (w 0x6fc4fa8743114a 0xa4c2c582530ee2 0x10c0b3814d004e 0x5ac38f80a70f62) (w 0x297443f80a300fe 0x28c03f81670c72 0x71454688b080ff 0x1fc5eb85fb18ba)) (q (w 0x9a051c0270526 0x28c38f40a78b0e 0x352c4ea40a3814e 0x28845fc82e481bb) (w 0x1fc1388021151a 0x59e01382930bda 0x8143b8806d0c91 0xb0c0e2804302ce))) (q (q (w 0x53425280270bda 0x180c5c941678146 0xb0c0928d230c9e 0x32bc10285ed060e) (w 0x1dc414982730176 0x12940b380270146 0x306c36541678086 0x1c7c18383011bba)) (q (w 0x6fe013829302ce 0x9c1498c1b060d 0xb8c190814a83b3 0xe0c5f481d91b8a) (w 0x59c38f83010086 0x7660df80270526 0x6a461983ad1499 0x93413889b3027e)))) (q (q (q (w 0x22640a58cf905c6 0xc040df81d903be 0x28c0b3871f060e 0x28e013829300fe) (w 0x1304491857f1365 0x29c0518cf9045a 0x9c149807f060e 0x268c1d48a86814f)) (q (w 0x29c1388c5f019e 0x2ef463180810012 0x1fc02183831046 0x9c1498be90146) (w 0x17b40dc81df014f 0x180c15a4167804e 0x1c7c1c18b4f092a 0x208c02182e702ce))) (q (q (w 0x4e401c81250526 0x8fc03f80a31466 0x13a021c0270bda 0x10e021802717ae) (w 0x28c51984c117b9 0x240d4404f804e 0x29c12681df0342 0x143c54686390296)) (q (w 0x17b4051807f009e 0x10c138826f0042 0x262a027c0270526 0x374027814502ce) (w 0xa4c03f85ed0086 0x7bc3804027804e 0x1ecc6d48afe8087 0x1434443404f8f5e))))) (q (q (q (q (w 0x1c9203fcb2b0da6 0xfc439640a3804e 0x146028810e814f 0x1daa06ecd5b0e3d) (w 0x35620b3c78d01d2 0x137c2d441a181d2 0x76606d872a837f 0x47a0fdc1650295)) (q (w 0x1caa136caa11c0e 0x1fbc39642938342 0x1c0048080856b 0xb96625811e85c7) (w 0x1e943c788a5122d 0x29d43c4432194a2 0x101e69c8756869f 0x1d943c2827f0f7d))) (q (q (w 0x129613f8588890f 0x1c9a286c1ff0fa1 0x1b43c9450f871a 0x15861df8a048a3f) (w 0x1d8a2b2c6610d69 0x1641c74569818a 0x17b648685a88b0f 0x15a21ffc3ff14b5)) (q (w 0x105c20a8b5b1736 0x180647787d08ad3 0xeda310c3770cc5 0xede1d28bb1076a) (w 0x15aa311c3ab1212 0x2a7411384a90b3a 0xf7c0dd84cb081a 0x215a0ddca9d044e)))) (q (q (q (w 0x295a1efc9ab07f2 0x83c37f440d8e9a 0x167601387208953 0xe2a319c833094d) (w 0x131c4c7463986c2 0x32147034649863e 0x5d60ba811c8ceb 0x1bfe5e388330f0d)) (q (w 0x2ada209c6030825 0x2bd438f473f832a 0x1db6441871e8ea3 0x1e1e3bf812d0e21) (w 0x1c7a419cd8d0ebd 0x203c243486397ea 0x31fa17bcbc705ee 0xd844b085390826))) (q (q (w 0x19243d3441380da 0x2b2324c7ad0f32 0x10cc23f487781a2 0x296223fc4b90fb2) (w 0xa5c5d147d98a9a 0x60c0bd84d49107 0xdf61be8bbe910f 0x2c6c32a82550ca5)) (q (w 0xb2c0ca87df11d2 0x194e263877284ab 0x201a44cc4350fdd 0x1aec28048a9832a) (w 0x256603e871e8a03 0x2ada4bec4ef1b49 0x1c5a4c7c9a91a1e 0x1c924d9c785025a))))))) (q (q (q (q (q (q (w 0x11cc25a49cb911a 0x27d660b81e093ab 0x2c2a50bc0270ced 0x1944dd4a2180be) (w 0x28ce0f78a209377 0x29463d88da912a5 0x304216bc2d70e89 0xe8c28a4a5b8b5a)) (q (w 0x29765a284c28a2b 0x2d7409385150b3e 0x14560c48027024a 0x296c0c483a31899) (w 0x20ec5c08b1894eb 0x1c7a53ec495145a 0x2f1c53e8a8d99b2 0x9dc2d780a3004e))) (q (q (w 0x145653a8a5b0a2a 0x144a53ac1651899 0xdc2289ca7506a6 0x2fa40b4802506d6) (w 0x359c25b43718bf6 0x2ec10282bd0bba 0x9cc137849717ca 0x180c41d8027178e)) (q (w 0x2fd41d1871f092a 0x2f1c5fb8519030e 0x144c1b885ad004e 0x145400280a314b6) (w 0xaf628a8be90b5e 0xdc63888d3d0e35 0x2692289c02716b9 0x4b438d871509de)))) (q (q (q (w 0x2d1455d84c28a2b 0x49c28a81250bbb 0x1b7428982f51366 0x1f7c516865b0d8a) (w 0x9c5e380870c16 0x2a3413b8a5b0146 0x1fe03f896a824f 0x1403e8c0f115d)) (q (w 0x1c5203ec1270b5e 0x1e1c0968515924a 0x145651085148f0f 0x1e1c28a8a330e21) (w 0x23bc38f8729178e 0x25ac369860b0146 0x296c0138bc700fa 0x1f62d687330b5e))) (q (q (w 0x49c03e82051361 0x49e02f871680fb 0x145624a87ef1861 0x1400d8023115d) (w 0x28cc38947878b5e 0x144c30580a30fde 0x9c5e3807d0746 0x9dc47a8b2a91df)) (q (w 0x1ed445583c50b1e 0x2f1c38987a50f66 0x28cc38d47b3804e 0x28c47787b3086a) (w 0xe8c289860b0f0e 0x16b40138bc700fa 0x28cc38747b38b5e 0x9c5e3860b0f66))))) (q (q (q (q (w 0x1f41d185130146 0x31bc13b8a7c8f67 0xe8c28987b316a6 0x16b40518027178e) (w 0x1e1c03e82bd0b5e 0x29ea03eccd90e3e 0xaf613982750312 0xe9450b8be50569)) (q (w 0xad603e8027178e 0x17ec4c583a71a49 0xad40b2807d1482 0x144e2dd897e82cb) (w 0x1e1e0138125142e 0x59413b83a7043d 0x1c7c0518027178e 0x59603e82b50f0e))) (q (q (w 0x17ec2818277043d 0x1e1c0b2816f154e 0x1f40518027178e 0x1dc66b871f056a) (w 0x28cc305407780fa 0x1dc458687b080fb 0x9c5e3821e82cb 0x1dc391421f8e3e)) (q (w 0x1e1e16582ae856b 0x19a44ee89bb1615 0x10bc21987310a8a 0x1fba217c7df0c16) (w 0x35923d9c027178e 0x1cc4217854515aa 0x2f1c17687b30fbe 0x1ca4051800d004e)))) (q (q (q (w 0x1cc2176ccd90e3e 0x1cb4176842f96b2 0x1c7c05182b5043e 0x1f2c4aa421f99b2) (w 0x1c50342b58b12 0xb2c1d1842e85db 0x1c8c66c871f0146 0x4942ee897e8a8b)) (q (w 0x1516013854511df 0x151247ac4451591 0x2b222a2c8f500ee 0x355a47ac399149a) (w 0x2f1c39187010596 0x1c7c50b83a7004e 0x23d403b80a319b2 0x10b43d948f58a8a))) (q (q (w 0x23d42a2821f1592 0x26960658ace8f67 0x26c60658b151005 0x28cc0138bc70c15) (w 0x9c5e389b10e26 0x336438f85450f66 0x28c47a8545043e 0x242a10fc545142e)) (q (w 0xfb41e745458196 0x23d6013897e8f67 0x20760f8881d15f1 0x2fb4422858f0939) (w 0x2cdc0b68cc8893b 0x13940c48c268b1f 0xbd429f85b88313 0xa142c885369217)))))) (q (q (q (q (q (w 0x346466045378506 0x16460ca8817100e 0x183c68c885d0991 0x79c0f685df0286) (w 0x16460ca88f10b22 0xc541a585631425 0xdf452689c51332 0x2a640108ace8ac7)) (q (w 0xc52010cb1d1642 0x1bc42b5436b86d6 0xf542bf84270b4a 0x1bc63aa89848ad7) (w 0xdaa3aac5eb0e01 0x26ac1ea836b866a 0x26ce0ff87009363 0x15ae1ea8bc10ad5))) (q (q (w 0x8a24ddc935107d 0x8a6183891f13f2 0x2ec06287fd0e51 0x18cc3c74a0780b2) (w 0x15f636c857c8c67 0x14945218a950aa2 0x2bf432c852d1686 0xb2c4ba860b0bde)) (q (w 0x15f654a857c8aa3 0x16244d4811304bd 0x18fc32d8279040e 0x1ca236cc2cb0c16) (w 0xe2420a879708a2 0x1a2433d85210a9e 0xe3400784188a9f 0x2541b383cd0bc6)))) (q (q (q (w 0x153c2ad895308aa 0xd1c1a484f10f76 0x1254344867b0cd2 0x25ac3698afd0cb2) (w 0x25d41fa853d0ffe 0x66429685c90596 0x115634186730ef2 0xc2450f84c70c85)) (q (w 0x172457e865908aa 0x1ffc296857d152a 0x7dc0a187790a7a 0x1b3426689fb03fa) (w 0x15442be854d041e 0x1ffc30585ef1612 0x1de429682cb0a7a 0x1de429e87ff0db2))) (q (q (w 0x47402e8cda8613 0x31dc51c44558242 0x15460c88b868a9f 0xeae26183ab1219) (w 0x9822bec2c313c5 0xc1c1618277131e 0x190e305863f060a 0x8b236ccc771a01)) (q (w 0x5cc05582430bf6 0x2ae6be898b0b4a 0x38c4ee809108c1 0x10624c5c4950d26) (w 0x30ba20cc31f086a 0xe1a424cae51092 0x22ba1c3c3c7017e 0x2fb24c7c395008a))))) (q (q (q (q (w 0x2a544e089750472 0x28862818ce0942f 0x28ce0b4816b03d5 0x138a51ccc410015) (w 0x225a520c5030726 0xf7c1dd489780c2 0xa7a1efc9090986 0x247c1838777174e)) (q (w 0x340a52dc027060a 0x197253ac5030746 0x2f1c4ee8bed054e 0x3a409142a785d6) (w 0x40407f865094fb 0x1c7c66c800a81ff 0x1c7409c83068203 0x2a865fd87269533))) (q (q (w 0x170c2c987df0db9 0x1843804aa78ade 0x1c7c34a87c11046 0x138c18b8c6b1b32) (w 0x1b7433c859309da 0xd843ef85c104ee 0x1cac2b789450b86 0x16b42d78733099a)) (q (w 0x2a842228735085a 0x25d449187309577 0x111439a843f18fa 0x26c48f80b6957b) (w 0x1c9409c811106fe 0xb0c16882cb0e3a 0x1c8c21f8909157a 0x26e22189011576)))) (q (q (q (w 0x170418b86790e09 0x14f42e587f9016f 0x2aee31187008223 0x261a55ec43f1245) (w 0x170c2e081110cb2 0x26c3958abd0e62 0x2a8422287350886 0x4462b789748137)) (q (w 0x111439a84ef13f5 0x2af4398809b0e5e 0x248c1ea86f08887 0x131c53649878746) (w 0x1bc439983bf0ade 0x1cd42e183a3130e 0xe2a4c3c72f0886 0x49403089ad08ae))) (q (q (w 0x170440286791292 0x1c041df872b0c16 0xed4378803907a6 0x261c22184c31246) (w 0x16ac0c94aa18e4e 0x110c5508a3f14b2 0x132c3774987930e 0x261e1d189868ddf)) (q (w 0x2f0a52cc20518cd 0x1c041d1872700c2 0x2a8639a85c3076a 0x2da382cd510e09) (w 0x1bac26184250072 0xe8c3938aa114ae 0x2eb205bc443130e 0x109c6be8b3f04d2))))))))) (q (q (q (q (q (q (q (q (w 0xed45a087009543 0x1c9c05d854f024a 0x1cac1e984270746 0x170c2218923016e) (w 0x13342578aa10e6a 0xebc48083a90746 0x2dc39583d3084e 0x2de4c384431246)) (q (w 0x1c9c2d587050e55 0x1cd421283170b86 0x248c05b89c507aa 0x2de22189870746) (w 0x24021d4cb0d0e61 0x188c46a43af9946 0xbe40ff8701039e 0x1c945e380b70e62))) (q (q (w 0x7fc09687c685f3 0x2d7c17c8720895f 0x25fc41480d904ee 0x12bc38086230e3a) (w 0x1cc416587df0caa 0x1ccc3928bc7016e 0x1654179854685f3 0xbe617c87228a9f)) (q (w 0x1c944bf812d1575 0x1cac05d8b8e8e0b 0x381246acc511452 0x2ec43938701112e) (w 0x16a42bf827710ae 0x1c8c17c87050b42 0x26ca44bc4430e4a 0x13b42b585f51762)))) (q (q (q (w 0x1c143918725112e 0x110c05b873105f2 0x2f1c3e08bec8ad7 0x2fac00545f58e4a) (w 0xb2c2fa8a9d02d6 0xbe438288d50e4a 0x15ac2218bc70e46 0x1cac05d89368ad7)) (q (w 0x1ee22facd2f1726 0x37f44d580bb07c2 0x19543e485f50e4e 0x15ac38f81f114be) (w 0x1c8c3928bc711aa 0x2dc39882f90e0a 0x2f1c3ef43e18886 0x1fac5d887548ad7))) (q (q (w 0x1c8c39280b70e62 0xbe61f0870505f2 0xbe439a84ef0c09 0xf8439780b70e62) (w 0x247217cc56b0d8a 0x7fc58443e1898e 0x1c745ca8a9a8ad7 0x1c041d286230e4e)) (q (w 0x1cc417c87250ad6 0x158439542f9816e 0x1cac23d89ce8ac3 0x14b42d685af0e66) (w 0x1cc417c89fd0e3a 0x2e822b5c443016e 0x15ac236852d139e 0x15ae39a80b70e62))))) (q (q (q (q (w 0x37221d7c3af0325 0x1d3c1d78abf052e 0x2dc22184bf1752 0x46a25fc56b05f2) (w 0x27322fac0610da2 0x2a0c38f829916ea 0x2c2427681f30b52 0x215c54284cd13f6)) (q (w 0x201433d85f50e4e 0x1714013860b092a 0x4942b580b70e62 0x12fc261813b0e02) (w 0x76225fc2f90886 0x1c9c3788c7507b6 0xf6e2d684be83b3 0x21cc21288530ac1))) (q (q (w 0x26b443c85fd062e 0x4ec38e870101b2 0xebc26189fd024a 0xf6c39182f90886) (w 0x18442444bf8e4e 0x49409d871d0e02 0x1c9c22184c313fa 0x1c8425f8733041e)) (q (w 0xf6c39182f9004e 0xe161bd83848ac3 0x171416880df16bd 0x188c480871d0e56) (w 0x1ccc2b083850762 0xbe40138721097e 0x2dc39883db0e46 0x171416889a881bf)))) (q (q (q (w 0x1cc43f58733041e 0x36442b80270e42 0x37c3a789fd0e3a 0x1c8c17c8443016e) (w 0x17a4639438587b6 0x12c39985ff04ee 0x2ec1e983d51282 0xe145558dfd1356)) (q (w 0x215c26189fd024a 0x2dc22180df0e9e 0x1c8c17c80270e42 0x2e3c395404b87b6) (w 0xf7c05d83d3024a 0xe5c1d28dfd1356 0x1c8c221839d10ae 0x2dc39885cb07b6))) (q (q (w 0x1caa06fc04b0e6a 0x1c7426189010952 0xc445f189510276 0x9c39080b70886) (w 0x1cd41ed872305f2 0x339c27443858096 0xd4e1a583531062 0xeec49381250be9)) (q (w 0xe145d8870106a6 0x1254402863f0cf6 0x110c399820f0c16 0x1cd42e583db0e46) (w 0xbe401387210096 0x2dc39880df0e4e 0x4ec2fa870086a7 0x130c402867b024a)))))) (q (q (q (q (q (w 0xd4c1d7860b092a 0x172c22180df0e4e 0x12c39a80b70e62 0x2ec47b40df85f2) (w 0x1c74380895b03b2 0x110c09281390276 0xf6c30588050e46 0x1cd42e582f901be)) (q (w 0x76605b87310096 0x2b7437789ed0e39 0x213c1ce88570e56 0x17bc0ec84c3075e) (w 0xf6c39184430c16 0x37c02587350b96 0x1c720ecc0b70e62 0x213c56e872b0952))) (q (q (w 0x1c8c0138721073a 0x1ccc025873507b6 0xbe422184c303b2 0x1bc41df88ce86a7) (w 0x1b543918733041e 0x1c841ed81d90df2 0x12c39a85cb004e 0x110c05b873101be)) (q (w 0x33a21a9c35305f2 0x1c7c6c1838580b2 0x1c040f980d9185e 0x49409c813b0e3a) (w 0x1b14402854706a6 0x76439987df0c16 0x1c8c06f872f09de 0x2dc39885cb07b6)))) (q (q (q (w 0x9c390804b0e6a 0x18ec156404b85f2 0x20fc5ef40b7965e 0xbc458d40df885a) (w 0x11c430641d9956e 0xb1c461435388de 0x4c439643af829e 0xf7e0ca8b1087b7)) (q (w 0x83c103820d0b21 0x17041ef86250cb2 0x6140a542078c16 0x1c7c221c307123e) (w 0x1ccc391820f07be 0x171c2d585af1bc6 0x9c390872d024a 0xfc424b83db0e4a))) (q (q (w 0x378c689446f8e5a 0x5dc0c644719b86 0x3040a589a9156e 0xc14321891f0586) (w 0x1c8439685c7138e 0x3a41ed8725004e 0x494053846f0e56 0x2adc0c58b7882ef)) (q (w 0x25bc48f82c30296 0x1cac0748de3060e 0x1cb42e380a708de 0x1c7c1ed8725024a) (w 0x1843ad417782ee 0x1843cb418d8e0e 0x211439643db8e36 0x12fe2e686de8953))))) (q (q (q (q (w 0x277444d80d913d1 0x2f1a274c89b1a9e 0x27e424c4561923e 0x2f1a24ccbc70ffe) (w 0x158424c82991b92 0x12665e38307178e 0x15861088209118d 0x1cb224cc49911b5)) (q (w 0x171c43f84990072 0x1ad468244999326 0xe44c9456b8bae 0x16ae02587288b23) (w 0x192c2f48981165d 0x55c5e3820f055a 0xa7c15088b28b5b 0x1d6a14fcbc7004e))) (q (q (w 0x1cdc3af882b0746 0xa642d68ae30db2 0x1264013829f097a 0x2f1c17e82c30a22) (w 0x2f1c1838723048a 0x26ba14fc5110b22 0xa7c16d83071166 0xa7e2888bc70b22)) (q (w 0x26bc6f585c30f75 0xbf401c885085fb 0xbf65e382db05b2 0xe8c3c880630c71) (w 0x1e9c156864d0cf2 0x1dcc3b186d9041e 0x153426686c70e2a 0x2f1c0138039097a)))) (q (q (q (w 0xa7c17e82c30932 0xed44c981c50a22 0x164418240638a22 0x18e0318511178e) (w 0x16aa14fc9630b55 0x18c43f42fd818a 0x12660368a7c80c7 0x10b42228ab30e51)) (q (w 0x16460308354897b 0x8a618282291b35 0x2ea44b28d4b1399 0x144401c8307060a) (w 0x2f1c031871f004e 0x2592031c87f1326 0x264c18383050372 0x1442031cbc700c6))) (q (q (w 0x264c43f80630072 0x41c1c08aee8073 0x52407682df015e 0x1e12031c12512ba) (w 0xbcc45f41078222 0x1f7c36284f90a8e 0x1b417243818072 0x271c05342e58072)) (q (w 0x125a082c125020a 0x12c409283f108e2 0x1c54096878288e3 0x16ae01c896c8a23) (w 0x344224ac0390929 0x2e6438f45ad8072 0x171601c8b408b87 0x1c443d484af0edd))))))) (q (q (q (q (q (q (w 0x172e649871e8b8f 0x29b22e6c3c50d19 0x17fe01c83c50ade 0x25c231cc0e90f0d) (w 0x14d601c84790a6a 0xe2a1c3c0e3070d 0x12446f6463b93de 0x7344c1464386da)) (q (w 0x192e01c8d83041e 0x1612116c54d0459 0x153426645858a9a 0x15762ae8732899b) (w 0xbd217dc03905f5 0x153411542f58072 0xfa62a683e88457 0x12da326c0390dbd))) (q (q (w 0xe42cb44b78072 0x166601c85988b2f 0x16522c9c0390b25 0xf5439945958072) (w 0xf661ec873287ab 0xf9a1f1c54d07c5 0xe42db43e78a9a 0x16f601c85bc8b6f)) (q (w 0x16e22a1c0390a85 0xe425c45b98072 0x16c62a685b08973 0x1cca2bfc57f0e65) (w 0xe42a34227844e 0x1a3601c889a8a8f 0x2442368c54d11c9 0xe435446df8a9a)))) (q (q (q (w 0x197601c865c8d53 0x1b6a377c0391085 0x153450746db8072 0x1bb601c86ec8e0b) (w 0x28223a7c0390fbd 0xe430547558072 0x1be601c86f88c17 0x17023c3c03912d5)) (q (w 0xe44a445c18072 0x1f2601c897a8f73 0x295a3efc03913b9 0x153453447ff8a9a) (w 0x20c62a68a3a9057 0x1bf2421c54d1479 0x153451b46fd8072 0x21262a68a46908b))) (q (q (w 0x27223f7c0390fdd 0x153459a48538a9a 0x21fe01c88d090f3 0x1fca44bc54d14a9) (w 0x15345dc47f38072 0x22fe01c8a6c9137 0x124a468c54d172d 0xe425144938072)) (q (w 0x23562a68c468947 0x26a246dc54d1711 0xe463548e58072 0x23a601c88e891ef) (w 0x34923e8c0390fa1 0xe468d49118a9a 0x252601c8b1a926f 0x279242fc03910bd))))) (q (q (q (q (w 0xe4596495b8072 0x25ae01c8ab692c7 0x313a4b6c0391a85 0xe45af49718072) (w 0x260e2a68e0c92f7 0x2b324c3c54d13c1 0xe45c149938072 0x26b62a68aa29353)) (q (w 0x1cca455c0391155 0xe435147eb8fd6 0x10062a684008d47 0x17ca4d7c039171d) (w 0x153437b45f38a9a 0x1b8e2a686e28def 0x8d219fc54d067d 0x153419942358072))) (q (q (w 0x230601c88c08667 0x21720c9c1930e65 0x153446e485d8072 0x251e01c894691bb) (w 0x187a24dc0390935 0xe44ec461f8a9a 0x27162a68a789367 0xcaa375c54d0dd5)) (q (w 0xe4612432b8a9a 0x276601c8b0a9393 0x28b24eec039192d 0xe462449e18072) (w 0x27a601c8cde93cb 0x2f3231bc54d0c6d 0x153405c49ed8a9a 0x27be2a68c448173)))) (q (q (q (w 0x24b2414c0391051 0xe46c1492d8072 0x283e01c8d629413 0x35c20fac03903e9) (w 0xe418c4a298072 0x28b601c8ac28633 0x245a294c0390a51 0xe434d49178072)) (q (w 0x28de01c8c568d37 0x1d2251dc03917b5 0x1ef439947498072 0xa6e14d87328f7b) (w 0x73a51ec54d18dd 0x15343ca41cf8072 0x291e67587328f2b 0x13a52ac54d1551))) (q (q (w 0x2caa027c0390a9a 0x15342f84a578072 0x239e2a688e68be3 0x1cca4ebc03913ad) (w 0xe430845818b02 0x99e01c82668c23 0x180237fc54d0dfd 0xe428646018072)) (q (w 0x297e01c8bec8a1b 0x2832534c03918f1 0xe41124a0d8072 0x11fe01c847e844b) (w 0x1f20ddc1bb0e65 0x1534206407d8072 0x1cfe01c873e881b 0x3482319c0390c65)))))) (q (q (q (q (q (w 0xe440e4a6d8072 0x127601c849c903b 0x1fe2a6803900fd 0x242a176c54d05d9) (w 0x26c4399490b8072 0x2ae2a680aa9363 0x1cca53cc54d1a81 0xe412a45638ac6)) (q (w 0xe42a6851484ab 0x1cce01c898a8a2b 0x22624c5c039142d 0xe42a748998072) (w 0x76601c81d88a9f 0x81a1efc03907bd 0x153459d42078072 0x12a601c84a88a9b))) (q (q (w 0x1e0201cc03909d1 0x2f8c1f444e982ca 0x22ce0a288b287d3 0x125250bc74f0dd1) (w 0x165253ec47b198a 0x15bc2ca4a85981a 0x2a763a786dc9537 0x2662550cd5d13c1)) (q (w 0x131c6684aa3949a 0x2aae3c88aa98b82 0x196448b8c8d0a49 0x10d43d64ab78b82) (w 0x27b44c24abb8f4a 0x2af60b581e093db 0x43a55fc0af021d 0x6f437a40b5816a)))) (q (q (q (w 0x1ef42658580837b 0x1ef63f987448deb 0x3002561c7f30ee5 0x83c5cf4acd89de) (w 0x1dcc6d28756959f 0x1e0c6d2875895cb 0x1dd42e8877095df 0x2bde107865c95eb)) (q (w 0x48a57cc20f14d1 0x18842dc4aff80d6 0x1be2310c56f0ca2 0x3282328cab30d0a) (w 0x2fec4fe4b05805e 0x4e42ee4b07968a 0x2c2e3a786548bbb 0x2842587c83113d9))) (q (q (w 0xf1452b434b8696 0x2c4602f885e9423 0x34a20cfc19f19a9 0x6744e64b1383d2) (w 0x195c3e74145828a 0x97232bc27f0b2a 0x1d7a58ac25f198e 0x26e258cc757044a)) (q (w 0x192c51b4b1b886a 0x2c8e13b85888c97 0xf061e083f5117d 0x2da592c3f707c5) (w 0xfe41f140b7841e 0x2cae05d89e4964f 0x1ed2596ca6d0f61 0x9fc3e7498d931a))))) (q (q (q (q (w 0x16161898584966b 0x2b4217acb0b05e9 0x1dfc39d8b0b88f6 0x41e08387889677) (w 0x1f625a0c3610f59 0x240a357ca010d5e 0x285c5ff490392e6 0x2d0e2968aa8942f)) (q (w 0x329a0e7c277039d 0x10d44cd4b45829a 0xbb606582ec9693 0x2c42371c0cb0dc5) (w 0xb0c05b41f383e6 0xb7418240b784ee 0x2a265448b5c9623 0x24542d282690be1))) (q (q (w 0x2945458394969b 0x2d5602c868c9517 0x9c05d8725111a 0x17c3464a8b9516) (w 0x2a2e545839496bf 0x2d725afcb5f0e01 0x2ec0138b5f0096 0x17c41b189b096bf)) (q (w 0x2b24148800a86c7 0x2d7c38f80a5083e 0x2b2405287fb1516 0x286a148ca8b083e) (w 0x1e022f8c41f1592 0xfec48a8235165a 0xe841b1871f0cee 0x78c1d28803074e)))) (q (q (q (w 0x9dc20f8ac9004e 0x17c4148807304d2 0x11654585f1008a 0x169c6bc84ed0d1d) (w 0x156c6d486a30092 0x1be43ef86c50daa 0xd8c13782050e9e 0x107c01383bf0176)) (q (w 0x13a024c3fb07aa 0x1ed43d887af09de 0x5344ce85a7046a 0x78c5a6845083c7) (w 0xfec20f8ac90092 0xe8433b83d5099a 0x9c1d28803074e 0xdb41488073008a))) (q (q (w 0x107c564800b1516 0xe945f24045814a 0x1be43428417193e 0x1ca466c871f0d1a) (w 0xefc05d80cf043e 0x2232022c045014a 0x28c0228677074a 0x1641ca4045804e)) (q (w 0x345c24a40498d1a 0x1142118c3c819f 0x369438a4045814a 0x22643c441e38e0e) (w 0x25cc3b442918f02 0x359c25c43639206 0x11406843a18e26 0x200c24b8048883f)))))))) (q (q (q (q (q (q (q (w 0x107c21183d30176 0x148c0d8861c8b4f 0x148e23385a68363 0x11602280a51501) (w 0x108c005801b115d 0x148c0528045083e 0x11610387088037 0x6e00d804b083d)) (q (w 0x2961f283e710c9 0x28da1f2cbdf082d 0x132c61a441f81d2 0x29240e387c48a47) (w 0x1c7c5a78a368b4f 0x187609c89268be3 0x297c3e883f51975 0xe321fac975142e))) (q (q (w 0x31742fd463b8c76 0x2d2a347c149051e 0x271c22147fb883a 0x26ac00d8dfc911b) (w 0x240a493ca4d1207 0x1d344814973888a 0x20146768120933b 0x240c21f88149357)) (q (w 0x1a3c0fd443f866a 0x1a3e113800a83f7 0x47a40ac41d17a9 0x2e82073c06701ce) (w 0x1bfc3be49b1899a 0x7fc09689e08dff 0x165c2b989f2938f 0x22e448345738b32)))) (q (q (q (w 0x286e074872a9173 0x1c4c3d884af0ee1 0x23cc3ef4a818f02 0xbc6178849291e7) (w 0xc5c19a86db0e51 0x2b260648c409517 0x1d943df84a50ee9 0x11cc3774b2d8f0a)) (q (w 0xbda377c7810efe 0x29b217bc74f0caa 0x1ff25a5c7931a2a 0x2d7e3948b4d8176) (w 0x2d8e0908d530239 0x8ee119823b1421 0xac071801313fd 0x1a343ef80cf0866))) (q (q (w 0x24aa508c3c50ca2 0x164a495c0c102b6 0x13d627a84d3068a 0x118401589e70cbd) (w 0x10c41ad88f708b6 0x297a1adc3c5086e 0x201430541cf839e 0x197e6418cbe88b7)) (q (w 0x216e12f885b0239 0x109403989090779 0x22b447e43bd872a 0x2da6430871e915b) (w 0x1fb43e7817f152d 0x178a54bc65b0bde 0x25e41318cad02b6 0x34c44a44b6b818a))))) (q (q (q (q (w 0x2dbe2e088551196 0x57418f89e70925 0x178c2f286171aca 0x1a34072806b0fde) (w 0x125433d895b0fbe 0x125433d863a93cf 0x2cd43e584f68c77 0x2c6058810a8f97)) (q (w 0x3325bac51f146d 0x9c4874b818012 0x157e2af8d009707 0x18a5c3cc9915d5) (w 0x9c3bb40638012 0x126e152849a8eef 0x2e264818a5512bd 0x1da439d845b185d))) (q (q (w 0x1fb415481d088b7 0x196c312811f171f 0x2e5629c860b0c06 0x2e5e013812d0ed1) (w 0x9c3b4807d0e3d 0x5ac5f54b97972e 0xe9c5cb87089733 0x1bac6f64b979732)) (q (w 0x193420686a5085a 0x2ce43c082910926 0x182c32d84951076 0xe8c47e872916ba) (w 0xe9c432802706da 0x232c0a68c14881b 0x189438f840d00b2 0x21942668b990c16)))) (q (q (q (w 0xefc067440d972e 0x5439486431737 0x2c7451387030032 0x2b7c0a680d90bc6) (w 0xa402c88171196 0x663058625074e 0x1fbc56f84330ccd 0x1c4c5ae87ed0926)) (q (w 0x641ca83a31042 0x1cfc32a820b0426 0x1c2c165874f11d2 0x133c1d38027081a) (w 0x21942668b990e3e 0x662d78b9706da 0x9c1d18a890241 0x2ec24a860300b2))) (q (q (w 0x102c2ec807b0ea6 0x21941b68009000a 0x10b4326872c881b 0x1f7c5b287708e07) (w 0x9dc2c680aa8ea7 0x36ec23587cf1102 0x7ac249846d0d4a 0x182c32d8027000a)) (q (w 0x1c0c21380bb0ea6 0xd8c1e984951076 0xf4c3218cf5004e 0x219401383a3153e) (w 0x1034394839f074e 0x662d7836d0032 0xd8c2c6871f085e 0x9c4bf80a3004e)))))) (q (q (q (q (q (w 0x9c5ac845a8157 0x1d1c4968716881b 0x21c20687850eea 0x164039807b0e3e) (w 0x9c1b188f50032 0x10be0438b08881b 0xa3c210445b804e 0x3644b5442196a6)) (q (w 0x2fac0a687bd1586 0x2e6466a83170316 0x1c0e432836d15d2 0x1c7c22d86010f09) (w 0xd8c47a80190e06 0x1a94249445b804e 0x1cc41d284e916b2 0x116c013836311ea))) (q (q (w 0x1762274c0190e3e 0x1d4a300c36d000a 0x241c05d83ff0d46 0xdb430083d308d6) (w 0xe943e18b99062a 0x103422d84e90736 0x641b680ab11ea 0x214c3518a808157)) (q (w 0x1fec1e988571006 0x6c37b816b0c02 0x1ec57487c30c86 0x2194013836d000a) (w 0xef2206c0ab0032 0xdb4321830f065a 0xcb400d8400865b 0x21e21dec865000a)))) (q (q (q (w 0x241de86011866 0x1fdc27143bd90ca 0x3582197c32f149e 0x1c7a200c05900e6) (w 0xedc5ef442f885e 0x137c20a85a1085e 0x5342008395062e 0xf9c36886f707ee)) (q (w 0xcbc32183bf0036 0x125430586890c4a 0x1ca426683330e62 0x2194013836d0012) (w 0x2ac20683bd0e3e 0x8fc116432f8032 0x2f3c0a08271021a 0x215c00d84cd1506))) (q (q (w 0xcb4039803707ee 0xcbc47e8903133a 0x2ac079840d077a 0x2194013836d0012) (w 0x1cba00cc5af0032 0x21945f5814d0fe6 0xdb447e8ae9062e 0x17ac383401b80f6)) (q (w 0x2ae3b287590eae 0x215a086c90f0fbd 0x16343e189011972 0x110a116c07b06da) (w 0x1ec2d781250c56 0x2ca4052846a847f 0xdb403d80091146 0x70a052c58d0036))))) (q (q (q (q (w 0x2940cf8443026a 0x8fe11f85af0e5a 0x2404235890f1735 0x2ba418b87c3047e) (w 0x1ca403d836d0b1a 0x22c211fc0190036 0x2fac0cf832d980a 0xdb45748019047e)) (q (w 0xcb61968bea847f 0x67c1b6801915d2 0xef63a68c3e865f 0x1ca448780df1475) (w 0x301411f8317074a 0x2fac0b18ae90032 0xdb4002801b0bb2 0x31406740df80f6))) (q (q (w 0x4941df80ab07cf 0x294480822d08d6 0x16bc11f832f01be 0xc5c00d87290b1a) (w 0xdb403d8ae90f86 0x243c067401b8032 0xf4c3948395062e 0x64245846b077e)) (q (w 0x1d82052c85706da 0x1d4a055c7651022 0x1c5a06fc0bb0926 0x1f1446a4045808a) (w 0x8b43e287be845b 0x8b4468871a845b 0x243c0678728845b 0x2b3c329423f877e)))) (q (q (q (w 0x62c116855514ae 0xdfc31286d5008e 0xc5430586f910a6 0x23f41e98b31153e) (w 0x1f0c2d7801b0e3e 0xefc00c886506da 0xdb41ca8317047e 0x17c27b40478032)) (q (w 0x124c30187610e26 0x37c45c8729092a 0x190c236837b0d3e 0x1c7c052804708d6) (w 0xdb43e185af0036 0x264c3b840478032 0x1cc2052c8a50e86 0x124c0928809101a))) (q (q (w 0x24043a786e9014a 0x16bc235864308da 0x29602383a706da 0xf4c3448cb30e51) (w 0xe5418b8803092a 0xefc023801906da 0x11e1b687c3014a 0x2960238073092d)) (q (w 0x27f42ee83fd15d9 0x123c4e5846b0212 0x11c01b807306da 0x1cc4ae80a5024a) (w 0x123c4ae40df808e 0x8b4246846a845b 0x1cc1b680df014a 0x2e0c02440a5808e))))))) (q (q (q (q (q (w 0x182c31289e9010e 0xe8c42b817107a6 0x1c7c00c80050726 0x11c03980590036) (w 0x13342d7846b014a 0x126427836d10ca 0x1cc20085a713bd 0x18944f48a9f010f)) (q (w 0x16bc2668b210c16 0x1c7c00c800507a6 0x219402380590036 0x8b605d812081bf) (w 0x1254301874d084e 0x1641b680df08d6 0x36b206fc0a5008e 0x190c2368897139e))) (q (q (w 0xef41cf85ef08d6 0xdb42a4852b153e 0x189402c89e9010e 0x11c2d788650c16) (w 0x8fe00c801b0e3e 0x15bc44c8da90aa9 0xff42d0810f1b5a 0x8fc1df86d108c6)) (q (w 0xdc00485490382 0x1b542f78049014a 0x2a7c1de83990df2 0x182c31289e9010e) (w 0x16400c872910ca 0x37c2d7801b0e3e 0x235a0e0c36d008e 0x70c31b423f9166)))) (q (q (q (w 0x14642c58a8704ee 0x13b4572853d047e 0xf9211fc6f90d62 0x43c084890f1666) (w 0x1b4423183fd047e 0x125434485af077e 0x13a084c72910ca 0x11ac23684b9167a)) (q (w 0x78c0f78aef0212 0xef40e0854b09da 0x21c54f839f0732 0x20ec31286b113d2) (w 0x2424a860b0df2 0x16400d871f06da 0x294023803700e6 0x37c43285af0092))) (q (q (w 0xe4c0b840378032 0x64002801b006e 0xde0238865099a 0x1c52023c0c50d19) (w 0x180c66989df0fe6 0x1a7c18b8865092a 0xdb41d383950746 0xec07980d50032)) (q (w 0x12600d871f006e 0x179427889310fe5 0x1dd43b98ae502ae 0x192c391404f95f2) (w 0x3543908729018a 0x219400c801b0e3e 0x98a039c03701f2 0x55c02780878422))))) (q (q (q (q (w 0x192c51b877300d2 0x1be4358860b0c7e 0x2f4060804e814b 0x1ac4039840b014a) (w 0x12439088650df2 0x1c7c00c80290706 0xdc07c80d50036 0xdc07980a68093)) (q (w 0x13c1d2895c809f 0x25aa027c03701e6 0x27c439b875705a2 0x3143ef40738e3e) (w 0x35400d8073014b 0x1ca402780f901e6 0xec1b6804911fa 0x300200cc019006e))) (q (q (w 0x16a432f84ed029a 0xde02c822c8037 0xee1b081b1186d 0x12660086b30b81) (w 0x9fc2cb855304bd 0x1ce0b58af0809f 0x278416a82850bbd 0x1d3c32a8ad70fa2)) (q (w 0xc7c5258d4881bf 0xc415740f399c6 0x95c3ef4109855a 0x6dc2de41b191ca) (w 0x49448f41b7859e 0x78e59280ac8383 0x245a11fc1310ed1 0x12cc4ee42578a5a)))) (w 0x97e08b81151566 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(12,14698537099),(13,7261719197535719407898357727649895),(16,69823804979453883109982376),(19,1581239),(27,157240297381920),(28,6862891436129814577174),(29,7342474940275581871033313390575622),(30,8707709978488175976587),(32,7896138809287613046923),(33,79169199677487),(34,8855274904079804260368),(35,47832447057934),(36,63228898762790),(37,1843415),(39,7626953570371634206016490975977494),(40,66497856833785376934101137),(42,104580127140965141401460814),(49,842272645986779169),(55,23575750664013640577925126),(57,1040445325658415249),(59,963884132261617799),(62,35737282281489),(63,8486484122404553154610),(66,34456636605016344623243279),(67,11437499269896189689875),(69,25994783138088232987738118),(77,127008694280407),(81,1499200),(82,47832447057946),(83,15033663521),(85,106394327572149126222495776),(88,4462657536921223530864991035064458),(90,66498779238556251163148428),(91,777520043395941468405949227063),(92,36225803845735123880726898429438091379),(99,3173083196499941277706),(103,47834259308566),(104,14362787991),(105,13577312604388663763017),(110,102815948193838),(111,1747463180235702304),(115,1288079526508888075),(117,27202970889757340920266758),(121,56826829551951518652948248394123624463),(123,120409073868934),(125,891425033308082321392344514600),(127,14020070494798304485403),(128,932345737978658862),(129,9150666047630171045977),(130,123156912668705),(131,9150666030031340830780),(132,1414163272303001611),(133,544755278406032920444406988938),(134,117659958247450),(136,66528171925564),(141,1288072926284922897),(142,157232310468630),(143,157232310468622),(144,157232310435854),(145,157231907782670),(147,1080943082922696719),(153,8486470650642897944723),(155,136904298438801),(161,222104838832168),(162,1035930730847658157),(168,31131758528153741401669642),(169,13208413748962376736809),(176,12953518113),(178,72543814155945083973001248),(179,981897980947316763),(184,8523413684433464967302),(186,3394610782210772647958),(187,123155033579553),(194,102266997956777),(196,9150666051479267647654),(198,927841588460568591),(201,995415378846400626),(207,113811198943371),(208,1558295504352829499),(210,120408201593003),(211,8486466158037782855851),(213,9150593984536695742522),(215,18438258805648117498970122),(216,2213875032562933694490),(219,14020939676883748233242),(221,968387731620257906),(222,1941675),(223,9187518998981891260583),(224,12953493537),(225,10469777440),(231,6751801097942783492122),(236,19647221496230696597069850),(238,96218408665131),(241,4422102624257213091369524367876211),(245,1035928528602734689),(249,508963386433069073),(250,117277610963797497126060049),(252,1666398390298927154),(253,1121499123834781831),(259,62126366842927),(267,34456378341592113434738703),(268,34456525915544701768908806),(270,968375087236817043),(271,136903090692231),(274,50031738748942),(275,100617327632498),(276,132504104689824),(277,819754100241612915),(278,157240296472590),(282,1117019163707097185),(285,517963990765641781),(287,864793389546553377),(298,292766415063482415),(299,62128514523178),(303,103367400765086945106993167),(307,53332421500945),(310,10552519497145680920590),(323,127005942538286),(324,4427475312559356477480),(326,968376736571383955),(328,9150593972435423854624),(329,1558365323341193275),(333,75264524642091273383190642),(334,136352328261814),(335,8301287064988356444186),(336,136351858475181),(339,2398342472750273396758),(346,3357600187830268854294),(350,8597025012095827361942),(363,1035913683047817277),(369,113259563843727),(370,43433863675930),(374,7932937721842857205875),(376,436899745752391729),(378,35738154893360),(379,614090802119094909275252056096),(380,15101255872),(381,1441187618644951072),(382,15099944983),(388,9150422796068910014519),(390,216059672625224),(396,63228026216527),(400,8855446081557708406826),(405,9187564043223495450739),(406,8892226959921154195595),(409,8523413677836462268531),(415,569518312461471699435135221875),(416,569518312424582741825109966982),(421,132506655146185),(422,968374536944009367),(423,1117015865776078881),(425,1747449987975569480),(426,1504258906229694478),(427,8855365002462174257199),(429,471006293541859169428238257925715126272006),(433,105565599793213),(434,190221619183627),(436,9187491979034602627275),(437,8523364152535823220878),(440,916150590515426508145647042576),(446,136905372786893),(448,4464621020979015458849),(450,11744403471),(451,104584702257691367991533587),(452,183623744045126),(453,183623744045070),(454,183623744012302),(455,1504245711217672206),(464,12987516754064486694928),(468,1080899648656629792),(469,1121520017038639249),(471,1318507670755836604823419540815878),(473,16174973073),(475,123709554925713),(480,517967839459205205),(488,846853145309220564801958363154),(490,118211795902578),(492,117112149532786),(493,1117005966950203407),(495,32439284416559),(496,13355960685452182904911),(497,981902380739747955),(499,47834259308599),(500,72543592907666668718784627),(504,10469777441),(506,4427732050174582161440),(511,9187559539076595622088),(515,9150449853955188408377),(519,8486488680436113793171),(521,7083959599704616329242),(523,1540279456911474710),(524,103367622153040725921095702),(525,1540278906820018198),(527,50031738667022),(528,9187523502031762809013),(542,4427619445341766123592),(543,1040455223410811022),(545,869296994409349280),(550,14020534422193027555388),(552,9150666051479267893455),(554,14352854951277199802385),(556,111829881506892948152139803),(558,12765664863547799822362),(559,1558296054712582170),(560,1558295504352788506),(567,15034179617),(568,136902150463521),(570,14020606479782770327612),(575,123323420545417064317452317),(577,14315218390085811142728),(579,9150666030035837517881),(584,121510733349021),(585,6510313504),(586,428),(587,15033565217),(588,10551947481162623344662),(589,8043708236829399711766),(590,36573585126074030047592480),(591,74962256262186366174445600),(592,12987052816778924777545),(593,436899743537512470),(594,11806461178467112640544),(595,1558296054712623130),(596,123151477047328),(597,4464621023177971605563),(598,105561236906039),(599,62126769528849),(602,66526963794007),(603,1585320401323098144),(604,193520556802080),(605,12987052816778052313120),(606,103372345069028722682322966),(607,1585333595798175776),(614,1859699),(621,1558296054712647739),(622,1288115259294613518),(624,1008919579114192929),(627,34759827421229969580310534),(634,113652235457531251960594505),(635,1288077325875019790),(640,15053083657681976754216),(645,1932130006008594446),(646,508942496047562769),(647,183632266838030),(648,1035933477075992609),(649,9187491964187369938977),(650,67707889642668919229775894),(653,986407080079843475),(654,1040449725517127703),(655,1080977167783157775),(657,1099004767009914994),(660,6577274922),(666,63779258458189),(667,911160443089448252067805667385),(668,3506368),(669,12618036865013211848759),(672,1918673076490464280591),(673,1657386792527921200),(674,968389382498607239),(675,202317723664432),(678,127006881923187),(679,931042135182645058132087676961),(680,36574323040877372347080744),(686,16443531378),(687,1121528813467205789),(688,34758646685478119228637190),(689,1121528813870309490),(690,2957639),(691,1008926176184057889),(692,103371644007166285533864018),(693,59485386977857125768418501220448157702),(697,62476170258213150600719049684406378540),(700,1711431636585504828),(702,106113609998393),(703,136905641074802),(704,9187496482082192269426),(706,136355885195379),(707,1504280895925338182),(708,1441187618846343200),(711,9150666051479267565703),(712,1504258906229694481),(713,1693419988130267224),(714,1693419988130267192),(716,1693419987324829752),(718,1581110),(725,11806425149670160793647),(726,7584153648),(728,14631256179),(731,208914994790492),(732,208914994790460),(733,1121520013012082833),(735,100063678832697),(736,424),(737,69520835506147046703808558),(738,43432856961041),(739,8855419042363597340737),(740,59379802447931),(741,1040455772025577518),(742,4280162589091381649437),(743,11806461178465904492561),(744,62128917250080),(745,96722588789153246367678496),(746,4464548965583463874592),(747,213856219643910),(748,8486466158039661658246),(749,216055242899462),(750,1121520016166494365),(751,213308745809960),(752,34456636623030742931537938),(753,222652312666118),(754,224851335921670),(755,224853617901608),(756,3449143),(757,508942495980453905),(758,1121523865665241272),(759,3547451),(760,927837190413828118),(761,981902925864427635),(762,100955858448327420265365521),(763,19646963250823611354791942),(764,1117012566838542363),(765,1121499123901980838),(767,544998783407841367),(769,3514655),(770,24696987752),(771,33852284366665173325643792),(772,216057524879400),(773,432),(774,213310893555784),(775,3187043),(776,1035947775424585742),(777,3186983),(780,3350823),(781,3186987),(782,1013428677173059741),(783,75264487744115471537471603),(784,7707615265637301317279372867502108),(785,123709487816849),(786,3547439),(788,33851841631294956146851856),(789,869290946961080462),(790,3186995),(793,8265069139327850340378),(794,34759015656393339046199318),(796,1414180315135959090),(797,3357699280767509741582),(799,3547447),(803,36574249208843640758485018),(804,7261716725888061932480330596040783),(806,193520556769312),(808,517963990832963606),(809,1035930176594927674),(811,36574286156377732552253472),(812,3481963),(813,3547457),(814,30790016974870),(815,6863017558367844589683),(816,3187015),(817,29017651170518961222123548),(818,220457719136328),(819,222657614946376),(820,224306009833544),(821,3318087),(822,25995004526041467670028294),(823,3318109),(826,119859250954267),(827,15033958433),(828,3481935),(829,3514703),(831,3187027),(834,3449175),(835,12618554794363857715222),(836,3514711),(837,202317723664461),(838,2147663886),(839,824257147361607794),(840,534855082268526168386226962446),(841,3514715),(842,1044962122311065775),(843,1288077325875019802),(845,12987052816778924843040),(848,8855473062466562695215),(849,1117024664419754081),(852,436897547668373521),(855,75264524642109967228846195),(856,3449191),(857,3481959),(862,8522904722144127213628),(863,3416427),(864,199019188535338),(865,53332421574688),(867,9187564043226314096814),(868,74962256293718160435437736),(869,103915594293390),(870,11585073225236054728730),(873,3416435),(874,3449203),(875,544971292731113504),(876,1121528813467689120),(877,48384350666807),(879,1121523865061326963),(880,616566985868164852638690050230),(881,8043748803868984664179),(882,6510305312),(883,1824024375511933004),(885,9187564043225643245683),(886,3357699279667998572614),(887,554663031140965446600777531418),(888,1035946675981140174),(889,1080977166776893528),(890,9187564036076602826866),(891,7785363769252576936051),(892,420),(893,103915929821352),(894,4243215057748501389391),(895,65894353303307921782210586),(898,8043753311868605218931),(908,132504104444049),(921,50032745381907),(926,8855274860648692310059),(927,32989308641306),(928,981870486714064929),(932,436899197472956448),(934,1810649),(935,413),(936,127005002899502),(938,931039717331005828323848421448),(942,9150593984536427307062),(950,1044962120432017454),(955,1116998822943522972),(963,416),(970,916145150349553544317935140914),(976,1117025214175617192),(981,6937153602761000305435512970862614),(985,12470512455318239862802),(988,50583642456143),(992,136352328237113),(994,1360149213027319825),(995,35738087718944),(996,32438948806682),(997,36573216069578322816008206),(998,9150621011627119288416),(999,1441187618913452064),(1000,35738154827808),(1001,3449209),(1002,1008908577555570715),(1003,3383599),(1004,1121528812863561843),(1005,13872496542763753201752),(1006,1035947773545725979),(1007,2147696662),(1008,53330676514872),(1009,10469515297),(1010,3088695),(1011,131945757810735),(1012,7932924208295196278922),(1013,75264487744117670493724786),(1014,1441187618913386528),(1015,6510280736),(1016,9529835563),(1017,63228831383590),(1018,544999334170386520),(1020,9150666051479267770566),(1022,1040449725315334286),(1023,9187564043225978830963),(1024,66528037625904),(1026,3547423),(1027,11142297321521979711530),(1029,11806425149669892284448),(1031,11806425149670160719904),(1032,1585329197751697440),(1033,1288079525166710798),(1034,65894464010804413272228039),(1035,1360119526280519694),(1036,123154966519841),(1037,8486326530506415587471),(1038,4464621025926280765472),(1039,124523824041332731275509792),(1041,123708011643025),(1042,34456378341592113233592338),(1043,11437526296992653131814),(1044,1441187618846343197),(1045,16711753843),(1046,16175136973),(1047,13577348635934796931113),(1048,119861197480051),(1049,981886985562406939),(1050,2629947),(1051,842269349062525062),(1052,1035933474257379361),(1053,3514721),(1054,1085490668451897377),(1055,9187523502581048852648),(1056,102814874558598),(1057,9187519000082476769395),(1058,9187460451637516640371),(1059,3416379),(1060,6863013045421294633075),(1061,707150362641645626),(1062,3099395317540793450536),(1064,1121502422168338592),(1065,75264487744112722489966707),(1066,3481903),(1067,15101231311),(1068,14020606473185700462652),(1069,2066283061724913549334),(1070,463901001343385614),(1071,463901001410535438),(1072,1040432131183337622),(1073,128104447197230),(1074,1794162),(1075,9150593972441799458873),(1076,1008926173768187931),(1077,120400483115059),(1078,15435980899),(1079,842273747645841542),(1080,34155733468823776454246414),(1081,3416411),(1082,4427506839406015512616),(1083,64685279801646617910739091),(1085,1585320401255989280),(1086,127005875298350),(1087,571996609764109550677930729494),(1089,1121502422638174368),(1090,74961887183172657987985472),(1091,1612345298024603689),(1092,864793938631483456),(1093,13208413754460270542886),(1094,869296994409250973),(1095,102816082436235),(1096,113812004266123),(1097,972895731307700371),(1098,1117025214578606248),(1100,66526963752992),(1101,75264487744095128156168307),(1102,837770148085883052),(1103,3481969),(1104,123159933321309),(1106,131956428611680),(1107,104580127104928642834628634),(1108,11142297323721472737327),(1109,292764765259038737),(1110,8523377664983972298890),(1111,981898531508961418),(1112,16175136940),(1114,1117025214175477928),(1115,8486484158686758821927),(1117,1121502422168215697),(1118,851282596570955932),(1119,63779392733266),(1120,4685689757393953241241532473016346),(1121,17833685210871661313736710),(1122,1918659564040838266886),(1123,1918673076490464280582),(1124,17531416866987303042629638),(1125,1360119526213337102),(1126,199025228611682),(1127,1666398390298755122),(1128,648584874647511056),(1129,136343804387383),(1130,1080930438875078768),(1132,1116994973847191595),(1133,1121523313761656947),(1134,851280397144834163),(1135,132505379922124),(1136,13208332681418425950255),(1137,869298094323687584),(1139,1103501769634365555),(1140,32989308665903),(1141,2454453841690544221455374980022290),(1142,1013430327178813600),(1143,1121520016166486049),(1144,1630365194092240943),(1145,85768014135318),(1146,12282200097),(1147,409871001766641678),(1148,8486470663288824971398),(1149,202317723344943),(1151,93468018196519),(1152,123709890977992),(1153,127008090284239),(1154,118211594215559),(1156,123709622509772),(1157,940931148202611768844542771256),(1158,136904298930380),(1159,14362787863),(1160,75264487744095128089059443),(1161,1035933475129811008),(1162,9187577558973267247304),(1164,96218677125259),(1165,8486326530506415587462),(1166,1630365194092503119),(1167,12953493664),(1168,1040432681274490926),(1169,16175079636),(1170,13651108585133172252722),(1171,1121523315238363340),(1172,1117016417008984224),(1173,886458769066929894236673728519),(1175,123709823721632),(1177,126447528566823),(1178,119310837670039),(1179,202317723312173),(1180,93468891430958),(1181,136905573990569),(1182,819734300642893839),(1183,1049465169229766826),(1184,10552519497145680920598),(1185,927847086018904097),(1186,66528171720760),(1187,50583642456090),(1188,26391433527334),(1189,1121520016703504534),(1190,2066283061724913516558),(1191,1441187618644819997),(1192,8855450584058294812829),(1193,199019188731978),(1194,1288079525166710806),(1195,7785554012),(1196,113809051148334),(1197,43433863675926),(1198,10470162465),(1199,1040449725517127830),(1200,3408064),(1201,53332421484576),(1202,136902151184556),(1203,1085494518957400233),(1204,100617059385513),(1205,32989308600346),(1206,11806208971389213605905),(1207,12953550881),(1208,931005871798895159290219675704),(1209,1121523315909517519),(1210,7785553980),(1211,103371201177185291808202822),(1212,1396163716999209010),(1213,517946946456313882),(1214,108203325485551235314933807),(1215,12886179873),(1216,12953321529),(1217,616566683599636299254683041907),(1218,8486475169637500305608),(1219,111834788980404120722473010),(1220,75264635363109005894017224),(1221,15089945594789722652704),(1222,1117015867520909405),(1223,981898531509198990),(1224,127005875363897),(1226,8560329705974331457736),(1227,1040455772629491847),(1228,1121530463808970968),(1229,53332220059680),(1230,127008425828559),(1231,98416425255046),(1232,891425031574052344718489616454),(1233,75264118786712700272099528),(1234,968387731620216967),(1235,4462635249165255837419295248351370),(1236,7600896313664087523350),(1237,1950154857059188758),(1238,6863017558368448749683),(1239,50031738748950),(1240,1859771),(1241,72544035498868367010684970),(1242,1585329197751664672),(1243,10551947485560401297437),(1244,544997684231733304),(1245,616564264862611905651410272407),(1246,224855966539786),(1247,15090724729618744590346),(1248,224854490456104),(1249,1121520015696437393),(1250,1117005965138223182),(1251,62126769504273),(1252,1585320401255899168),(1253,12886081569),(1254,1035927981598785704),(1255,66528171884636),(1256,4206317070394803175430),(1257,11409866798),(1258,66526963785815),(1259,208914994389037),(1260,15975173128199684227086),(1261,9529835559),(1262,517964540790104090),(1263,8486322008206566809616),(1264,35737886392352),(1265,106115489857593),(1266,1072111387911702669827462397966),(1267,1967609156999509520645767469121554),(1269,12953550905),(1270,569518312498405754068088193139),(1271,134704335847539),(1272,837769589873303595),(1273,33853797224871843798065196),(1274,9150670557824788324494),(1275,1666430276203339874),(1276,106115422855328),(1277,925800),(1278,1013430876934512797),(1279,30830486416546749686562822),(1280,75264524642109967228846280),(1281,118761684885527),(1282,190221619183645),(1283,1040445317067235343),(1284,517946396431958042),(1285,100616656707630),(1286,208914994831452),(1287,18136064244229308351201298),(1288,284757040223115861970487869462),(1289,1085494518957662409),(1290,1666456668710273139),(1291,7584055356),(1292,1378133375638200343),(1293,14630215707),(1294,118761685434439),(1295,199018182058061),(1296,136905372786859),(1297,1711434386572714076),(1298,30829305680793252013359110),(1299,127008761258150),(1300,463919145969901590),(1301,1121523314097250473),(1302,50029926785038),(1303,11806461204855794393129),(1304,1040455773166362759),(1305,824254950284402785),(1306,1504252308622983182),(1307,1745010702),(1308,69823546725036849028481158),(1310,1121523862913581171),(1311,69521536658088626178605256),(1312,9187564043226314301583),(1313,35738087735338),(1314,8560329705972183711912),(1315,1121528813870391410),(1316,8855473083357954695207),(1317,1540294300318351379),(1318,136903762043084),(1319,1121523315976560841),(1320,109416642148230388211515466),(1321,8560329705974532849870),(1322,981904029939548275),(1323,63779392602162),(1324,1040432681274695731),(1325,1116998822205325468),(1326,1013428677307007133),(1327,35738154893344),(1328,616564265785070719723181228206),(1329,162179173138438),(1330,59485386977857125768675234441385836614),(1331,14462706747891402465286),(1332,32438948847642),(1333,1116992770998689846),(1334,508942495779250208),(1335,1842002485707882502),(1336,842273746773524627),(1337,123159866687693),(1338,9187564043226314449110),(1339,10403111055),(1340,950359589014364275),(1341,842273747646120104),(1342,50033080901658),(1343,106115422945453),(1344,8855446067262715461728),(1345,1044962122311327951),(1346,13873037005505900216376),(1349,1040445326731444279),(1350,113811735502894),(1351,1121523865060548665),(1352,1504255607157899278),(1353,12323352882822884278286),(1354,1842034374364004401),(1355,8782565628357388804040473824280608),(1356,123708011642908),(1357,1693419988063158328),(1358,377),(1359,16174973135),(1360,1116992767508480032),(1361,9187577559523090161868),(1362,1040455772629557383),(1363,66528171851864),(1364,63229167198250),(1365,8486430078658799058986),(1366,1040449725315375251),(1367,9150666051479267909830),(1368,1842022280406908934),(1370,968382784086392978),(1371,8486484121854327513130),(1372,1121528813870399686),(1373,9150593986729276547159),(1374,127005875363982),(1375,66497856869814173953056908),(1376,106115557187752),(1377,8486340006663701348390),(1378,127005874397230),(1379,972895730300936330),(1380,8523382168583600005267),(1381,8043712770121613295754),(1382,13208413755560453529638),(1384,66528171753532),(1385,103916399558813),(1386,224854087524358),(1387,1441218405574549536),(1388,1747432393037717551),(1389,222657211752454),(1390,123709890822301),(1391,1819489987075645487),(1392,96218408689799),(1393,106115557032093),(1395,113811198722191),(1397,102266326843558),(1399,886434588447329560670866243631),(1401,1049465169229701254),(1402,8855446063957603205152),(1403,517946396499173398),(1405,96218677100583),(1406,3473521),(1407,1288072925882269703),(1408,1117025214578606253),(1409,7584104490),(1410,104576326557677773400432651),(1411,1013428127551463581),(1412,925744),(1413,544998782937825309),(1414,508942495980576800),(1415,69521278381153046150889587),(1416,106115422748829),(1417,487304290122605574295806762269036482232358),(1418,767611684168065468537604784168),(1419,53332488683552),(1420,8043618185727237685262),(1421,4464621029226963460152),(1422,1040455773166624934),(1423,1040449725651321031),(1424,69823804979453883109982342),(1425,1441253589946687520),(1426,981904030141407347),(1427,995415378779332723),(1429,1072111384775679615552410804238),(1430,792356587398761431720107311136),(1431,11437499272096421175334),(1432,977399330801049742),(1434,11806461178467179749408),(1435,127008760782983),(1436,11806208973588639514641),(1437,65893541421349664530628668),(1438,8486511180284925698087),(1439,1121528813870399654),(1440,1117012562409021515),(1441,63229502742570),(1442,1396207699544703031),(1443,409863304178425888),(1444,544988887064780832),(1445,5030631855191235327246594361122848),(1446,1040449725315268631),(1447,113259361722383),(1448,4464621008333423632416),(1450,9596829718),(1451,8043645160598039691296),(1452,508942496047685664),(1453,1540279456911474743),(1454,123158188392481),(1455,1040445322906222615),(1456,927843788289327131),(1457,14943150779229098213398),(1459,202317723697256),(1460,1040432131183132718),(1461,6287836686234260446678971253407754),(1462,927847080649941007),(1463,19647221518751443781468178),(1464,846820508149126327687409426454),(1465,56826413423925238221193362),(1466,8855364958479628582934),(1467,8523413693231168536710),(1468,101716571013289),(1469,127008760193063),(1470,86446239720610822038487062),(1471,1117015867454546120),(1472,100065692704902),(1473,14362877975),(1474,1035929631335964806),(1475,102266326843527),(1476,69823509831548701609443443),(1477,86446239810705904330080278),(1478,12987016787981905813536),(1479,6491118808599484406086204083363854),(1480,1013429776415981724),(1481,1288072927291637782),(1482,58030837683970552075911182),(1486,56826413423925238221193367),(1487,1035927977571672118),(1488,1532018),(1490,842269348727054478),(1491,851283146326794409),(1492,136902151053472),(1493,123705796304985),(1495,127008761045127),(1496,15101231249),(1497,11745288327),(1499,9187577558973266985127),(1501,13577348635934797389872),(1502,16175079625),(1503,136905372827879),(1506,132505044000924),(1511,131957033476281),(1512,1630362445313171503),(1513,1121523315976298665),(1516,118761685573767),(1522,136354475982937),(1524,101167351849095),(1525,11745411211),(1527,126449676312647),(1528,132506251026447),(1530,128104850071694),(1531,981898531710288010),(1532,16712081577),(1534,927841582420713487),(1535,208914793332796),(1536,1612351895497400358),(1541,11745214503),(1543,109413756493959),(1545,183623744012335),(1546,1040455772629418127),(1551,199019188731946),(1552,11408883751),(1555,9150666051479267508390),(1556,932341341542989970),(1557,1585329197751689248),(1564,28110587807869520008265734),(1565,11142090152090762821673),(1568,8523382168583599734931),(1569,6125540257300004097690147737665578),(1585,127005942538415),(1588,1950106471165780006),(1592,123313975794438577060413468),(1593,11437499272096421175318),(1597,1292580925569687590),(1600,8486430115490425069607),(1604,12214525975),(1605,6899911046515867697290),(1607,1008926177123631179),(1608,118761685925911),(1609,1040455772025577647),(1610,101716369670293),(1615,9664061455),(1618,8855274888140710928435),(1619,1396163716999208998),(1620,6125438744705404038538038238920710),(1622,1819518574713471015),(1624,1008919572671488015),(1626,11409670190),(1627,93469629595694),(1630,224306882388040),(1633,36271648864101102483046444),(1636,74962256293718159898493070),(1637,1842038771873669164),(1638,1044962122311065646),(1641,1288055334098911249),(1645,213858971246598),(1646,1121530463808970936),(1649,103367400792108542871592982),(1654,11745411087),(1656,103915594293263),(1657,213858702778378),(1659,106115490029747),(1660,12953493683),(1661,15053088153034193207368),(1662,1445703312900284454),(1663,162181455118376),(1665,1044962122311319758),(1666,891425031574052344718489354278),(1667,11437526309087952166950),(1669,2176950012070290743302),(1670,1121520017106231513),(1674,9150512907648506642489),(1676,222654258888719),(1678,1918673077040220094479),(1679,1842015682263474191),(1683,1288072927291588630),(1684,7261399777570449922909246547361830),(1691,136902151209141),(1693,9150404801458388541468),(1695,11141234734),(1699,1318502717786347765770225310580742),(1700,27203745788116975902408719),(1701,1121528813870096557),(1702,202317723344913),(1710,136351656190009),(1711,12765664862997775507482),(1714,1837521980254511180),(1715,981863890114289680),(1716,1008927826391924880),(1718,1080983767806246939),(1719,6509821981),(1722,981890282352754721),(1723,1288079523153321998),(1724,1080983769819512859),(1725,9150454358654328406184),(1726,1121528813870317752),(1727,981902378725490711),(1728,1035927981263224878),(1730,12027736552154121953286),(1731,11142342363015744405542),(1733,3579087224651779645480),(1735,2914878330061172637728),(1736,2068966728099994729561739118305286),(1738,195614173428622344027323498511),(1739,131955220652110),(1740,1504245711217672239),(1741,16175136957),(1746,13208386727914703872047),(1748,1035951067315855456),(1749,29319735037954828017942534),(1750,11585672273262237646895),(1752,927843781712404495),(1755,837755302261776400),(1758,13824811023),(1761,1121502421430018193),(1769,106115489833105),(1774,106115221528733),(1777,106114483200145),(1781,16175128745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546965 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c4118b8503c1 0xb466528764855f 0x26d411b83491985 0x195434e87ed05f6) (w 0xdb61be8aa2865f 0xcae281832b1161 0xdee1be8a4d1af9 0x9261bd824906d9)) (q (w 0xdee36688351669 0x76c13b814d04b9 0xacc161818b0602 0x83c31e864f0d9a) (w 0xe7e4f985948567 0x3c1e58ab10cd1 0x1f7c4a3896308be 0x125434980db145a))) (q (q (w 0xe2c1b98492801f 0x23221dec4950cf6 0x39c34689af00d6 0xe3a1f2c4950c06) (w 0x1da21fbc06b0646 0xd4a1fec77f01d2 0xe2c00983450bae 0x39c07184570712)) (q (w 0x100623989ce8717 0x10363068439162d 0x39c67984830fdd 0x18a220ac4950c06) (w 0x209c16282c702f2 0x13aa217cb350dae 0x1bca0b7c16f0676 0x15f432e433b9142)))) (q (q (q (w 0x1c8a22bc20f12f6 0x12c40bbc49702ee 0x11cc323445b9742 0xb7439180e9041e) (w 0x1cd422d896f0586 0x9c390846f0e56 0xfc625883f108e2 0x76a22dc04b0e59)) (q (w 0xfe42d0842509be 0xe941d88a3f080a 0x6e42228bb10756 0xc1412282e70eee) (w 0x116a173c6231046 0x12c33b43f187e2 0x20e43d743f187e2 0x8fe11f877087f3))) (q (q (w 0x2b72202c42d1205 0x297426181931062 0xb2c568445f9212 0x25ec1778af688c7) (w 0x11be2bf852285df 0x1c7a238c3a51395 0x15bc2c9448380f2 0x123648c871e8917)) (q (w 0x182a24bc90b0b29 0x13a60f884b393b2 0x14662148b310855 0x164c25a85b316cd) (w 0x10d43a786c50dba 0x1419c8aca896b 0x1f7c50189468673 0x183433083288a47))))) (q (q (q (q (w 0x154e60582628653 0x182c346863f00b2 0x164e07187de8b1b 0x165e00880130fe5) (w 0x169e01880330a51 0x98a2dec0c504c5 0x5fc61d4601841e 0x18f610787228c6f)) (q (w 0x98c070817b13cd 0x1c7a321c69718e6 0xb2c0e7419d833a 0x192e515871e8c8f) (w 0x1c7a327c2c70fd9 0xc643cb458f8b1e 0x13c20b46618f5a 0x13e3e985e90d0a))) (q (q (w 0x174a20bc5a7023d 0x11b425446858596 0x1a9632887aa8d3f 0x28da368c7d50f49) (w 0x18542ed806701ca 0x31cc131828102ba 0x1bce305863f041e 0x7d2381c11b0e11)) (q (w 0x178c2eb8143058e 0x20142e781210186 0x38407286a70cb6 0x63438386a9097e) (w 0x36c0ba418d8eb6 0x7d619986c882eb 0x13b42cc87e5165d 0x16660628600897f)))) (q (q (q (w 0x28444b189bd1ac9 0x9dc4e345cf8fde 0x1aa618c875e8c03 0x892364c42d0ca1) (w 0x1d5c41985cf160a 0x1d4e24a86930ec2 0x31434b8a110da1 0x1ca424a86030ea6)) (q (w 0xfd616583f48ea7 0x1d9a25ac4ef0969 0x1d643ab875d031a 0x22641ed418d8e52) (w 0x1254301818d09ee 0xf6c27b418d8e52 0x180c0c68ad70ece 0x1ca4305865b092a))) (q (q (w 0x1e5a0c6c7290522 0x2c521edcb8d0d36 0x31ec27b47ab99fe 0x1f0e0f28a968f7b) (w 0x74a3e9cad715b1 0x1dca39ec1d50e7a 0x297a24cc7a70932 0x1c7a3eac27706c6)) (q (w 0x16455e47e585ca 0x1fb624a8603023e 0x1fb43fbc0e90e45 0x200e4c885888ff7) (w 0x196c05187fb0ede 0x12ec20a47fb8c16 0x20ec4e487790eae 0xb541cf4415892a)))))) (q (q (q (q (q (w 0x20262528760873f 0x1b943c087710f6a 0x20363fd860b0cb6 0x35fc2fac42d0be9) (w 0x6cc57b842f0ae6 0x9fc25d820f166a 0x1dfc3d6875f1b1e 0x1fec40687a50ede)) (q (w 0x19ec301853d099e 0x18fc32d84951076 0x7143a786dd0c16 0x8fc1e281a0885f) (w 0xfc439485670ae7 0x10be4b08873085e 0x1b0c24e89c119f5 0x12ec4ec81e908e6))) (q (q (w 0x1b441fe87791392 0x20ec30182e51026 0x10bc38f806d092a 0x15cc394449d8c16) (w 0x2584439849d07e2 0xb1432b815e893b 0x2b6430a84fd0ae2 0x175c2ed86bb0cd2)) (q (w 0x15c60f480150bca 0x39407085739196 0xef41728b8b171e 0x1dbc3bf87ad0976) (w 0x1b424e87a50ace 0x196c312842f0e3e 0x125430586031076 0x10be1c1853d099e)))) (q (q (q (w 0x162220ac4150ee1 0x23ac3dc449d90ce 0x21ec3bc869b0942 0x3a407189c908e6) (w 0x12743c044a18da2 0x1f7c3f686e5082a 0x125441d842f0942 0xb9224ec60b0cb6)) (q (w 0x20ec24e871f0942 0x982217c42f092a 0x176c16582f514ce 0x19c4ea878110ce) (w 0x1c840628a3715fe 0xe1c305863f01d2 0x1a24301896110e6 0xfc4394834f092a))) (q (q (w 0xb2c0c5896a85eb 0xbd40b580a303b6 0x76e07484cf038a 0x3a40ed84130e3d) (w 0x10bc1f88729047e 0xbf439041db8e56 0x1c7c02c8abd05eb 0x76c4d7822505ca)) (q (w 0x2302217c72301d2 0x1b321a6c16b069a 0x12763c487670596 0x230232bc2f5135d) (w 0x32241e746cd8176 0x1ccc1f680030d02 0x6861b081a1094e 0x10bc1e7c3b51395))))) (q (q (q (q (w 0x29620edc72b03b6 0x211c15a863904ee 0xb2c36689550bfa 0x83c14f442f81d2) (w 0x1645a645fd8e42 0x1fee3f7872c8d9b 0x1d6a202c4050e51 0x1dec3b58797094a)) (q (w 0x1de42038944894b 0x26bc3668224901b 0x204e0ed87268d9b 0x20865a3842f0e3d) (w 0x2fac34748358f12 0x5ac4d580bb10c2 0x10be21780a28d1f 0x20e639188210e49))) (q (q (w 0x1f044af80bb0569 0x128a1eaca9f07aa 0x1bbc23983bf0a3a 0x3a4481842d0f02) (w 0x16c439183d50096 0xad21eac8391026 0x1c9439080c51aba 0xf5439188390e52)) (q (w 0x53425f42b58e56 0x240c58e8a83085a 0xf4618b83d087ab 0x76c39383a71395) (w 0xe2c3f641db856a 0x124c301867b0e3e 0x1dd42e88495103a 0x1dbc3b587790ee2)))) (q (q (q (w 0x3a421787e4856b 0x1c7a251c727085f 0x1caa25fc2e50fda 0xad60ed82b50946) (w 0x1cc228ec6e50ee1 0x7f46a346ef83b6 0x30411286d700ce 0x83c1bd885b058e)) (q (w 0x1d8443387b50f62 0x147407486e50f1e 0xad639582b503b6 0x1c7c2ab84c503e9) (w 0x38c129895b07ca 0x285443040e3897e 0x464274871f03ea 0x15bc56b80e30176))) (q (q (w 0x258432d86d3097e 0x1dac3bc87750c16 0x1c8a071c4a303b6 0x38e15a80e30cae) (w 0x196c3d486850edd 0x38c39542b58c16 0xdee0ff881e81c7 0xf9621689030355)) (q (w 0x1c2403e8ac5138d 0x65462144a38eea 0x203c0f88283058e 0x196c312871f1016) (w 0x94c267860b0fda 0x1c8c398883501d2 0x1dc228ec72b03b6 0x10b436686579336))))))) (q (q (q (q (q (q (w 0xe0c26787531206 0x195a366c51d01c6 0x10144cd465787ca 0x1b343d687a51692) (w 0x1f0414f440581c6 0x1de43b380e9041e 0x271c1d28708853f 0x101437784070d9b)) (q (w 0xa7a071c0e30a3a 0x38c07485fd0b7e 0x38e39584050a3a 0xa7e0fa84c50bfd) (w 0xd1400984310651 0x349c06786510246 0x11841b9860b100a 0x27741e284950d26))) (q (q (w 0xca408b88168653 0x1cd414f871f03e2 0x3a40ed860b0c4a 0xfc439486ef0e46) (w 0xa7e39584cf01c6 0x31439180e905dd 0x2bda194c3f10e52 0xca43b787ad04fe)) (q (w 0x1ca414f8721018a 0x1ca2071c0e307e2 0x26bc02c80c5087e 0x38c392429f844a) (w 0xca6197854681c7 0xcbe3cb842f0ef1 0x1dbc202c2cb14bd 0x10be3d6875f04fe)))) (q (q (q (w 0x1ab43078a9501bd 0xd844a98ad70992 0x16fe305865b099e 0x1afc2df88210ed5) (w 0x38c3778961065e 0x298a15ac1db056a 0x178432e8b150182 0xd840fb81fd0e66)) (q (w 0x101c36b8b3516a2 0x18fc32d87790eae 0xcbe305880501ce 0x8944d7806b0341) (w 0x2014073832f01d2 0x68624a86930c16 0x1c9a197c2b5085d 0x1bbc15a832f0342))) (q (q (w 0x22b20d0c0e3099e 0x1e419c87fd1702 0x1d843ae899a856b 0x1dd43668656865f) (w 0x14740d081db080e 0x89450389ae8673 0xad44e38712885f 0x3574536899b0e3e)) (q (w 0x26ba15ac903085a 0xad4394832f018a 0xce428e81a10dde 0xad414f8720856b) (w 0xa7e28e81a10672 0x35fc38880790ff9 0xa9c4e3871f0176 0x1ea43af827f16a2))))) (q (q (q (q (w 0x147414f876f0f5a 0x1eca03cc1db0342 0x179445384a70d06 0x1ac03380bd018a) (w 0x125411289af0d26 0x38c3bd80a30eb2 0x1e43b483fd0efe 0xa7e03c80a28343)) (q (w 0x68414f842f0eb1 0x1e603c877f0ed2 0x28bc4b5855112e9 0x3a44a182cb123a) (w 0x258435f860b0cb6 0x2ec11382748343 0x1c403a81230016 0x5ac0d08abd00b2))) (q (q (w 0x1cd43058805099e 0x38c39180e90e62 0x1c9a03ac1db00f2 0x3a403a871f0826) (w 0x1e41f887290e46 0x7744b540758e56 0x48e02c80e90596 0x48c38f81f104a9)) (q (w 0xc2413f8ca7029a 0x1c8c0748a370e62 0x18fc3948721018a 0x1e403a83f10c16) (w 0x16b203ac72b03b6 0xb1c162800109f6 0x654534873f03b2 0x1b44039871f03e2)))) (q (q (q (w 0x8fc1a78b5d0f62 0x4c407181db099e 0x11c403a825300f2 0xeba000c07500f2) (w 0x33b438f85ab00ca 0x18fc653814d0022 0x28dc305865d0cb6 0x8fc3d886d110ce)) (q (w 0x1ca439080c50262 0x1d4000847107e2 0x639281db00f2 0xa22039c4810971) (w 0x1e60f280758416 0x1ce41b1848515a1 0x336c3e987c681c7 0x33cc22a412380d2))) (q (q (w 0x201433d85f48343 0x76e30584950fde 0xb4c1cf418d831a 0x203452f86dd0876) (w 0x1de42b784070e9e 0xa7e362832884ab 0xb1c16281fd0f55 0x57c01881d4856b)) (q (w 0x2b540398d648063 0x1d3c3ef806b0d3a 0x3652194c68d0fde 0x363c34681f703fa) (w 0x1954327829e8673 0x13e062804e853f 0x297a1cfc7e71729 0x38c3b843af84fe)))))) (q (q (q (q (q (w 0x2b446d640e38ef2 0x17bc13b8c630e3e 0x11b41b1860b14be 0x364568849c880f) (w 0x182c52f85ef1a76 0x101c23680e306c6 0x1de434d877081c7 0x1e5c03688ca880f)) (q (w 0x1a6c65888ca8827 0x1a7431284070826 0x53438f874f0c16 0x141451387290d2a) (w 0x2032203c4cd1426 0x31419444138356 0x2022217c7670f6a 0x1a74252842f0d36))) (q (q (w 0x1ca4209874f0caa 0x101e2668a13080e 0x324c38f84b902c9 0xf6c3df41658662) (w 0x288c3d843318d36 0x59439483310f6a 0x13343a7869d0dd2 0x2e3451187b482cb)) (q (w 0x1a7437484a5165a 0x101c0b2874f0caa 0x11b400080e30922 0x8fc231834e81c7) (w 0x1bda071c46d01c6 0x196c40141658846 0x11ac1ac838f0cfa 0x35418b8ced02ca)))) (q (q (q (w 0xcc61a68c9302d6 0x1b44ad80c71195 0x39407083310e3e 0x13343cb84bf0596) (w 0x102c305862504a6 0x2041d6836e818f 0x59423581e1007e 0x1fb46498a3301aa)) (q (w 0x1a3201fc4cd02de 0x336c5b7816f802a 0x25ac56c82130246 0xb2c3e38ad71486) (w 0x84e3a78655032a 0x11ac1ac858703c1 0x35418b81650f1e 0x1fb4649816b007e))) (q (q (w 0x133406382130e3e 0x125433d800101c6 0x31e6b2864c807f 0x1cc0728119137e) (w 0x1e5c3da84bf0652 0x1254301874f0d3a 0x324c607833c81c7 0x84c54d871f04ee)) (q (w 0x1ca44ca84ed01c6 0x13343a786dd007e 0x1414681403f8e46 0xfe266803f1426) (w 0x64431480830319 0x23a4521817f04f2 0x83c6c782cb0b12 0x14f43bc87670f6a))))) (q (q (q (q (w 0xfc3a78655094a 0x1d5c12a86d681c7 0xa14314418d8ee2 0x15bc2c48ad713ae) (w 0x39407085708427 0x256c46582e5077a 0x12ec0ed821300da 0x1d3c374869d0caa)) (q (w 0x20243e3860b0c4a 0x133c25280e3031a 0xfc3a786550a7a 0x104c44c8808831b) (w 0x19540c6872901c6 0x74201fc03f0e9e 0x1b40f8829f0fae 0x1de43da87bf11b2))) (q (q (w 0x1dd2071c71f0f2e 0x15ca0c6c771103a 0xef407280e103e2 0x12fc4ad84bb172a) (w 0x182c31284cf00da 0x1e4a109c74f0d3a 0x13a2109c213103a 0x63410987b11962)) (q (w 0x133c0fa871f01c6 0x1efa071c03f099a 0x2c520c6c7670612 0x177c3098cdb05ca) (w 0xb1c16280c102f2 0x1b5c59a82a7165e 0x1e4c3b2848705a2 0x1be42f4874f0caa)))) (q (q (q (w 0xfcc29b85888427 0x195425d8b8d0ba2 0x84c3a786c50d3a 0x83c15a4255899e) (w 0x1d6c5a587e105f6 0x1d3c32a82551a2a 0x133c10986f90bd2 0x83c15a8b3484ab)) (q (w 0x1d844338b510dae 0x634391821304aa 0x1d3c37c86550bd2 0xfe267803f01c6) (w 0x1c8443380c515ed 0xfe33b803e81c7 0x12ec33484390c99 0x5f458a421380e6))) (q (q (w 0x18646658595165e 0x15bc4eb83df0426 0x17a40518759041e 0x1a7436e86e90df2) (w 0x1da43c4877b0e9e 0x19dc01f8781099e 0x1c7c03c88e8807f 0x162413b817f18c6)) (q (w 0x1d3c32a82cb0f8e 0x28e203cc77904a6 0x8413189970176 0x2a0c58e8507029a) (w 0xab20bec7670032 0x9f46a382c70322 0x13dc4bc80e50022 0x5f439485990d2e)))))))) (q (q (q (q (q (q (q (w 0x83c30185e90bde 0x1d9c24a86f90c16 0x1334000877900f2 0x32a430b815e80f3) (w 0x1fba0bec0691a32 0x2a12ac77107ca 0xa7e55280191592 0x5f65ca817d0fa1)) (q (w 0xa0c0be8d9116dd 0x1e20bec195050a 0xfc14f87291132 0x1d52153c001099a) (w 0x1adc06c84890616 0x1824507866f0dce 0x16e414283770286 0x162456b8ad113ae))) (q (q (w 0x2c04482cb0ade 0x95414f8729054e 0x133422984cf154a 0x196c29e80010032) (w 0x1d3c37486dd0c16 0xf5214fc03f00f2 0x1c82153c72104fe 0xa9c3948435009e)) (q (w 0x1ca407186f9099a 0x1e414f8255054e 0x127a03cc03f099a 0x133403c803f08a2) (w 0x7d4398871f161a 0xcba071c4cd00f2 0x13e37c8435009e 0x1d84433820f12f1)))) (q (q (q (w 0x38c32b818d009e 0x114439486f90bd2 0x13e01f84cd00f2 0x1e60b5865f0015) (w 0xf52027c677009d 0xa4439440e38f82 0x1da401f84cd01c6 0x28c02787590f12)) (q (w 0x20a201fc677009e 0x195406c82c90362 0x2194000404f8e9e 0x304090403f807e) (w 0x1a3468f87de81c7 0x6340608a6e831b 0xa7e155826284ab 0x1645f889f50e3d))) (q (q (w 0x1a34208850e854f 0x125433d8549054e 0x13b43a786dd0916 0x2ef417c8729132a) (w 0xa9e01f84cd0e6a 0x1efc155c06d09d1 0x36c427442ad8f2e 0x188c5a742b58eea)) (q (w 0x125430181211352 0xb1e4ad8726858b 0x195409081230fbd 0x48e24a86030e9e) (w 0x232a164cb0d0a3d 0x3842c4817d002a 0xad409182c9023e 0xa9c0fa871f055a))))) (q (q (q (q (w 0x182c32a86030c4a 0x94c267874f092a 0x443280a3099a 0x36c40f881d28247) (w 0x6540ec417d8eea 0x18940be873d022a 0xccc613417d8c16 0x1c7c0be81d9829a)) (q (w 0x232a0bec4cd03ea 0x5f45b6876903b2 0x7d4305871f0c4a 0x48c01f84cd079e) (w 0xe8c091c00110ca 0x2c34251417d807e 0x1c7c398803f074a 0x5f409184cd03ea))) (q (q (w 0x251439a41238146 0x1cc20bec42d04ee 0x1d3c36283cf11f6 0xf3c0fa871f0146) (w 0x219401f84cd0246 0x334c38041238002 0x1f1c16587c283b3 0x1f0417e863483eb)) (q (w 0x48c01f87210e46 0x121c13f8308854f 0x41538864855b 0x2bdc39142a78e4a) (w 0xfc439480c5055a 0xa9c1e781230e42 0xaa451b42b5807e 0xdcc0ae85270022)))) (q (q (q (w 0x16642ef84890c26 0x17a414083ed0d32 0x255c52b86591996 0xb3416786f90cba) (w 0x15bc1038afd0a5a 0x1e14083820f01fa 0xad43b4878912fe 0x422984cf079e)) (q (w 0x1ca4062803f0962 0x48c153872107e2 0x1e92000c00110ca 0x2adc555403f8c66) (w 0x7760ee871e8247 0x1ba153c067023d 0xe5401483590e66 0x1641c181c5115e))) (q (q (w 0x18c433384928553 0x54c6c58492856b 0x25c15a8215166a 0x1b5456b84f50aae) (w 0x1be432d86dd0d62 0x182c2b788bf0e9e 0xad63bc87730ca6 0x149203ac0750aad)) (q (w 0xa22164c1910a66 0x94c03a42898aee 0x5fc37c86d50512 0x5445b7407584a6) (w 0x23a407280e10416 0xa2638f88d90e7e 0x1f1c165807514bd 0x177c0d0862880eb)))))) (q (q (q (q (q (w 0x1d9c24e827901ca 0xb2414481c500ea 0x180c2f786bf02fe 0x182c4b087c714be) (w 0x14f43dd8495098e 0x1d600082b50596 0x6865198b0115d5 0x1cfa144c0e11189)) (q (w 0x6d40d0871f1a16 0xa0c14285b90a56 0x1d3c3e38a5f0dd2 0x68616581eb001a) (w 0x2e7c3b184f51099 0x9fc141828513ae 0x1ba4358848108fa 0x1be42ea8a5f0dba))) (q (q (w 0x6842b782cb0e9e 0x415a80750ade 0x6860698cbc80eb 0x2ffc142c98b0a5a) (w 0x1ba436287bb0f7e 0x131c27a42cf8e9e 0x6d408887b7109a 0x17542dc848108fa)) (q (w 0x5fc167856f15ae 0x1ac416587c70b12 0x1be432a86dd0dd2 0x415a80750e9e) (w 0x287c1f6884c80eb 0x2b5c27a89d702fe 0x1ac435f8a5f15a2 0x22fc32a86dd0dd2)))) (q (q (q (w 0x1be44b082cb0f8e 0x1ed43d7856f0e9e 0x403a8da90ee2 0x6440da852480eb) (w 0x13d41e08668856b 0xbe426385e70e52 0x1ac43a786dd0e5e 0x16e41bb81b50df2)) (q (w 0x2b44374817f0506 0x15bc3a787c714be 0x1d439a87230596 0x1dfa03ac7250002) (w 0xe2c5c642cf844a 0xc2650d872285a3 0x351a03ac07510c9 0x363c03381fd03ee))) (q (q (w 0xc2e34b872083ef 0x1c8a197c2350f69 0x148a198c3090c8e 0xcce23986c3085a) (w 0x195439187c10b11 0x37a198c3310e9e 0x19468c85d715be 0x37e3a7865515ae)) (q (w 0x352203ac0750661 0xcc632e868d0126 0xd6a03ac0750e49 0xc7c1c38ce30186) (w 0x1a2433d86030dfa 0x1d219ec4950d26 0x338c3d6434d8cee 0xb2c310434f8f76))))) (q (q (q (q (w 0x10c43ee8ce30ede 0x59c5b8834f086e 0x4c409487290226 0x1254344874f0dd2) (w 0x45c31d411387e2 0x338c1c386fd07e6 0x1eec3d6879713ba 0x1a4c34486030e52)) (q (w 0x1cba08bc3f1092a 0x10c429b434f8002 0xd3c19e872a86b7 0x44c08b83f10e52) (w 0x11c4393800100ea 0x2eea089c34d00ea 0x1f6c4dc85b305e6 0x1ca421b838086df))) (q (q (w 0x15ec24b437387e2 0x1b6c41243818506 0x6dc1c0831d086e 0xb2c51786390956) (w 0x19544a383c70e46 0x17bc3a786e90dba 0x16cc2a741b78c16 0x1b1439481b716ce)) (q (w 0x13bc1f8874f0dba 0x1cd43fb83cf0e62 0x1d41a7834d0226 0x198c1f9836e8227) (w 0x1b141b9868b0956 0x6de277874f0dba 0x1fd2089c1130e55 0x1dd44b8837306b6)))) (q (q (q (w 0x1ca43a786dd0d8a 0x6dc398435b87e2 0xf3c229813106b6 0x44c03a834d0252) (w 0xd3c39a856f0002 0x1d6392811310ca 0x10f2089c37d0629 0x7f417d41b787e6)) (q (w 0xbee372876e83fb 0xc3618683490c09 0x38a0fec27d03f9 0x1b9439540e380d6) (w 0xd3e1fa87b0869b 0x2a3a10ec28f0439 0x27ec4ba858909da 0xd34396435b8596))) (q (q (w 0x29344f7842686df 0x1b3a1b6c37d06da 0x1334357437393b2 0xe1e13b832a8703) (w 0xe2e3a786550b12 0xf06391838f80ea 0x1b40f883730a8d 0x109c402822c86e7)) (q (w 0x21c41c6842d0cfa 0xc5c0b2873119da 0x596266816b1926 0x1c7c1b983c10e61) (w 0x5961e084ed02ca 0x26d418b842d14c1 0x276433e86a71826 0x1c7c036873103e2))))))) (q (q (q (q (q (q (w 0x1d40b284cd0d2a 0x2b5406341658782 0xca403980c78186 0x1ca425f874f0d3a) (w 0x1a120b2c72302ca 0x5943c9874f0caa 0x1cc20b2c7230782 0x594432416b89d2)) (q (w 0x13b4024416586de 0xf4c220898486e7 0xf1e22387d88783 0x1c021eac42d0fdd) (w 0xf1c1e081db0766 0xf6e03a836f02ca 0xef434680c7023d 0x1254301874f0d3a))) (q (q (w 0xca408c81ce818f 0x35943f743e58596 0x1ca41f280c687e7 0x26b21edc72307b6) (w 0x28743f943e5852a 0x2132203cb17085a 0x155418d81810472 0x1f1c2c4847d0592)) (q (w 0x195426387f30092 0x101c37c86d50e9e 0x23e442483bf029a 0x103c1de868d0176) (w 0x336c313423985da 0xb240e7817f0402 0x131c16587c70b12 0xd6a100c74f0caa)))) (q (q (q (w 0x76c10085d1085a 0x8e4035874f0caa 0x1cbc4b086bf038a 0x1d41b781650e46) (w 0x1c7c036839e8403 0x8061ed87230402 0x19c2f2807307e5 0xc7c52580c700d6)) (q (w 0x1254344874f0d3a 0x1c8c10087290e5e 0xdbc432872702ca 0xcc43ef40c78e5a) (w 0xdb413b80bb1ade 0x1d5c3b5832b0492 0xe3c03a84530702 0x3cc2f2847e82cb))) (q (q (w 0x1a5c0718a4b00ce 0x1d5c18f80c509ee 0x1d3c34e87730ed6 0x3ce24a86890c06) (w 0x180c10780c50c85 0x80637c85e9092a 0x1dac0ed83b30e11 0x9e431442398782)) (q (w 0x1624521817f035a 0x14f4390820f0f8e 0x9260e2874f0caa 0xbb610781951485) (w 0x76c124871f0e42 0x8e639383c70472 0x30c56a82a70bc9 0x1cc1948d651496))))) (q (q (q (q (w 0x8043b187ef063e 0x1a24301874f0d3a 0x32040ee4201892a 0x16645218059029a) (w 0x8043ad820f09ee 0x17a411c872901e6 0x59424a86f90c06 0x596063836f00ea)) (q (w 0x38c0fb8ad5023d 0x1c820eec4950c06 0xd2427f41f7818e 0x11f418686b713f6) (w 0x1dd403981fd171a 0x1954267858b15ea 0x5943a786c50d3a 0xa2211cc1f700ea))) (q (q (w 0x42413e8279035a 0xb2c2c48a4312f6 0x17bc3a786551b1e 0x125430180e30c16) (w 0x7dc11c8109841e 0xf0442941f78e4e 0x10b45c681b70686 0x162c57a877500e6)) (q (w 0x424205874f0d3a 0x262c0d041098e42 0x1f1c0fe8284836f 0x1e443b587930926) (w 0x1b1432a87210212 0x143403741098e9e 0x320401580e10596 0x13dc34b87930022)))) (q (q (q (w 0x3cc39082010b32 0x180c2f481090e52 0x5940fb84950df2 0x1be063836f00ea) (w 0x3ce4fe82fd1281 0x250409c861d08bd 0x1254301809b05fa 0x31cc13b882282cb)) (q (w 0x7de37c85e90936 0x1dbc38486c9076d 0x25040b3811b03ee 0x59439480c50d2e) (w 0x9c39084950c06 0x180c04d80f282cb 0x26e0b28193092a 0x2e2c09c888d0e3d))) (q (q (w 0x12543ef86030cea 0x1c8404d8729018a 0x5ec512409b804e 0x98c03380e101e7) (w 0xb1434687df18e6 0x17a410784cf05fa 0x125430180e30df2 0x4ec17341658e4e)) (q (w 0x1a3438f80610e12 0x59417e876b058a 0x1854163815c82cb 0x1664008817b0bb6) (w 0x1f7c2f4802b01c2 0x83c32e86f90d1a 0x5943948723018a 0xec4480415d899e)))))) (q (q (q (q (q (w 0x57439041658986 0x4ec0b2415d804e 0x26c0ae886482cb 0x374c6e18ae28137) (w 0x5764aa89410e22 0x1254301849b0106 0x109c1df82928327 0x7de05d84950d26)) (q (w 0x10b439586c30e59 0x1e3c23984da8403 0x109c0fb83bf0f1a 0x1a4c0c980bb0402) (w 0x7de04d8723092a 0x38c2c989c91b55 0x1a74301876f0fde 0x64c36881670056))) (q (q (w 0x1a343ef874f092a 0x26c0fb8729018a 0x63434e82128327 0x1eb43d2878d0e9e) (w 0x6360c9809b135e 0x1d3c3ef869d0941 0x26c0c6876f0ed6 0x2b54153418d8326)) (q (w 0x1b943d6821304aa 0x1254301874f0d3a 0xcca0fbc0c10e5a 0x7dc3c6878f02ce) (w 0x8060c681930136 0x8043b784150ed5 0x64c04d8027031a 0x1e9455d87ee831b)))) (q (q (q (w 0x1fbc3b84201935e 0x1ca406282010356 0x167404d8193031a 0x38400886f2831b) (w 0x2e2c13185f902ce 0x1254301868d0fbe 0x80610786f90bd2 0x3a40fb83330f1d)) (q (w 0x80406287290e56 0x64c0c6809b099e 0x175c1a9840c831b 0x38c07384150b26) (w 0x1dbc3b584bb1392 0x64c0c687790ee2 0x1d3c24a869d0c06 0x6362ce809b004e))) (q (q (w 0x47a04dc09b0e59 0x12543018a09070a 0xc5c1c641938e3e 0xf5424a867b0852) (w 0x64e05d81930232 0x53c0d982070405 0x189c47488cb102e 0x64c03682e519b6)) (q (w 0x83c30581db0c4a 0x2c7a0c9c0c105d6 0x7de213842907a6 0x31439481930e45) (w 0x154c38f409b8136 0x1a344ad85e900b2 0x26c391820f0df2 0x21940c6409b8e4e))))) (q (q (q (q (w 0x378c221409b8136 0x98a0c6c701026a 0x83c63980e101e6 0x1dc44528bd081e7) (w 0x26e04d859c8327 0x9b458387ef0da1 0x16424a8603023e 0x240c21680bb0ffa)) (q (w 0x80604d80c50e52 0x3104005801d0a99 0xcd43fe82010032 0x26c05d80c50e52) (w 0x16421f87fa803b 0x26c481842d0d1a 0x7431e858c8403 0xe941d180448473))) (q (q (w 0x1a3402f872d008b 0x8e438f801d0136 0x8dc322828a8493 0x65447486371a32) (w 0x10d41078c7301c2 0x1fbc25887290356 0x1a343ef85e90c4a 0x80417586f90c16)) (q (w 0x92411c871f003a 0x240c220836a8357 0x175c320828a8403 0x1664474817b046e) (w 0x1c8c1078c7301c2 0x1ca411c871f00d2 0xac2668a4f0402 0x7434687df00b2)))) (q (q (q (w 0x6ac2c586f90bd2 0x21942ce809b05d6 0x744d7872a803b 0x1c8c2ce8729018a) (w 0x741ea8902803b 0x7600e845b0136 0xae0ca89d10a51 0x2a6204dc3090fbd)) (q (w 0x2dfc4af41ab84ee 0x223211cc90306a2 0x260463942498272 0x1be42f480c5024a) (w 0x1c841f8872904db 0xa163918027003a 0x1ca4013826d0e41 0x4140a5426d87e2))) (q (q (w 0x1c8a082c299052e 0x34341d5428984da 0x24bc1dd428b82ca 0xa5e14288648527) (w 0x3592153c2071af1 0x64c5e88a8b06ea 0x1aac1ac84c9072a 0x83468c85e50056)) (q (w 0x1e1c35f84cf14d2 0x28dc032806900b2 0xa9c3904193818a 0x1c840c982c5804e) (w 0x1c7c14b83f10e52 0x64e00e8027050a 0x1cb4097818d014d 0x64e0c9818d803a))))))))) (q (q (q (q (q (q (q (q (w 0x1c9a163c20716e9 0xa9c16342e79a4e 0xb1e1f88729018a 0x180c14b82c505cd) (w 0x9c39080c5092a 0x64c00e83f10e52 0x15f415841938e3e 0x77c0a6818b04c2)) (q (w 0x49451b805903c2 0x17bc37c85e9018a 0x1c841f887290c16 0x6340c942b1804e) (w 0x1a041e883948327 0x834015800306b2 0x29a402c806900ca 0x125434480c5146e))) (q (q (w 0x2a2c6b28712858b 0xd641af8395074e 0x17c106802b0bca 0xb1402c806900ca) (w 0x3142678a3714d2 0xfc439482971436 0x64c14280270e42 0xad2015c01d0e3e)) (q (w 0x189c35682030992 0x5e40aa8cdb15aa 0x205c465812f02ab 0x182c31281150da2) (w 0xa5c17387870d7e 0xbac24a86030056 0x9c39080c5099e 0xa1400e83f10e52)))) (q (q (q (w 0x63438f81930a7a 0x23c4398402b8e46 0xe5c4868aaf098a 0x494476842d1516) (w 0x1c843c386bf0e3e 0x17c0224179804e 0x1c8406282a7146e 0x5e438f83f10e52)) (q (w 0x1160158027003a 0x1c7c0228297058d 0x116013801d0e42 0x110a0bcc2490055) (w 0x19d451b830519e2 0x494022886502f2 0x1ca40138721018a 0x116142801d07e2))) (q (q (w 0x3145f8841f0e55 0x1c7c43283f10e52 0x114142801d0e42 0x296a015c02b004e) (w 0x22341828d9b0a06 0x11400e81250056 0x27c4581401d8e46 0xf7a015cb9f0eca)) (q (w 0x9c0158045841e 0x79c461402b803a 0xac432417983da 0x81c3db418d8e3e) (w 0x79e0ca885d0327 0x7b60ab89e304c1 0x45439f82c30326 0x49437c85e903ce))))) (q (q (q (q (w 0x1cfa0c9c0270e42 0x2c644d78a69010a 0xac01388330ebe 0x2522015c18d0e3e) (w 0x1ea2042c19502f2 0x2143d881798666 0x1ca4060825b00ca 0x1a5c3ef8a69023e)) (q (w 0xac24a8603054e 0x64a015c18d0e3e 0xfc43948721018a 0x74013871f0056) (w 0x21600e872e8057 0x156c2ab83ef0799 0x1a0c04284c7031b 0x21606280c115aa))) (q (q (w 0x38407486f90daa 0x64455441e7841e 0x131c2ab8cad0a5e 0x98c00885e301e6) (w 0x7140f3868d18e6 0x39437c86d50bd2 0xa0c8c20f01c2 0xfbc1e686811256)) (q (w 0x156c2ab8b6b0ada 0x1edc4c384c70592 0x1ac42f4820f0322 0x1e1c35f86f90daa) (w 0x38407280e9003a 0xae2ce802b10ca 0x17e20c8ccbd0925 0x174009815d1116)))) (q (q (q (w 0x2b54060815b0d1a 0x35e429680d30322 0x1b14396802b0fba 0x1ac424a86030e9e) (w 0x4e00e859d0df2 0xc340886d0319 0x21941078a090332 0xe37c86d508a6)) (q (w 0x2042015c3330f4d 0x149a0adc5e5197a 0x34c0ad802f005a 0x1d3c362869d0a5a) (w 0x180c08f87870d7e 0x30405e872d092a 0xc01581790fbe 0x1f7c39480bd0182))) (q (q (w 0x180c39680130d2e 0xe00e859d092a 0x412009c0c508ad 0x1cd4015c16105d6) (w 0x1ca40b082771636 0x1cb4397873107e2 0x98a001c01d0006 0x1fba082c95b1902)) (q (w 0x354009415b8876 0x55c14f885c8027 0x1ca4062811502bb 0x15f4130417987e2) (w 0x7840c5814d12d6 0x64637c85e903be 0x6661f884b50e51 0x384074820f0109)))))) (q (q (q (q (q (w 0x83c37c86d50b1a 0x77c0c587c8810b 0xacc301811f00b2 0x2162ce820f010a) (w 0x3a4070c8650e55 0x167c44a4085810a 0x2bcc5fa830117b2 0x6f44b5854b0586)) (q (w 0x1640ef81e10316 0x180c062811f0e52 0x7401384950fbe 0x2162ce8003010a) (w 0x464432885d0f4d 0x6f44328b7c837b 0x1254301819501d2 0x76438f8045003a))) (q (q (w 0x76638f84950c06 0x180c5c9886502cd 0x11407481bd092a 0x6f61d3801d032a) (w 0x1e3426b83170a31 0x80c0c083330f4e 0x252443286270366 0x1ca402c806519e6)) (q (w 0x1a5c08f825b0176 0x29a4172873f0fbe 0x1140ec8083037a 0x125437c86030d62) (w 0x65400e853d05d6 0xb3447441b38e3e 0x6cc2ce41bd8416 0x8cc10b811e8367)))) (q (q (q (w 0x1cfc3ef8603011e 0x6ca0ecc49514d2 0x2163968003010a 0x1bec4e641b384da) (w 0x584182891f030a 0x586092801d004e 0x5e40e881551195 0x65439082eb022a)) (q (w 0x182c31286f90bd2 0x45601387870d7e 0x55638a83a70f21 0x1cfc69382c303da) (w 0x1be430185e9022a 0x14f40b0871f092a 0x31400e81250006 0x9c39083f10e52))) (q (q (w 0x1cb40d98085025e 0x2f404540038e46 0x1582042c0c50182 0x17a4346826300d2) (w 0xcc548408b8df2 0xa019c067023e 0x456390806785fa 0x19c3ef412f804e)) (q (w 0x5e6107858c82c3 0x1c220c2c12f0fbd 0x28a42c8842d02ca 0x31400187730ed6) (w 0x125433d87210e52 0x59600e802707e2 0x6ac39889b90e5d 0x28a424c40fd81fa))))) (q (q (q (q (w 0x3141db8727085a 0x42a0d5c4950c06 0x42e20187df01aa 0x641d28067072e) (w 0x4e424784c310ae 0x188c39441b38006 0x19c08d8a290e12 0x130c21681b30ed6)) (q (w 0x12543018139091e 0x1d5c00e87730006 0x14bc46641b3804e 0x221c18b8143072a) (w 0x178c10c86531586 0x8c4411870900ba 0x7840a6826104ee 0x1a3404980d700b2))) (q (q (w 0x18fc033858d0fbe 0x1afc37c86b10c16 0x743b980030f0e 0x2e1a02ec0270eae) (w 0x16409d82af0c56 0x19c08d868d0e12 0x6cc39c805d0ed6 0x125430187570eea)) (q (w 0x1760018027003a 0x1c84033817910c9 0x1cd202ec05d004e 0x10b4486895d01fa) (w 0x4941d288ed072e 0xc1405b886481af 0x2de2f7863f1046 0xde4235801310c9)))) (q (q (q (w 0x2d6c1df80b70526 0x1a2430584c3085a 0xa2c3bb4013892a 0x594009848f12ba) (w 0xfc4394872101ae 0x9c001805d024a 0x42c2274013803a 0x19c49783a51252)) (q (w 0x123c2ee8a5d160e 0x9c00187210272 0xe9401c405d8032 0x17401381150006) (w 0x1c8a01cc0130e3e 0x1ca4062801d0326 0xe4013872107e2 0x36c201cc0130e3e))) (q (q (w 0x19c346810510d6 0x74013860b0c7e 0x1c8401c80130e3e 0x9b44324013804e) (w 0x4e01c801302ca 0x1c9a01cc0030746 0x219414487010b8a 0x9c39082fd076a)) (q (w 0x4e01c80030026 0x1f7c5b0811b1b6d 0x77a01cc4950c06 0x327c38f405d931e) (w 0x3a451b805900ba 0xc5c39183a50e56 0xbf421687290db6 0x1c8409c8a5d160e))))))) (q (q (q (q (q (q (w 0x1760098003004e 0x4c02e86750309 0x25741d2800280cf 0x26a02ec05d00ce) (w 0x9c0098623121e 0x1c0c0b340678006 0x19c097811d0936 0x1254301805d0026)) (q (w 0x1c8c3ee82b080cf 0x1c9c216871f1452 0x17400983b70356 0xfc439480c5003a) (w 0xc013872100ce 0x2d3c0ae87dc8137 0x182c31f871f0be2 0x28dc02c8190816f))) (q (q (w 0x1c8c05b872b01d2 0xfc439480c50136 0x9c390813900ce 0x17400e80130006) (w 0x7433a8160803b 0x19e01387210026 0x22f413081b915f5 0x26e411830504ee)) (q (w 0x26c38f82c71b61 0x164305863f024a 0x19d439480c5146e 0xc013872107e2) (w 0x19c009801d00ba 0x17600e806712ba 0x2d3c38f81910e45 0x31451b8059076a)))) (q (q (q (w 0x19c1f887290e42 0x17400180270746 0xe009801d0cea 0xe001812500cd) (w 0x1e5a009cc2b1491 0x27ea00ec79103f2 0x240c397405d89da 0xe22033cbe5085a)) (q (w 0x27ec1b0891d09a2 0x26e3ba876f0ed6 0x1c7a05bc1690e3d 0x68c38f40d782da) (w 0x4160eb871e81fb 0x1c7a03dc07b0e3d 0x58c38f407180e2 0x456448871e8217))) (q (q (w 0x1c7a08dc1c502e5 0x714522411d8d96 0x5760e2891a825f 0x2c820b0c1c502e1) (w 0x2e9438f4163838a 0x59e5bc871e82cb 0x1c7a0b4cba70e3d 0x2ecc38f416d95ce)) (q (w 0x4ce0e2813282e3 0x1b1a0b9c9690e3d 0x2f4c38f4179838a 0x646518871e830b) (w 0x1c7a0c9c7e90e3d 0x7140d341a3927e 0x6960e281a4834f 0x1c7a0d5c1c51035))))) (q (q (q (q (w 0x10438f41b39916 0x6e644e871e8083 0x1c7a0ebc88f0e3d 0x71401041df9852) (w 0x7165d7871e8043 0x1c7a0f0ca330e3d 0x332438f41e7906e 0x5160a2871e83db)) (q (w 0x1c7a0cfc19f0e3d 0xcb438f41f99356 0x81e570871e8407 0x1c7a105c3e50e3d) (w 0xaa438f420d8d1e 0x86655e871e842f 0x1ca203cc0790e3d 0xc03a424987e2))) (q (q (w 0xa16001872484db 0x166434b80111a15 0x16ec4e5428989ee 0x130c415861e8517) (w 0x214a14bc4450527 0xa7e4a5898907f6 0xa9e3c086e50efd 0x7c42a142a98006)) (q (w 0x1da40378770855f 0x8fe001823f0006 0x182c402803304a9 0x23ba12ac4950cf6) (w 0x120c65a42b18006 0x35340c587090567 0x1dcc3b487751686 0xad63a786c50006)))) (q (q (q (w 0x172439781b70e59 0x19540fe852d0f8e 0x1cc4392874f0d8a 0x2e320dbc003056a) (w 0x1dec29682550342 0x1a743c187810f0a 0x31c212ac74f0d8a 0x7742ad835d07da)) (q (w 0x1e3c6d48a510b92 0x42402788a50f62 0x114c3c386bf04a6 0x9b437c86d5041e) (w 0x13e001823f04aa 0x3143d883390f1d 0x13c394800300de 0xc0db823f04aa))) (q (q (w 0x394177404f86de 0x25e40bd8b6b10ea 0x182c31f80c50b32 0xb242bb820f0492) (w 0x155c3c386bf0ade 0x1b54263855b0792 0x426124820f0df2 0x13e0018677009d)) (q (w 0x1eda0bdc2d3035d 0xa2439441af898e 0x2014164857705f2 0x1e1c35f860b0c7e) (w 0x83c37c86d50aae 0x1d3c32a800303fa 0x13c3978731098e 0x1c52027c723050a)))))) (q (q (q (q (q (w 0x2cd439a41b78bd6 0x1dfa0eec74f0caa 0x1e0c3c2877b07c2 0x9564778074847f) (w 0x42439742898006 0x2f42027c04f0e46 0x244c57788a90a7e 0x1da412987830f0a)) (q (w 0x1ac430586250006 0x13c3c386bf0df2 0x1b1447d87748213 0x42402782c58e9e) (w 0x13e027810905da 0x1a5c072801101e5 0x462cc80c509ee 0x10b439689b50e61))) (q (q (w 0x1bc39640f39206 0x1d3c34e80f30006 0x1ca2037c04f050a 0x201403780118022) (w 0x1c8c267860b0c7e 0xbe4008406f809e 0x133c001872300de 0x182c31f8805009e)) (q (w 0x340a037c1770023 0xc3c2847100ba 0xc000405d87e2 0x2ec44e54001809e) (w 0x2ffc23684c30892 0x17400087310596 0x1334001872300de 0x1ba40088125009e)))) (q (q (q (w 0x11439140018e9e 0x130a000c0010023 0xab42c4404587fe 0x94c3a786550e4a) (w 0x19dc027c0030e46 0x162c1fa405d8006 0x4079c73100df 0x5dc142872300ba)) (q (w 0xa14079804e80bb 0xa2a000c0010e46 0xc4bf826d024a 0x201a000c00100ba) (w 0x772027c18f03ca 0xc39187250596 0x201402d841680bb 0x2fe46c0405b8c16))) (q (q (w 0x83c1428a430316 0x17400082530e46 0x27841698b1281e7 0x1ac43a786550f9e) (w 0x9f469441098df2 0x13c08482790517 0x1da4329877302ae 0x1894000853d0006)) (q (w 0xab637c86b10c16 0x3cc15682ed0e49 0x5dc001805d0b16 0x16ec36c874080bb) (w 0xc13689cb0c72 0x182c2f7805d0002 0x83c0798125050a 0x3a407080110e46))))) (q (q (q (q (w 0x19542c482cb0362 0x4639182850e9e 0x157c136405d82ee 0x44092800312fe) (w 0x340a008c00100ba 0xdf40fb846b0722 0x2ec37587ff1096 0x297c130842d06c6)) (q (w 0x138c14280030fde 0x534305863f0a06 0x4400084cd167e 0xbec1c3845304da) (w 0x133459f80d70ee2 0xe2c008826d0002 0x9b40088001050a 0x1abc1d38b5c80bb))) (q (q (w 0xc266805d07e2 0x176000826d0022 0x16dc219896d1b15 0x15b439487090a56) (w 0x26642b1829b177e 0xc3f78a5f085a 0x9b4008800104a6 0x1d3c3748655050a)) (q (w 0x19542c4828481c3 0x44a074c7230e9e 0x35f466e83510afe 0x9b407480f384ee) (w 0x3a602e80110002 0x174074829b1031 0x400882530006 0x337202ec28504da)))) (q (q (q (w 0x1dc407082770aba 0x402e8179099a 0x38613682530022 0xa1407080f30809) (w 0x402e8179099a 0x19dc13682530022 0x1114370405d8006 0xc2668a751246)) (q (w 0x4402e826d04a6 0x441368a470002 0x1c84000c05d0002 0x120c11285c68023) (w 0x1fbc540405d80b2 0x146c2168a4d0736 0x87c00180190016 0x3862d8801104da))) (q (q (w 0x260a074c91312a5 0x9dc65a81a90292 0x3a43a786550b12 0x1afc00180190e62) (w 0x17641ac85b10f0e 0x9b400882b5043e 0x120440840f381c2 0x124a089c0e906ce)) (q (w 0x44c0db852d0342 0x1b1434e89bf0ce6 0x8943c386bf0e9e 0x182c402811f01ca) (w 0x1642418a810e62 0xc070872901e6 0x1dc2070c2b50706 0x67c0dc40e585f6)))))))) (q (q (q (q (q (q (w 0x16040dd800b01e7 0x384265821f10ca 0x1ea2089c01104da 0xd3c39483f50e92) (w 0x219408980e50552 0x38613680e10b16 0x128c03c82770809 0x28c10c848300f6)) (q (w 0x9b40708011043e 0x249c187820080f3 0x38410c80108227 0x2ec0fc860a833f) (w 0x67c0b6822716d2 0x384008887d00f2 0x224c429407982ee 0xb3a070c445108a))) (q (q (w 0x1c8c02c800300ba 0x3241ee894a80bb 0x99413480ac833f 0x145c48a85ed0812) (w 0x11a423388571056 0x67c2ec839706d2 0x16c400c8d3f0016 0x67e03c820b151a)) (q (w 0x1dcc38486010035 0x1be435880030ed2 0x6dc591801a8343 0x196c35881a1050a) (w 0xe5c30586f9121a 0x67c241873102da 0x6e008807904da 0x9b400d87eb10ad)))) (q (q (q (w 0xd04457419f80f2 0x2a340cf80f30343 0x9b426588650b02 0x219402e80110036) (w 0x1e400182550036 0x8641c985ca8037 0x17600d8011099a 0x6c02e820d0c15)) (q (w 0x1e200dc011151a 0xc5200dc01b0512 0x1761e38a4d1126 0x1d0c3c080d9039d) (w 0x1c8c05883630386 0x119423483a70282 0xc46f805d0bb2 0x9b42d880190016))) (q (q (w 0xe640088a8d0036 0x124405840798036 0x402058c31101de 0x36600885b10032) (w 0x2c4391850b0929 0x6400188df0282 0x16424180d90732 0xe8c00d85b100f2)) (q (w 0x6ec00540798036 0xf6423740b18342 0x2c40b68227153e 0x87c43286f501e6) (w 0x4400d807904da 0x2c61c98d3e80f3 0x21f413685030eda 0x6e00d801100f2))))) (q (q (q (q (w 0xc03cc8ef0ced 0x6e00d826d01b3 0x6540fa40ef8752 0x4061ce87f881e7) (w 0x7620a0c13706c5 0x4001876907fa 0xb1400d416d8036 0x5dc077c28501de)) (q (w 0x3be077826d0562 0x1da403e83a70e11 0x5de00d800301de 0x1cfc68c816f19b5) (w 0xb2c56f8b6f15b2 0x2c04481bd0f8e 0xc0bb81950e4a 0x6c1368011043e))) (q (q (w 0xe9c388416f8032 0x19540728b471672 0x5bc15480ef0e9e 0xe9c38540e58036) (w 0x5b4079860a82df 0x6c07288650002 0x36407783a302ee 0x31c142401b84da)) (q (w 0x31e00d80030022 0x31a06cc01b0e4d 0x2fbc39340e58096 0x188c38a40ef8d0e) (w 0xc3ea827281e7 0x10b459185a882db 0x13b40b680bb1452 0xc7c3f984d3029a)))) (q (q (q (w 0x1acc09b84c701b2 0x44305865b0b82 0x656257870c82ef 0x1fcc0a68b2304e5) (w 0x196c00d8195063e 0x254436f419f8c16 0x67c05d8a29085a 0x131c26984ed018e)) (q (w 0x65418f85c10d66 0x2ec01c419f8036 0x1fcc0a6819f02da 0x1c8c0bb8195063e) (w 0x440728729050a 0x1cbc063826d0036 0x5b643280398e62 0x196414283f50135))) (q (q (w 0x5b400d85c10cf2 0x1cc401c826d0b16 0x1dcc03780748137 0xc04d87b70f06) (w 0x2c3439140398072 0x31c001814080df 0x16a449a892080eb 0x278427682770eda)) (q (w 0x6c38481ff0a8e 0xb2c2e0889f0146 0x1d3c32a85d300ea 0xe400880a304da) (w 0x1bc14240118e62 0x1372008c7310022 0x19dc008403980da 0x49400185130006)))))) (q (q (w 0x272a037c01104da 0x4603780110006 0x1be0f581e1040d 0x1c0403083550e5d) (w 0xed439485c10cf2 0x394063801101b2 0x2e5409b804280eb 0x14e4301806d0072)) (w 0xc14287230e4e 0xdc26d0036 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523767),(1,1581242),(7,284755528881373901297253875741),(8,1966266),(9,7140002461224194651344586643136544),(12,14698537099),(13,123707540758560),(14,111834788935354930308956210),(16,69823804979453883109933103),(19,1581239),(21,136904231624737),(24,50184320121860138040179832348880232454),(25,12323713124063024250891),(27,157240297381920),(29,7342474940275581871033313390575622),(30,8707709978488175976587),(31,8265123242996786757658),(32,7896138809286270738478),(34,616566683599811957234349965472),(35,47832447057934),(36,63228898762790),(37,1843415),(39,11142297327020007612461),(40,66497856833785376934101137),(42,104580127140965141401460814),(45,53878217383947),(46,75264524570040276482154611),(49,842272645986779169),(51,1117015866782564441),(55,8486326512360916525102),(56,79724190720046),(57,193520556679200),(58,15436562464),(59,963884132261617799),(60,136903090765857),(61,113809051181102),(62,35737282281489),(63,8486484122404553154610),(66,2878016373708214689802),(67,11437499269896189689875),(69,284742833499844784083408519190),(81,1499200),(82,47832447057946),(83,15033663521),(85,106394327572149126222495776),(88,113812809498670),(90,66498779238556251163148428),(91,100616522227758),(92,36225803845735123880726898429438091379),(99,15033909280),(103,47834259308566),(104,14362787991),(105,13577312604388663763017),(107,127004801294382),(110,102815948193838),(111,36572404331758890657112070),(112,41377089716630811137409795305193496691),(113,1288072927828508679),(115,1288079526508888075),(116,109416273042152204662292544),(117,27202970889757340920266758),(119,103371644061222677013782550),(121,8486515702030589018128),(123,120409073868934),(125,891425033308082321392344514600),(126,102815813951534),(127,14020070494798304485403),(128,74962256293718163254272198),(129,9150666047630171045977),(130,94019452526638),(131,9150666030031340830780),(132,19940691821694616254342440043199905824),(133,127004935774254),(134,117659958247450),(136,66528171925564),(137,1121523315238363278),(138,113812003971118),(139,614087780763884681166529503258),(141,1035920284480225327),(142,103915459821614),(143,157232310468622),(144,157232310435854),(145,8486484171882576576554),(147,1080943082922696719),(151,8560329705972183662639),(153,8486470650642897723439),(155,136904298438801),(161,222104838832168),(162,1035930730847641646),(168,31131758528153741401669642),(169,13208413748962376736809),(170,1085493960879226896),(173,66526963638304),(174,8486326530504804843567),(176,8523413684433464639535),(177,69823804979453883109654575),(178,842264400186425390),(179,101716235460654),(180,851283146326745134),(181,1080899647851200526),(183,1085481322535190544),(184,10134544430),(185,100616723832878),(186,3394610782210772672534),(188,9187564043226314096687),(189,19647295332748786695208970),(190,136354005983347),(194,1121523315976249390),(196,9150666051479267647654),(198,916177787546131378791088799762),(200,1040455773166034990),(201,7932924208294592069678),(204,544997684231807009),(206,102815948431406),(208,69521278372141444151459974),(209,1049465169229725742),(210,120408067366959),(211,8486466158037648629807),(213,8486326530504804917295),(215,1080990362124550243),(217,6899911046514189877294),(223,9187518998981891260583),(224,12953493537),(226,127008760717358),(235,102814069121070),(237,968327251500466193),(238,1116928445742768160),(239,932338592495321134),(241,4422102624257213091369524367876211),(243,842267148361449518),(245,1035928528602734689),(246,74962256293718159294316590),(249,508963386433069073),(252,1950149901203800086),(253,1121499123834781831),(254,11806425149669825126432),(257,8892226959920952598574),(265,15054128497742792220704),(267,4422077860617513885383044423081990),(270,1121514516997644435),(271,136903090692231),(276,132504104689824),(277,819754100241612915),(278,157240296472590),(282,1117019163707097185),(284,9150625515233592598678),(285,517963990765641781),(287,896341132478276368665192325184),(292,704545),(299,62128514523178),(303,103367400765086945106993167),(307,53332421500945),(310,2031802),(323,127005942538286),(325,487304290122605574295806784790333489512486),(326,968376736571383955),(328,9150593972435423854624),(329,75264487744117670560399475),(331,75264487744117670493290611),(334,136352328261814),(335,5050914272049659553664894428692595),(336,136351858475181),(339,1008926176183844896),(341,508950192964624416),(343,13577312604388730609711),(345,113810863169582),(350,8597025012095827361942),(360,58492806847479776270408966350062223387),(363,1035913683047817277),(369,113259563843727),(370,43433863675930),(376,436899745752391729),(378,15100985367),(379,614090802119094909275252056096),(382,15099944983),(389,1288129554824822810),(396,63228026216527),(400,8855446081557708406826),(405,1121528813870055539),(407,9150621011631817146488),(413,72543814300120751295701080),(414,4464630036425815547983),(415,569518312461471699435135221875),(421,132506655146185),(422,14630527008),(425,1747449987975569480),(427,8855365002462174257199),(434,190221619183627),(438,75264524642103917632733299),(440,916150590515426508145647042576),(441,128100822999078),(445,124523824041332731275378705),(464,12987516754064486694928),(471,544971293066715168),(487,132506252214305),(496,13355960685452182904911),(497,981902380739747955),(499,47834259308599),(500,72543592907666668718784627),(504,1761313),(507,1504258905692782599),(508,1035951072483262497),(512,544998784078979163),(524,103367622153040725921095702),(525,1540278906820018198),(528,9187523502031762809013),(550,14020534422193027555388),(552,9150666051479267893455),(556,111829881506892948152139803),(557,1761376),(558,12765664863547799822362),(560,1558295504352788506),(568,123708951232545),(570,14020606479782770327612),(577,113809185431598),(579,9150666030035837517881),(581,1693419988063158360),(582,93468220284974),(585,6510313504),(586,428),(596,123151477047328),(598,105561236906039),(601,292760367212527630),(603,1585320401323098144),(605,12987052816778052313120),(606,103372345069028722682322966),(614,1859699),(624,1008919579114192929),(627,34759827421229969580310534),(628,508942495175147534),(634,113652235457531251960594505),(635,1288077325875019790),(640,15053083657681976754216),(648,1035933477075992609),(650,67707889642668919229775894),(657,7969961764346053001242),(660,6577274922),(666,63779258458189),(669,12618036865013211848759),(672,1918673076490464280591),(674,968389382498607239),(687,1121528813467205789),(688,34758646685478119228637190),(690,2957639),(691,1008926176184057889),(692,103371644007166285533864018),(693,59485386977857125768418501220448157702),(700,1711431636585504828),(706,136355885195379),(711,9150666051479267237934),(713,50029926727699),(714,1693419988130267192),(715,63228830932999),(723,6576889867),(732,208914994790460),(734,1396163716932059174),(736,424),(737,69520835506147046703808558),(741,1040455772025577518),(742,4280162589091381649437),(743,284757040223115861970487869450),(744,62128917250080),(747,213856219643910),(750,1121520016166494365),(751,213308745809960),(753,222652312666118),(754,224851335921670),(756,3449143),(758,1121523865665241272),(761,981902925864427635),(763,19646963250823611354791942),(765,1121499123901980838),(767,544998783407841367),(769,3514655),(771,33852284366665173325643792),(772,216057524879400),(773,432),(774,213310893555784),(776,1035947775424585742),(777,3186983),(781,3186987),(783,75264487744115471537471603),(785,123709487816849),(786,3547439),(790,3186995),(799,3547447),(804,7261716725888061932480330596040783),(805,1121523314097201198),(808,517963990832963606),(812,3481963),(813,3547457),(814,30790016974870),(816,9150566958536456036439),(818,220457719136328),(820,224306009833544),(821,3318087),(822,25995004526041467670028294),(827,15033958433),(829,3514703),(831,3187027),(835,12618554794363857715222),(836,3514711),(838,2147663886),(840,534855082268526168386226962446),(841,3514715),(843,1288077325875019802),(847,123160134090784),(848,8855473062466562695215),(849,1117024664419754081),(850,846820508149536170096974290966),(852,8043600134497303650358),(855,75264524642109967228846195),(856,3449191),(857,3481959),(862,8522904722144127213628),(863,3416427),(864,199019188535338),(865,53332421574688),(868,977344347165614102),(873,3416435),(874,3449203),(875,544971292731113504),(879,1121523865061326963),(881,8043748803868984664179),(882,6510305312),(886,3357699279667998572614),(888,1035946675981140174),(892,420),(895,65894353303307921782210586),(898,8043753311868605218931),(908,132504104444049),(921,50032745381907),(934,1810649),(935,413),(936,127005002899502),(942,9150593984536427307062),(963,416),(970,916145150349553544317935140914),(976,1117025214175617192),(988,50583642456143),(990,3209985700643714891790),(992,136352328237113),(994,1360149213027319825),(997,36573216069578322816008206),(998,9150621011627119288416),(999,1441187618913452064),(1000,35738154827808),(1004,1121528812863561843),(1007,2147696662),(1009,10469515297),(1015,6510280736),(1016,9529835563),(1017,63228831383590),(1020,9150666051479267770566),(1022,1040449725315334286),(1024,66528037625904),(1026,3547423),(1029,11806425149669892284448),(1034,65894464010804413272228039),(1043,11437526296992653131814),(1045,16711753843),(1046,16175136973),(1047,13577348635934796931113),(1048,119861197480051),(1053,3514721),(1054,1085490668451897377),(1055,9187523502581048852648),(1056,102814874558598),(1057,9187519000082476769395),(1058,9187460451637516640371),(1064,1121502422168338592),(1065,75264487744112722489966707),(1066,3481903),(1067,15101231311),(1068,14020606473185700462652),(1070,463901001343385614),(1071,463901001410535438),(1073,128104447197230),(1076,1008926173768187931),(1079,842273747645841542),(1083,64685279801646617910739091),(1086,127005875298350),(1087,571996609764109550677930729494),(1089,1121502422638174368),(1090,74961887183172657987985472),(1091,1612345298024603689),(1092,864793938631483456),(1093,13208413754460270542886),(1100,66526963752992),(1101,75264487744095128156168307),(1104,123159933321309),(1106,131956428611680),(1109,292764765259038737),(1111,981898531508961418),(1112,16175136940),(1114,1117025214175477928),(1115,8486484158686758821927),(1117,1121502422168215697),(1119,63779392733266),(1122,1918659564040838266886),(1123,1918673076490464280582),(1124,17531416866987303042629638),(1127,1666398390298755122),(1128,648584874647511056),(1129,136343804387383),(1130,1080930438875078768),(1133,1121523313761656947),(1134,851280397144834163),(1136,13208332681418425950255),(1137,869298094323687584),(1139,1103501769634365555),(1143,1121520016166486049),(1145,85768014135318),(1146,12282200097),(1147,409871001766641678),(1149,202317723344943),(1151,93468018196519),(1153,127008090284239),(1154,118211594215559),(1158,136904298930380),(1159,14362787863),(1160,75264487744095128089059443),(1161,1035933475129811008),(1162,9187577558973267247304),(1169,16175079636),(1170,13651108585133172252722),(1177,126447528566823),(1178,119310837670039),(1179,202317723312173),(1180,93468891430958),(1181,136905573990569),(1182,819734300642893839),(1186,66528171720760),(1188,26391433527334),(1189,1121520016703504534),(1190,2066283061724913516558),(1191,1441187618644819997),(1193,199019188731978),(1196,113809051148334),(1197,43433863675926),(1198,10470162465),(1199,1040449725517127830),(1200,3408064),(1201,53332421484576),(1202,136902151184556),(1203,1085494518957400233),(1209,1121523315909517519),(1211,103371201177185291808202822),(1214,108203325485551235314933807),(1215,12886179873),(1219,111834788980404120722473010),(1220,75264635363109005894017224),(1222,1117015867520909405),(1223,981898531509198990),(1226,8560329705974331457736),(1230,127008425828559),(1231,98416425255046),(1232,891425031574052344718489616454),(1233,75264118786712700272099528),(1234,968387731620216967),(1235,4462635249165255837419295248351370),(1240,1859771),(1241,72544035498868367010684970),(1242,1585329197751664672),(1243,10551947485560401297437),(1245,616564264862611905651410272407),(1249,1121520015696437393),(1250,1117005965138223182),(1251,62126769504273),(1252,1585320401255899168),(1253,12886081569),(1255,66528171884636),(1257,11409866798),(1260,15975173128199684227086),(1261,9529835559),(1262,517964540790104090),(1263,8486322008206566809616),(1264,35737886392352),(1266,1072111387911702669827462397966),(1269,12953550905),(1270,569518312498405754068088193139),(1275,1666430276203339874),(1276,106115422855328),(1277,925800),(1279,30830486416546749686562822),(1280,75264524642109967228846280),(1282,190221619183645),(1285,100616656707630),(1286,208914994831452),(1288,284757040223115861970487869462),(1291,7584055356),(1292,1378133375638200343),(1296,136905372786859),(1297,1711434386572714076),(1302,50029926785038),(1306,1504252308622983182),(1307,1745010702),(1310,1121523862913581171),(1312,9187564043226314301583),(1315,1121528813870391410),(1316,8855473083357954695207),(1317,1540294300318351379),(1318,136903762043084),(1321,8560329705974532849870),(1322,981904029939548275),(1323,63779392602162),(1326,1013428677307007133),(1327,35738154893344),(1330,59485386977857125768675234441385836614),(1333,1116992770998689846),(1334,508942495779250208),(1336,842273746773524627),(1337,123159866687693),(1339,10403111055),(1340,950359589014364275),(1341,842273747646120104),(1342,50033080901658),(1343,106115422945453),(1345,1044962122311327951),(1346,13873037005505900216376),(1350,113811735502894),(1353,12323352882822884278286),(1357,1693419988063158328),(1358,377),(1359,16174973135),(1360,1116992767508480032),(1363,66528171851864),(1364,63229167198250),(1365,8486430078658799058986),(1366,1040449725315375251),(1370,968382784086392978),(1371,8486484121854327513130),(1372,1121528813870399686),(1373,9150593986729276547159),(1375,66497856869814173953056908),(1376,106115557187752),(1379,972895730300936330),(1382,13208413755560453529638),(1384,66528171753532),(1385,103916399558813),(1387,1441218405574549536),(1388,1747432393037717551),(1389,222657211752454),(1390,123709890822301),(1391,1819489987075645487),(1399,886434588447329560670866243631),(1411,1013428127551463581),(1412,925744),(1413,544998782937825309),(1415,69521278381153046150889587),(1416,106115422748829),(1419,53332488683552),(1422,1040455773166624934),(1426,981904030141407347),(1427,995415378779332723),(1429,1072111384775679615552410804238),(1434,11806461178467179749408),(1435,127008760782983),(1437,65893541421349664530628668),(1438,8486511180284925698087),(1439,1121528813870399654),(1440,1117012562409021515),(1441,63229502742570),(1442,1396207699544703031),(1448,4464621008333423632416),(1450,9596829718),(1451,8043645160598039691296),(1452,508942496047685664),(1453,1540279456911474743),(1454,123158188392481),(1455,1040445322906222615),(1457,14943150779229098213398),(1462,927847080649941007),(1465,56826413423925238221193362),(1467,8523413693231168536710),(1469,127008760193063),(1473,14362877975),(1476,69823509831548701609443443),(1478,12987016787981905813536),(1480,1013429776415981724),(1486,56826413423925238221193367),(1487,1035927977571672118),(1488,1532018),(1492,136902151053472),(1493,123705796304985),(1499,9187577558973266985127),(1501,13577348635934797389872),(1506,132505044000924),(1511,131957033476281),(1524,101167351849095),(1528,132506251026447),(1531,981898531710288010),(1532,16712081577),(1534,927841582420713487),(1536,1612351895497400358),(1546,1040455772629418127),(1551,199019188731946),(1552,11408883751),(1555,9150666051479267508390),(1564,28110587807869520008265734),(1588,1950106471165780006),(1607,1008926177123631179),(1608,118761685925911),(1610,101716369670293),(1619,1396163716999208998),(1620,6125438744705404038538038238920710),(1626,11409670190),(1627,93469629595694),(1630,224306882388040),(1638,1044962122311065646),(1657,213858702778378),(1659,106115490029747),(1660,12953493683),(1662,1445703312900284454),(1666,891425031574052344718489354278),(1667,11437526309087952166950),(1674,9150512907648506642489),(1676,222654258888719),(1678,1918673077040220094479),(1691,136902151209141),(1695,11141234734),(1701,1121528813870096557),(1711,12765664862997775507482),(1715,981863890114289680),(1716,1008927826391924880),(1718,1080983767806246939),(1719,6509821981),(1722,981890282352754721),(1723,1288079523153321998),(1725,9150454358654328406184),(1727,981902378725490711),(1728,1035927981263224878),(1730,12027736552154121953286),(1731,11142342363015744405542),(1733,3579087224651779645480),(1739,131955220652110),(1740,1504245711217672239),(1741,16175136957),(1746,13208386727914703872047),(1748,1035951067315855456),(1758,13824811023),(1769,106115489833105),(1774,106115221528733),(1781,16175128745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546965 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x333201cc82d0bd9 0x140c0008721099a 0x1d4136801b0022 0x9b40638a47018e) (w 0x19da000c01100ea 0x4092897f0abe 0x6008800304da 0xe24a86890d49)) (q (w 0x2008c2a50001 0x2d0c3dd401b8b5e 0x229455440438f7e 0x308456640758f5e) (w 0x31e10d80008137 0x206cc2210001 0xb7c00040e585b2 0x3e607c80008283))) (q (q (w 0x207ac0f50001 0xafc00040f181e2 0x5de16e800082db 0x2076c0ed0001) (w 0x4410a41958582 0x66e008819a833f 0x20d4cba10001 0x67400041b18572)) (q (w 0x3f607e8000833b 0x20dbc2db0001 0x88c00041b98576 0x6f615b80008377) (w 0x20e1c2e10001 0x22240004115822a 0x76653f8000839f 0x20f0cac10001)))) (q (q (q (w 0x59400041f594e2 0x7de55a800082cb 0x2100cb9d0001 0x4450c420796e6) (w 0x5a60b480008417 0x2106ca7b0001 0x44075420f9362 0x3de07b800081d7)) (q (w 0x206ec0dd0001 0x2b4c00042159082 0x86e4fc80008433 0x2099c1330001) (w 0x6cc0004221851a 0x88e2fd80008367 0x20ebc1d70001 0x444644225857a))) (q (q (w 0x1de03b8000844f 0x212ac8830001 0x79c000406380c6 0x5160a2800083cf) (w 0x2136cb110001 0x21bc00042298452 0x60fd800084e7 0x5ea01dc0110075)) (q (w 0x2e7c2ad40118022 0x5ee05e808f0122 0x19da0fdc05911fd 0x16408f42858056) (w 0x32dc30588050513 0xa545058222851b 0xa6e4888222852b 0x10d43dd853b0f2d))))) (q (q (q (q (w 0xa9639485690eba 0xaa65cf8a6b0aa9 0x19da156c4c70f75 0xac5ae42b18452) (w 0x2b1c52a89048057 0x1c2f98d3f004a 0x19e5a18066804b 0xad60888b350ec9)) (q (w 0xade56688270ec5 0x1cc215ccd671445 0x9dc4a2806780ce 0xaee180818b0086) (w 0xaf63d3852d0801 0x120c69f814d159a 0xafe374837b0572 0x1d8a160c6e50f51))) (q (q (w 0xafc16042c59686 0x6c415d87250086 0x6c2e086b30e9e 0xbfa15dc18b00ea) (w 0x22bc2418b5d02ee 0x25144bb8277062e 0x4ac021871d086a 0x1a2415d81250492)) (q (w 0x1d407e801b092a 0x14b455b42bb8316 0xf146bf8002857f 0xfc412482a5086a) (w 0x12543448043069a 0x6c0c582bb00ea 0x26e04d82bc854b 0x15e410282c30329)))) (q (q (q (w 0x26c3d488d5130e 0x1be436a87350e5a 0x1d3c37485c10d66 0xade61082b68577) (w 0x6a400d82a50575 0xaee372875e854b 0xaf63608b410f2d 0x1cbc48784190e4d)) (q (w 0xc82160c24907e2 0x5b415242c78316 0x3041f5866c8593 0x155412d84d90d86) (w 0x1f7c4b1869709ea 0x1d9446a8987035e 0x35404d87b70f52 0x1cd430588050706))) (q (q (w 0x1704359874f0dba 0xa9416486f90daa 0x194204dc1a90036 0x1c841248567018a) (w 0xa94136871c854b 0x92421a812b024a 0x6c04d81a90e6a 0x4ae00d834c8137)) (q (w 0x9b63c686490f51 0xb0439a42a5878a 0x26c09584950d12 0xb442e8409b8e5a) (w 0x1d3c34e860b100a 0x3aa160c4950cf6 0x1a3404680c11ade 0xd465a8059023e)))))) (q (q (q (q (q (w 0x131c5a189530316 0x20143af87a90f4e 0xd62e086590c16 0x33cc04286b51341) (w 0x6c372803481d7 0x1ccc01d40358352 0x183430d819a8593 0x2c2423e80d3035a)) (q (w 0x2e340198b430a5a 0x1e343d487a700e6 0x1b1434e860b100a 0xce24a867b0e9e) (w 0xca0cdcd971555 0xa1401a40338dca 0x22c201ac72d0136 0xc0204dc1450346))) (q (q (w 0xa165fc896503c2 0x2d72095c12b0e59 0xe9c09581250452 0xf0c3dc42cb806a) (w 0x38c64782c8859b 0x1e943c78da901ce 0x201432c834d0ec2 0x6c0d4860b0b82)) (q (w 0x49415842c98596 0x8d201ac0350592 0x14c44e74235951a 0x67c317866508f2) (w 0x155c27a83c30796 0x94c2b78ad7117e 0x1d3c36e860b0cb6 0x1be436a85c10d66)))) (q (q (q (w 0x1e046d487a50f5e 0x17fc12442b1804e 0x1e943da8da90562 0x8d601a801b046a) (w 0x1e2a158c8990f31 0xd4c16642c99132 0x1ccc2f285d70cd2 0xd844e480e70976)) (q (w 0x182c40282b10592 0x92158c74f0d3a 0x3415882c9800a 0x3b4005400d83d6) (w 0x1bc5ae800c8563 0xd4013801b0e6a 0xc8c47b400d846a 0x1ccc073803b00d6))) (q (q (w 0x323c3c7833d0492 0x1ebc3d287b51b52 0x17044028659001a 0x6a400d82350c16) (w 0xc5c2cb8216801b 0x53405d87f30d1a 0x834147822304e2 0x20c24180dd0296)) (q (w 0x3f465a406b852a 0x1be10f84830342 0x37601383f116ba 0x32d210bc39900b9) (w 0x1ee00581e700f6 0x88a10bc21f042e 0x674082814b051e 0xdcc6cd4235852a))))) (q (q (q (q (w 0x35413a8195029a 0x2014346811f0176 0xd32165c0590c16 0x6c01a800d01ba) (w 0x1f444438010859b 0x170435981ff138e 0x9c3c0873100ea 0x463d78da900b6)) (q (w 0x240d082350595 0x1e6c492820500f6 0x1ac3898011042e 0x1ebc3d286f90daa) (w 0x6c10f80dd059a 0x79a008c035001a 0xca000c19d0002 0x172019c0110036))) (q (q (w 0x1c440eb800b075a 0x1b94164878d03b6 0x131c1fb803a80b7 0x29943f7403b86c2) (w 0x1e642638073063e 0x1d3c34e878d0f4e 0x1e7202ec5c10d66 0xd84399803b0632)) (q (w 0x16c02e872701ce 0x1704402867b0cb2 0x14f42c5860b092a 0xd4006801b0066) (w 0xd84376400d8022 0x159c270831f078a 0xea019c24907f2 0x19ec32c805b81ce)))) (q (q (q (w 0x125439985c10c06 0x1ebc3d28c8f0f1e 0x6c0088033001a 0x360d48035004e) (w 0xad408340118096 0xd6487868c8067 0x222c3b3405d80b2 0x28b4395406b8ec6)) (q (w 0x3761eb885680e7 0x1f7a0edcb430f4d 0x1c7406d81ff85ea 0x13dc1544217960e) (w 0x1ca40d083c500b2 0x1be436a84950c06 0xb5c4e380f2856b 0x1c940358acd04fe))) (q (q (w 0xc5c4ed85c10d66 0x10c019800d131e 0x1ae0c5874f0caa 0x1ac02c82fd0241) (w 0x12543018217058a 0x62c006873103b6 0x3ce02c8a2c80d7 0x1cc40ed806b0569)) (q (w 0x1ae00d80fd0316 0x85e394890f0d0d 0x25644c78317066e 0x6c24a868900d6) (w 0x1cda035c00d0746 0x31407742b585fa 0x4439483c50552 0x1be436a84950d12))))))) (q (q (q (q (q (q (w 0x62c39881db00d6 0x218c45a40118036 0xed417142cb9162 0x79c008800d0596) (w 0x1ea2008c06b033a 0x33dc11541db83b6 0xc6439442cd91ba 0x62c0cd81db0096)) (q (w 0x48403982b4859f 0x2a4a039c4950c06 0x7dc3948d7f018a 0x5c402c801f0242) (w 0x4400382cf0596 0x1ac24a86030cf6 0x46006801b033a 0x59c183813900e5))) (q (q (w 0x7e65a80591b02 0x1ae00d800d0022 0x8144c382b70e49 0x1cd401982c3032a) (w 0x182c31f874f0caa 0x1be436a85c10d66 0x4404d806b0022 0x1f0417e865c8023)) (q (w 0x4600881a88067 0x1c52035c2c50ec9 0x2a447340739686 0x1d9c08887648137) (w 0x3540ff800c8153 0x35418540118022 0xc5c45741678e52 0x6c418241718836)))) (q (q (q (w 0x2974364872a83ff 0x31451b80ff0e3a 0x1d3c37481250492 0x7fc39a8cb500b2) (w 0x4400d8721024a 0x2d0c28840ff801a 0xc5c4c784830e62 0x3141e286890836)) (q (w 0x1c8412481db092a 0x4400d83a30316 0x272a15ac0ff001a 0x3fc15a8cb50906) (w 0x3ba07fc1a90022 0x1c8412480c50036 0x3fc24a86890022 0x3d607a897e8023))) (q (q (w 0x2142008c0110351 0x1d1207fc19d04aa 0x1f7c6b680db1686 0xa140ed806b05fa) (w 0x62c0ce80ff0272 0x32d215ac011001a 0xad400f42b780b2 0x7e0d4800d0036)) (q (w 0xd4062805902e1 0x1a240ed806b078a 0x5c63948115092a 0xc4c1d289a70279) (w 0x2624429861f0812 0x5c42228845052e 0x4540c5819d0362 0x34008801b003e))))) (q (q (q (q (w 0x211405d829e803f 0x5c601a868d088a 0x3400f8cb500b2 0x262200fc01b0022) (w 0x20c43788b0f07f6 0xc640cd4297888a 0x1643f8829f83b6 0x7c14b8729006a)) (q (w 0x7e00d800d0022 0x26c65a83930849 0x1114422898902da 0x26e24a860302ce) (w 0x35404d82970219 0x6c008800d003e 0x7c1d1800c803f 0x170c07e80248137))) (q (q (w 0xfec2d0893b0346 0x1f644d189ed076a 0x4640774025888a 0x1254344810d006a) (w 0x26c00880250e52 0x7e006801f0036 0x6a2012ca0d1ad9 0x494149401f803e)) (q (w 0x51414283ce8137 0x34008801f0136 0x243c1cb800281df 0x3bc00d842d121a) (w 0xfc4124800d0022 0x1c72001c1a9003e 0x44439a4011929e 0x1dfc53e873a803f)))) (q (q (q (w 0x16469f40ef8ef6 0x282c139826e821b 0x297c13b814b022a 0xb0c0a081c3020e) (w 0x5160d48a8d004e 0xa8c06e80af0159 0x64c11080c91416 0x79c07e800d004e)) (q (w 0x7d2064c003151a 0x16408281210176 0x6e40f380c90342 0x1254301801b01fa) (w 0x1cba064c003151a 0x116c394872b124a 0x5140648195040a 0x1b5400d800d0962))) (q (q (w 0x32600181a90df2 0x3745058c950159 0x68405d81930442 0x28b406d80590fbe) (w 0x3f40dc81e703b6 0x2a34006818b033a 0x6a4064871d0036 0xdc65a40c98006)) (q (w 0x297c01bc27704e2 0x9c0ca82c3020e 0x37624a86030352 0x32406e811504e5) (w 0x682064c003151a 0x3f40f3823501c2 0xc0d48a8d001a 0x109413480b081bb)))))) (q (q (q (q (q (w 0x145c47385a91296 0x111407088451312 0x112058c2950352 0xa3c5c880b90892) (w 0x2ec0d9813d0016 0x2a340d080590242 0x8640d484950c06 0x2c403780dd032a)) (q (w 0x32414a801b001a 0x11608a8003004e 0x6ec0ef82651221 0x6a406480dd008a) (w 0x34238801b0006 0x341d18003004e 0x1be1b8870e808b 0x6a2030c0610c21))) (q (q (w 0x2ec0fc40b1857e 0x2dc00540b984ea 0x6a4058819a8193 0x114398801b0316) (w 0x32d4079871c8163 0x37605c8a0b0432 0x52c505816904dd 0x4a438e81410386)) (q (w 0x8fc305819501ba 0x9c0d485c10cb2 0x274c05b827281bb 0x1e54030806f03ae) (w 0x116c13680dd040a 0x170437c86b30daa 0x12c400d80b10352 0x1860018045001a)))) (q (q (q (w 0x76c124805b0f39 0x180c33d8659053e 0x66c24a85c10036 0x52c04481a9043a) (w 0xa540c5819d0002 0x93444d405b8006 0x297c05c8277176e 0x1c72058c2c30c16)) (q (w 0x4b422587011386 0x26e006809b0252 0x2c60d480b10329 0x2c414d826513a5) (w 0x170432c823f0136 0x18402d81a90036 0x16e0228003004e 0x1860ce8a0b1169))) (q (q (w 0x1e52058c0b90c15 0xb2405cc0590c22 0x2c410282730596 0x67407e801b00c2) (w 0x1be436a8027079e 0xc006805b0352 0x1ccc01d4061808a 0x1dec3bf836101ce)) (q (w 0x125433d86030f06 0x2e201dc5c10cb2 0x2dc1358cb5067e 0x65410281bb13a6) (w 0x1840b9801b0f42 0x6a402286f90daa 0x248a030c00300b6 0x9c404c82510b06))))) (q (q (q (q (w 0x52c0dc81b1051e 0xa54006819d0002 0xdc3e740018006 0x182c01d86030cb6) (w 0x1140ca82c3092a 0x6c0d48027079e 0x1840008003001a 0x152401e403780b6)) (q (w 0x99465a80390016 0x6ec4e981bd016e 0xa540008037018e 0xc006805b00c2) (w 0x32d201cc16d006f 0x1254301803b8512 0x9d453b8164807b 0x16e06a803c808b))) (q (q (w 0x2c601c8061806e 0xfc402082b111e9 0xc01b8a8d0162 0xee06a803a8173) (w 0x3b407880c90089 0x8fc05881290e3a 0xdc013801b0172 0x11600185c10cb2)) (q (w 0x9cc02083f10079 0xe401b80d5151a 0xa3201ec003008a 0x29f402a4041816e) (w 0x3c438e833f04da 0x2ec020827301f2 0x1a4c01c80d50fbe 0x6ec2e086b3092a)))) (q (q (q (w 0xc022803d006e 0xa9446781168083 0x1041f8824901ea 0x1b540228205007a) (w 0x9c2e086f90d66 0x6a401b80d50006 0xf41e78060807b 0x340018039004e)) (q (w 0x6c04d86fe8073 0x3405883f111de 0xdc06a8003004e 0x16a01ec1a90072) (w 0xe401e83cf0002 0xc013800d006e 0x13dc085810c8003 0x67407280a90296))) (q (q (w 0xc5c10b40038586 0x362668451131e 0x3408281890601 0x1ca430186890006) (w 0xe24a84cd08a2 0x2aec3ae83c507cd 0x1254344872912ee 0x263c08284ea801b)) (q (w 0x1334228800d062e 0xa01bc0010036 0x982001c0010036 0x243c3e0821716f6) (w 0x182c344863f0e42 0x13340008451092a 0x7fa001c0030036 0xdc0018471024a)))))))) (q (q (q (q (q (q (q (w 0x163c0f340038352 0x98201bc4cd0002 0x1640f6814d13d6 0xbf4305863f0d1a) (w 0x133409581b10e42 0xb0c00f40398002 0xe40928731060a 0x121c35e87ac803f)) (q (w 0x196c52f8b351a2a 0xbc201cc2bb0c16 0x196c0fe815b1b16 0x84a01ec6d70c16) (w 0x1e4c07380e30bca 0x20ec301803d0f52 0x1eb201ec01b092a 0xe401e80418dca))) (q (q (w 0x6c15382c70576 0xdc04480030002 0x95c3bf4039803e 0x95c388403d8ef6) (w 0x188c00840458e1a 0xf413f89c7008a 0x2dda008c60b0cb6 0x9fc0088729168a)) (q (w 0x6c390803d057a 0x62c00080390e62 0x1964305863f099a 0xdc00380030b82) (w 0x5346834011803e 0x6c5bb803d057a 0xfc412487210e62 0xdc003801f0022)))) (q (q (q (w 0x182c2e0863f0cb2 0xc0c58001099a 0x8643f140038352 0x2a40f0810703ba) (w 0x6540d482c30ea2 0x6e4001c0010006 0x7e16680028023 0x3640a582a103b1)) (q (w 0x440008751003e 0x36c3bf401f8006 0x1c843e0825c806f 0x534305863f040a) (w 0xc2668001184e 0x440008751003e 0x2c9c43b40038352 0x2a7c02b80b5133a))) (q (q (w 0x41d38bc50732 0x4600d80fd033a 0x1c6439688a10925 0xdfc087401f876a) (w 0xe609f83b91ad2 0x182c31f82610e41 0xe42608ac71706 0xb8c69f814d09be)) (q (w 0x7140f38011003e 0x141413b82470036 0x784458830119f2 0x46f582290296) (w 0x133407e819d0006 0x7e67e87ce8023 0xcd458e8105131d 0x34fc26f898e8073))))) (q (q (q (q (w 0x1140828c14808b 0x16e00d819d1162 0x1860008003099a 0x1d6a04dc3af1675) (w 0x161402b40b18d52 0x2b7414e8abf04a2 0x2a1202bc0af0c46 0x15bc0ce874f0dba)) (q (w 0xc39280af84fe 0x1b943b040b58022 0x1043da40b78ebe 0x3f402b80b7016a) (w 0x6746f5814b0022 0xc1a581b10036 0x1334000819103ce 0x1cec01b80ee8083))) (q (q (w 0x6c02080af006f 0x15e00880610006 0x1cdc057c0db14f9 0x1d2a05ac75b0ebe) (w 0x2be3cb87ad015e 0x18402080b500ae 0xc643bd40418036 0x2a7454d40578efe)) (q (w 0x1ca4058805704fe 0x1ca44ca84ed0cc2 0x400d834b0082 0x18400884cd0006) (w 0xc6439540118372 0xe9c393801b0083 0x92411483cf16ba 0xc0088061824a)))) (q (q (q (w 0x2ec3e0887e8023 0x1c840f083a30472 0x1cd419a8903085a 0x2de00084cd0ea2) (w 0xb0c10c809b0169 0x1d440f080b70e6a 0x11ec0ba409b8002 0x6c39d877f039e)) (q (w 0x1f2c0fd801e816f 0x7e06280b704fe 0x1d7c39b8a6b0b99 0x1cd400d801f0eb2) (w 0x78404d87290432 0x1d440ca801b0586 0x7e00880010006 0x1d440f08cf91af5))) (q (q (w 0x8e204dc0110002 0x64408a83a3133e 0x1d3402840b78002 0x27465a84270102) (w 0x29e40a582010012 0x14600087510456 0x1dfc3bd82670f01 0x2ec4a640818e16)) (q (w 0x32d4101805903ee 0x99c38340b984fe 0x2e43ad875f0ec2 0x1c82040c48d0102) (w 0x99c3da40338066 0x2043d687970e36 0x364005848d0066 0x6f410280510292)))))) (q (q (q (q (q (w 0x26c00d80b70322 0x133400f80010022 0x308412e40338006 0x2bc13f860b0c7e) (w 0x2dc0198037016a 0x26c00d8205099a 0xce0018011003e 0x53439087c10f79)) (q (w 0x1ca465a89d300b2 0x4400f809b0066 0xe0d4800300c2 0x2943af847b13b9) (w 0x5b400140118e3a 0x7c01d8002803f 0x25fa019c4950c06 0xadc51b403b842a))) (q (q (w 0x1c8412480d5018a 0xe0018033003e 0x83c43e8189050d 0x2dda00fc0010006) (w 0x894011819300b6 0x259c27285cb041a 0x21f40ce80fd099a 0x274c0008003003e)) (q (w 0x6a4000800310fa 0x7e59288768007 0x3642d185a9049e 0x3440f1883e8047) (w 0x3640228023048e 0x6140a581b11a6e 0xc00d8039033a 0xf8a011c4cd0002)))) (q (q (q (w 0x36412880ad0b06 0xe402e80228067 0x8e00084cd0036 0x10ac2cd809f04a1) (w 0x1caa01cc0d90852 0x16943448a73097a 0x93c24a8315121e 0x142401c80330166)) (q (w 0x13340c2814b09c6 0xc0d8801b033a 0x107405640338002 0x168c2d4824f14a6) (w 0x52c06c803309be 0x400184cd030a 0x1c140684033833a 0x160c00d84e30b36))) (q (q (w 0x426681850296 0x16a201cc003033a 0x94401c84df126a 0x6c406c80330132) (w 0x426681850296 0xce0118003033a 0xe63058c690161 0x1162718bcf0851)) (q (w 0x11426f88150dbd 0x11642180ad07ae 0x1462718bcf158d 0x11402884df1375) (w 0x9dc12380390e52 0x36407e814d0066 0x52c0d88d370036 0x67400084cd030a))))) (q (q (q (q (w 0x1c9a019c0230006 0x125433d872b146a 0x13ac69f831700b2 0x79c00d80230066) (w 0x92011c001099a 0x71400040258ada 0x1e40014033899a 0xb1c09b87e28073)) (q (w 0x18c00d803d0262 0x49407f87310072 0x62c01981e70046 0xc26681850296) (w 0x8e0b6819d0002 0x257a019c0cd1711 0x70c0ca820114f2 0xe619a864b0296))) (q (q (w 0xf64878b551969 0x8c00080030072 0x228421684a88073 0x400189731206) (w 0x6c0118039007a 0x25cc45084a88073 0x10b400f80010006 0x92c122824d0b4a)) (q (w 0xe406c81950282 0x6c011800300f6 0xe610c8206803f 0x14c01ec69f021d) (w 0x109c5268445085a 0x2c2022c1c30006 0x182c31f80518b7a 0x1143948b77029a)))) (q (q (q (w 0x8041028a79013a 0xe40a581c3032a 0x8c00084cd0ea2 0x35b201cc01f0036) (w 0x47c23a88690582 0x21640a5811d00b2 0x1ba424a86030586 0xfa022c8a10e9e)) (q (w 0x10b425b805390d2 0x6541008a79084e 0x1d4401c88a1008a 0x125441d80230002) (w 0x1a32022c01b003e 0x1c402c83e91922 0x784174800b023a 0x6fa02dc003088a))) (q (q (w 0x274c3e78ac704ee 0x240a581b7006e 0x43a882c300b6 0xc222860b0cb6) (w 0x80453c894a8013 0xc0228009032a 0xe400f801b0046 0x65402e811c8013)) (q (w 0x43a880090296 0x81402840378046 0x2ddc0a680370073 0x182c004863f0e52) (w 0x7c00d8001099a 0x1114026803c8013 0x1694216800b149a 0x243c13140378006))))))) (q (q (q (q (q (q (w 0x1165bb814d007b 0x1c84305863f006e 0x3641208243047a 0x40a08195040a) (w 0x7c0118009041e 0x111419d872c806f 0x13dc394404d885a 0x169465a8059009a)) (q (w 0x180c05a8245049a 0x2c5c029404d892a 0x111402240519142 0x8f42d2842d00a2) (w 0x1340ca82050486 0x83c05a860b0c7e 0x6c00f8009006e 0x2601180010006))) (q (q (w 0x2ab4019401f842a 0xcc00887288067 0x35400080f7003e 0x124c01f40118012) (w 0x1ca406a804b1142 0x2d424a86030d2e 0x4407b821501aa 0x83c59b40098012)) (q (w 0x2572008c0d7196e 0xacc01588ef0bba 0xe40ca401f8006 0x182c31f814d0432) (w 0x49410d402b8492 0xde18c8d748067 0x1a4c01580550066 0x7c5bb84950296)))) (q (q (q (w 0xfc426687510036 0x8c00880090492 0xcc6ba402b8002 0x1a4c10a80551abe) (w 0x7c3a884950296 0xfc401580d501ee 0x8c00880090492 0x95403c401f8002)) (q (w 0xf2015c003024a 0x1c840a08195040a 0xfc40158b77029a 0x152019c001099a) (w 0x1a4c31f8033006e 0x6c01584950c16 0x7c12a824907e2 0x8c0088009024a))) (q (q (w 0x95401d80030002 0x440048125003e 0x6a400080030046 0x80405089388013) (w 0x20ac5208a0106da 0x2fe40a58d4b196a 0x40d484cd1442 0x440a488b08023)) (q (w 0x400180090a06 0x34fc11a89d28013 0x4001800910fa 0x22840338b168003) (w 0x49409d813500ea 0x62c0d8801b060a 0x17c15c81268007 0x1d4009804303aa))))) (q (q (q (q (w 0x1d3c37484951076 0x260ed85c110aa 0x2409c82fd11e5 0x6c18281db024a) (w 0x403580030362 0x4c59e40038316 0x6c0914009916e 0x460cd89b30a5a)) (q (w 0xe001818b0002 0x211429180251229 0x1c72009c74f0dd2 0x10b40098729136e) (w 0x4d403a88a1162e 0x1254301806b0276 0x1a82009c12503b6 0x7544a481271686))) (q (q (w 0x215424a883b0012 0x17c03940098b82 0x240b8801f824e 0x6c418281250026) (w 0xc000818b0036 0xe000818b0022 0x263dd81f30e35 0x1cd40888b0b0f51)) (q (w 0x6c16181770e3a 0x4ec4508a228023 0x261c6e98735060a 0x1ba40088195040a) (w 0x6c37c86d50e9e 0x4e08880088023 0x1ea4011cd770e2d 0x2a438e8013024e)))) (q (q (q (w 0x125430182c302ee 0x15bc0048a6a8027 0x10b44da845a8013 0x1fc1248729084e) (w 0x81453c89870012 0x4400981950402 0x125441d80030036 0x2600086f90daa)) (q (w 0xd413181cd003d 0x1132008c90f0e42 0xb0c0a58ba90276 0x4e39881b702ee) (w 0x97200fc2990601 0x9637c85e91266 0x28342ba80d3001d 0x1d3c37486c50a5a))) (q (q (w 0x1d7c3b087370eca 0x4ec45080250ec6 0x76410d8277024a 0x81445d801f0296) (w 0x1d3c3748013032a 0x7cc388400f8036 0x285c23d87a70ebe 0x4e0bb82c30e3a)) (q (w 0x49c3d480230e8d 0x125430181770026 0x9dc01287208027 0x9dc01240239bba) (w 0x228409f80ab0606 0x964ae84951076 0x2574012894b0021 0x52c01186f90bd2)))))) (q (q (q (q (q (w 0x8041028a79003e 0x6c0078013032a 0xe00080030012 0x265248487194d) (w 0x1cc45a88b430f05 0x1cba007c04300d6 0x460c587311686 0x1e0c3c4897d0eb1)) (q (w 0x7e0c182ae8027 0x4e2e086b30025 0x7c46340238002 0x1a4044800f0a5a) (w 0xb0c11b89d9040e 0x8c17b8a6d03e2 0x43a7860b0d8a 0x4639880110006))) (q (q (w 0x1be42f480130011 0x1cbc5dd87348027 0x1b14000852d03e2 0x1c8400480130e9e) (w 0x1be42f480110492 0x632004c0030002 0x17941f082090d06 0x3040628085118e)) (q (w 0x13cc0cb808b02f6 0x55c5a187f309e2 0x1acc3c18aef1226 0x1b1447d80118b82) (w 0x23ec3ac40138e9e 0x258436986bf0026 0x972009c74f0d8a 0x42200fc20904f2)))) (q (q (q (w 0x8e0d7804f0516 0x215435985e9003e 0x29243c285c10df2 0x400987650f6e) (w 0x4e004858b0006 0x277c59e81370e89 0x1582012c00102ae 0x1fcc2798263064a)) (q (w 0x1e0c57781571686 0x9f410885408057 0x7c6c3826303a6 0x4a40968025194e) (w 0x31401581f10262 0x215439082490002 0x1be42f485c10d66 0x2400180130e62))) (q (q (w 0x82413d825c8007 0x178c0a981428013 0x3040cb818f098e 0x1acc346885d02f6) (w 0x55c00486d50b82 0xe82009c6f90bd2 0x20ec1d183a70036 0x6d468e401f892a)) (q (w 0x54c4638aa91292 0x7c00e84c70422 0x4c034806d00be 0x17a42e086b30012) (w 0x40ab86f90daa 0x6040cb856a803b 0x217c42e817b0182 0x135437c86d50d1a))))) (q (q (q (q (w 0x7e2e086b302ae 0x1e5c012c3a70e35 0xab400f806d00be 0x76000853d003a) (w 0x1ae433f8adb0799 0xfac1a484fd0d6a 0x96c4a2859514ae 0x1d3c36e814f04b2)) (q (w 0x1652019c0c10ade 0x75446382810302 0xd6019800903a6 0x13dc08f817b0182) (w 0x1b7424a86030d1a 0x17a42e088550e9e 0xde2b786f90daa 0xdc036805f02a9))) (q (q (w 0x14f4000801d0f76 0xde6cd8194803b 0x165c299802f1189 0xbe42e8aa90a52) (w 0x2b442dc83771871 0xe604b82270466 0xe40ac80170fe5 0x180c346811f0b4e)) (q (w 0x1b542ab86e9092a 0x170435984f50df2 0x2b4201cc74f0dba 0x17943b08233197a) (w 0x1945fe83a3044e 0x13d404b803900d2 0x2e7c3b38a6b0aae 0x1b5400e87630552)))) (q (q (q (w 0x170437c86dd0d66 0xee00180010e9e 0xd1c1938183194d 0x55c47084d51a0a) (w 0x2fc41d383a0807b 0x7e263801e807f 0xba01ec4c70079 0x8c4443802f918e)) (q (w 0x1f7c13082630126 0x36943f9834701d6 0x1a40368065098e 0x162c29e8157003e) (w 0x1be42f485c10d66 0xc01d872f0002 0x6042f285008077 0x1240e98017068e))) (q (q (w 0xec39040438fe6 0x5fc0d686068077 0x20c42f885d05e6 0x49429e83071396) (w 0x221c682404584ee 0xc1c29e84c7095a 0x8240228d190d72 0x98413182770422)) (q (w 0x1c84062812502ae 0x17a42e086b30492 0xc39780010df2 0x2b3439a40038076) (w 0xee0ab85c10d66 0x54c1088069005d 0x1efc0d789870026 0x1704359822f0076))))))))) (q (q (q (q (q (q (q (w 0x1d2009c6f90daa 0x76c0918401074a 0x21543e287150036 0xbe3db852d0b82) (w 0x6c6798b630f4d 0x63c0cb81430bbe 0x1eec296882f005e 0x180c11780130f6e)) (q (w 0x34dc3a786c5092a 0xd1c042401381ca 0xaac042808a805f 0x1b5432c801109e6) (w 0x36941a381970df2 0x55c3f985c10d66 0x3e00787310077 0x2154008803b1b0d))) (q (q (w 0x1be436a85c10cb2 0x8c3c2401182ae 0x55c007858b0022 0x17043598855045e) (w 0x1edc47d8782801f 0x1d3c3628013001e 0x3e00180010e42 0x742008c1571291)) (q (w 0x21a009c5c110aa 0x39469b4023817a 0x19c435d803c8077 0x8c034806d0bca) (w 0xb42c581570a7a 0x1704359801110be 0x439786f90bd2 0x2db2016c00f003a)))) (q (q (q (w 0x17c2fb803d82de 0x8c00f806900ca 0x1be42f4853d045e 0x162c016803b02ae) (w 0x1cbc0078003003a 0x5ec0a8401d8002 0x74c3468197031e 0x1b542e088550026)) (q (w 0xe9c49e40138df2 0x7940a8401f97fa 0x162c01d80430eb2 0xe2016c53d045e) (w 0xb43b382a914d6 0x47c009817b0b4e 0x180c117801f0d1a 0x1b542e08855092a))) (q (q (w 0x745cf87630df2 0x3e0018001001e 0xf4009c27d118d 0x217c653802300d2) (w 0x1cbc04181570022 0x1be42f482491396 0xc11781c10002 0x1c9200ec00f0e42)) (q (w 0x1cbc0ab8ca705e6 0x437c85e90492 0x1c84001801d0382 0x238c0ca401d801e) (w 0x69c14f401f81ca 0x52400f818b034a 0x1a4009802a803f 0x8bc0628ca70046))))) (q (q (q (q (w 0x1be42f485c10d66 0x4941f88249003e 0x217c00881570006 0x7400787210e5e) (w 0x4600e87310002 0x329c179802b0f09 0x1acc3908249018a 0x4437c85e90b82)) (q (w 0xc00f872f02ae 0x1c8412483f1024a 0xe000801d001e 0x1c6a007c21b0295) (w 0x32a2008c05f01be 0x4e0fe827904b2 0x55c6d2802f0fe5 0xb942e086b30e5e))) (q (q (w 0x180c08f80650fbe 0x400180d5092a 0x4c5ac401d8e42 0x1dec3c983571016) (w 0x2ec05e87290ffa 0x1a402c87df0d2e 0x20143a7865500da 0x1142009c60b0c4a)) (q (w 0x24dc0a1401f8226 0x1f7c34b8b5e8047 0x982015c60b100a 0x2cdc0b1402d8396) (w 0x1ca200fc001003e 0x36145ad402f808e 0x19ac68c83c91496 0x9e434486c50046)))) (q (q (q (w 0x2d6424a874f04fa 0xb2011c06914da 0x234c3058aa10c7e 0x116c160872a805b) (w 0x1ca408f801b0e62 0x1c9c24a860309ee 0x75201dc0011b7a 0x10b4348403d918e)) (q (w 0x1ed41b08b17008b 0x231a023c7ad131a 0x16540ea80090502 0xbf4023856f0066) (w 0x37ac09784ed0036 0x1d3c36e863f099e 0x408f81790a7a 0x2f405d860b0c4a))) (q (q (w 0x13dc394868d0182 0x2626684950c06 0x244e280350f2d 0x13dc08f80bd0182) (w 0x125430184cf0d1a 0x1b74305863f0c4a 0x13340bc853d0e9e 0x7401d8dbd0002)) (q (w 0x7c01740098002 0xb4392402f899a 0x7400480010226 0x8c392402d80b2) (w 0x1ca439880010706 0x40098119005a 0x74004802f099e 0xd142c989fe8027)))))) (q (q (q (q (q (w 0x1ca428a800d1576 0xe9450887b08047 0x6c4fd81270f52 0x133c46d812f09da) (w 0x11dc306402d8706 0x288c27c85350bae 0x1c6c46887110422 0x6c01183a500de)) (q (w 0x1941c184cf13f6 0x1b543a786e900d2 0x46402f802d0df2 0x7c39480590056) (w 0x24009802f099a 0x1fba019c001003a 0x49c1d287b10206 0x1ca408c802d0066))) (q (q (w 0x164266801f0056 0x240008013005e 0x61c0104013803a 0x8a00fcb1d1506) (w 0x19439480c50706 0x1a3400d83a300d2 0x3140098179099e 0x24266801f0e52)) (q (w 0xfa004c001003a 0x24390401380be 0x1d3c36288fa8013 0x182c595895a803b) (w 0x28c004401f80da 0x8e15587268043 0xae402822d13c9 0x400480230145)))) (q (q (q (w 0xb601c88be8047 0xdb2011c0230e61 0x1abc2108a3d04d2 0x13342818b3f1572) (w 0x542017c0230012 0x131c16981090b4e 0xce52f81e5011a 0x169c111814d0085)) (q (w 0x162c01984c704ee 0x7c172895b011a 0x1cbc036860b0c4a 0x57c01e40338a7a) (w 0xd60f48ad90c26 0x34141a38565064d 0x1a40e587f31802 0x15dc4fb4039898e))) (q (q (w 0x10c0a6815104ea 0x47c05d808d0b4e 0x7940f480390d1a 0x189424a8603098e) (w 0x1be436a86b10c16 0x88c35b80fa8073 0xb4c13b88870c12 0x162c3e889e105aa)) (q (w 0x1c9a01dc6f90d62 0x401780a30066 0xc2017c0230012 0x2b7c56c85e30c26) (w 0x11cc022403183d2 0x6c3bf8b5706c2 0x9c036895b0176 0x1df400d80568067))))) (q (q (q (q (w 0xce01387810066 0x36640ea85210aad 0x18b400b8015033e 0x15bc00acad9006a) (w 0x133c129873515ae 0x1b5432d84950cf6 0x256c172808d0df2 0x7c036860b0c4a)) (q (w 0x2401780330002 0x188c3a540178002 0x1eb438d87a3145a 0x52019c02f0cc2) (w 0x1be436a84950cf6 0x56036860b0c4a 0x7bc0198ad70ade 0xb9400f865b011a))) (q (q (w 0x133c129860b12b6 0x5c00d800100da 0x5e39380210012 0x37c04a8093119d) (w 0x1b543ef868d00d2 0x24452b401f8df2 0x1a406f4033811e 0x155c1058a5e806b)) (q (w 0x178c2bb82d30c62 0x794021815902a2 0x1eec15689d90b4e 0x189403686f90daa) (w 0x256c172808d0c16 0x1b400a89d8807b 0x256c172808d0c16 0x15bc263802c802b)))) (q (q (q (w 0x15bc56b8015005b 0x182c32d806d007a 0x7c0198034802b 0x1e443cb89c5005a) (w 0xbc00b8021002a 0x14f400482530002 0x16d452f40158046 0x71c1118aa904ee)) (q (w 0x182435b8d05029a 0x1be4358858b0aee 0x5e01d81e903ca 0x8e3d885cf0f51) (w 0x6c10284590efd 0x1a3408f80bb02ba 0x1b5424a8603004e 0x5ac000402f8df2))) (q (q (w 0xf600e8000806b 0xf1409b8a050e8d 0x1c5c3cf87a90046 0x194089801b007a) (w 0x403e803500b2 0x133c24a86930706 0xcac1328036806b 0x47c0ea80d50316)) (q (w 0x2cfc0a685030c4a 0xd400d8013099a 0x20ec301860b0002 0x840048015092a) (w 0x57400b89f6806b 0x13a405d87b7035e 0xde37c86d50d1a 0x88c08d81471135))))))) (q (q (q (q (q (w 0xf60008a6d04ee 0x2aa418e853109cd 0x72401c88bf0fe6 0x6bc01d80170396) (w 0x194034803d0f6e 0x162c1c18001006e 0xe43974017843e 0xb4c56f85e30186)) (q (w 0xa4111827714be 0x5745fc82730236 0x47c01580bb011a 0x180c2c580010d1a) (w 0x4c29e860b092a 0x8401a80170036 0xe0c00084951076 0x4e0048015043e))) (q (q (w 0x50c141823b14bd 0x7940f480c315b6 0x12cc3df879f0f52 0x47c00d872509d2) (w 0x9c24a86030d1a 0xe9438540178002 0x37a010c77d0522 0x1e8c2b7801f0066)) (q (w 0x74011402b80d2 0x8401580650706 0x133c00b801b00be 0x42668451004e) (w 0x89c1d2806e803b 0x94c5368b59046e 0xc5c525806900ca 0x1254344801d0202)))) (q (q (q (w 0x6c02f80210056 0x9c00b86f90daa 0x8e00084cd08a2 0x292c01180df0f7d) (w 0xac00e8101062e 0x5c034805f0042 0x133422884950d12 0x2400a80270002)) (q (w 0x73401740178026 0x244c56680e9183e 0x9c3c487830f0a 0x1e1c35f86f90d62) (w 0x1ed40f88800803b 0x164a010c7af0f62 0x1c6c38888d10066 0x13a403483a50022))) (q (q (w 0x1a8c00e802100fa 0x1c5a008c01b0002 0x1f40108011074a 0x5c3518001003a) (w 0x4600480150026 0x32c003833703ed 0x2400a801100ee 0x47c01884b2800f)) (q (w 0x7c05f80c301be 0x2b5c31284950c06 0x1e22008c60b0cb6 0x10b455340178916) (w 0x1f4012401d9206 0x10b42768017003a 0x9c00089031506 0x5e3a786dd099a))))) (q (q (q (q (w 0xf141b285cf0f69 0xed43d684950d26 0x43d1807d0e36 0x44394401d899e) (w 0x5c051801b003a 0x133c1c182530002 0x5400380130012 0x22ac46882ac8023)) (q (w 0x9dc392855b0ab2 0xefc0d58be9040a 0xe9c2a280cb134a 0x4cc01380190016) (w 0x9c4428780802f 0xcc11385568033 0x2b5c2b7801f00d2 0x7ac6d487af005a))) (q (q (w 0x2c0148019065e 0x1b54305865b04a6 0x1b8c1d181330df2 0x1b540038001002e) (w 0x5400980110df2 0x17fc3cd400b8012 0xcbc0f58da90f4a 0x2c00d83a300ee)) (q (w 0x5400480070022 0x49400740078026 0x29a004c12504aa 0x104124400b907a) (w 0x3e39380070036 0x22008c677000d 0xe52009c1251752 0x28dc230805906b2)))) (q (q (q (w 0x2200ac4950d26 0x2cdc5fb400991b6 0x13340b087f9000a 0x9c007800d062e) (w 0x1c00d83f10012 0x3a002c0110002 0x36002800708e2 0x52004c009000d)) (q (w 0xf1406d80cf062e 0x9c39080c50e56 0x5f418140158492 0x5438e817714ba) (w 0x3c00d81250012 0x16003800d000a 0x1c00784710021 0x1e940cc87ac8013))) (q (q (w 0x122006c7a70f52 0x40c3d787cd167a 0x4c006865104be 0x28dc1f884950d12) (w 0x9240138721018a 0x19445d5845c801b 0x31406a800d0e56 0x2401387210006)) (q (w 0x6c00284950d26 0x1c12481250002 0x241d1800a8003 0x6a4003800f0002) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h12 h31 h55 h59 h61 h76 h79 h88 h95 h104 h117 h123 h125 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3919 u12 12) u76 76) u79 79)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u53 := (R (R (R Z3935 u12 12) u76 76) u117 117)
  have u62 := (R (R (R Z3939 u12 12) u76 76) u126 126)
  have good : Claims4 f s2546965 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1205,(R u98 Z2157 98),Z3464⟩,⟨(R Z348 u79 79),Z1403,(R u62 Z2343 62),Z3703⟩,⟨Z675,(R (R (R Z1654 u88 88) u95 95) u128 128),(R Z2673 u50 50),(R (R Z3895 u12 12) u76 76)⟩,⟨(R u18 Z983 18),(R u98 Z1949 98),Z2995,Z4070⟩⟩,⟨⟨(R u65 Z128 65),Z1267,Z2205,Z3538⟩,⟨(R u65 Z443 65),(R Z1445 u76 76),(R u63 Z2390 63),Z3760⟩,⟨(R (R u15 Z749 15) u31 31),Z1764,(R u53 Z2719 53),(R (R Z3923 u12 12) u76 76)⟩,⟨Z1057,(R u104 Z2044 104),(R (R Z3118 u123 123) u128 128),Z4121⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1322 82),Z2252,Z3581⟩,⟨(R u15 Z529 15),(R Z1494 u95 95),(R u104 Z2479 104),Z3806⟩,⟨(R (R Z828 u76 76) u79 79),(R Z1796 u97 97),(R (R Z2880 u40 40) u55 55),Z3951⟩,⟨(R u82 Z1120 82),Z2067,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4165⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1366 u31 31) u59 59),(R Z2302 u61 61),Z3633⟩,⟨(R u15 Z630 15),Z1534,Z2636,Z3861⟩,⟨Z948,(R u53 Z1866 53),(R u125 Z2945 125),Z4041⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z2109,Z3324,(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1239,(R u98 Z2163 98),Z3489⟩,⟨Z406,(R Z1418 u12 12),Z2351,Z3722⟩,⟨Z719,(R u34 Z1719 34),Z2681,Z3902⟩,⟨(R u82 Z1011 82),(R (R Z1979 u40 40) u55 55),(R (R Z3017 u114 114) u126 126),Z4077⟩⟩,⟨⟨Z194,(R Z1282 u81 81),(R (R Z2221 u111 111) u123 123),Z3546⟩,⟨(R u65 Z450 65),Z1455,(R u63 (R u15 Z2398 15) 63),Z3765⟩,⟨(R u15 Z780 15),(R Z1769 u33 33),(R (R (R u53 Z2726 53) u55 55) u61 61),(R (R Z3929 u12 12) u76 76)⟩,⟨(R (R Z1074 u81 81) u117 117),(R u104 Z2051 104),(R (R Z3122 u123 123) u128 128),Z4129⟩⟩,⟨⟨Z275,(R u82 Z1329 82),Z2261,Z3591⟩,⟨Z554,Z1503,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3828⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),(R u104 Z2897 104),Z3958⟩,⟨Z1132,Z2080,(R u63 (R u62 Z3268 62) 63),Z1132⟩⟩,⟨⟨(R u15 Z317 15),Z1375,(R u125 Z2322 125),Z3641⟩,⟨(R u15 Z634 15),(R Z1552 u126 126),(R (R Z2645 u119 119) u123 123),Z3873⟩,⟨Z960,Z1880,(R u125 Z2956 125),Z4050⟩,⟨Z1187,(R Z2115 u97 97),Z3333,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1251,Z2179,Z3496⟩,⟨(R u1 Z421 1),Z1425,Z2362,Z3738⟩,⟨Z723,(R u98 Z1736 98),Z2693,Z3908⟩,⟨(R u53 Z1032 53),(R u104 Z1985 104),Z3091,Z4108⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1290 18),Z2226,Z3560⟩,⟨Z492,(R (R Z1471 u31 31) u61 61),Z2435,Z3787⟩,⟨(R u15 Z787 15),Z1780,(R u62 (R u53 Z2761 53) 62),(R (R Z3936 u12 12) u76 76)⟩,⟨(R u18 Z1083 18),(R u104 Z2055 104),(R (R u125 (R Z3175 u117 117) 125) u126 126),Z4137⟩⟩,⟨⟨Z287,Z1337,(R Z2275 u76 76),Z3596⟩,⟨(R (R Z561 u76 76) u79 79),(R u62 Z1510 62),Z2597,Z3833⟩,⟨Z924,(R u104 (R u98 Z1836 98) 104),Z2921,Z4025⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2089 u33 33),(R u63 Z3272 63),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z329,(R (R Z1390 u95 95) u123 123),Z2331,Z3651⟩,⟨Z652,Z1620,Z2653,Z3877⟩,⟨(R Z964 u81 81),(R (R Z1903 u97 97) u117 117),Z2968,Z4056⟩,⟨Z1191,(R u34 Z2126 34),Z3341,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1260 u17 17),(R Z2195 u59 59),Z3506⟩,⟨(R u65 Z434 65),Z1438,(R Z2376 u126 126),Z3749⟩,⟨(R u15 Z735 15),Z1751,(R Z2697 u114 114),Z3915⟩,⟨(R u53 Z1043 53),(R u104 Z2040 104),(R Z3096 u59 59),Z4114⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1303 18),Z2235,Z3575⟩,⟨(R (R Z511 u66 66) u76 76),(R u125 Z1482 125),(R Z2459 u40 40),Z3799⟩,⟨Z819,Z1791,Z2795,Z3945⟩,⟨(R u82 Z1107 82),(R u104 Z2059 104),(R u62 (R Z3199 u61 61) 62),Z4155⟩⟩,⟨⟨Z300,Z1349,Z2294,Z3617⟩,⟨(R u15 Z621 15),Z1527,(R (R Z2620 u55 55) u59 59),Z3849⟩,⟨Z936,Z1852,(R (R Z2935 u59 59) u61 61),Z4035⟩,⟨(R (R Z1176 u88 88) u95 95),Z2100,Z3318,(R (R Z1176 u88 88) u95 95)⟩⟩,⟨⟨Z336,Z1395,(R u62 Z2337 62),Z3684⟩,⟨Z664,(R Z1630 u31 31),Z2664,Z3883⟩,⟨(R u18 Z971 18),(R u104 (R u98 Z1932 98) 104),(R u62 Z2977 62),Z4063⟩,⟨Z1198,(R u98 Z2148 98),Z3452,Z1198⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1208,(R u98 Z2158 98),Z3465⟩,⟨Z353,Z1407,Z2344,Z3706⟩,⟨Z681,(R (R Z1655 u95 95) u128 128),Z2678,Z3896⟩,⟨(R u18 Z985 18),Z1958,Z3007,Z4073⟩⟩,⟨⟨(R u65 Z129 65),Z1273,Z2211,Z3540⟩,⟨(R u65 Z446 65),(R Z1446 u76 76),(R u63 (R u15 Z2392 15) 63),Z3762⟩,⟨(R (R u15 Z750 15) u31 31),Z1765,(R (R (R u53 Z2721 53) u55 55) u61 61),(R (R Z3924 u12 12) u76 76)⟩,⟨Z1063,(R u104 Z2045 104),(R (R Z3119 u123 123) u128 128),Z4122⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1323 82),Z2254,Z3582⟩,⟨(R u15 Z530 15),Z1500,(R (R Z2484 u111 111) u128 128),Z3823⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1799,(R Z2881 u55 55),Z3952⟩,⟨(R Z1126 u88 88),Z2070,(R u63 (R u62 Z3265 62) 63),(R Z1126 u88 88)⟩⟩,⟨⟨Z310,(R (R Z1367 u31 31) u59 59),(R u125 Z2308 125),Z3635⟩,⟨(R u15 Z631 15),Z1538,(R (R Z2641 u119 119) u123 123),Z3864⟩,⟨Z950,Z1867,Z2946,Z4044⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2111 u97 97),Z3325,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1242,Z2170,Z3491⟩,⟨(R u1 Z414 1),(R Z1420 u12 12),Z2356,Z3726⟩,⟨Z720,(R u34 Z1720 34),Z2682,Z3903⟩,⟨Z1023,(R (R Z1982 u40 40) u55 55),Z3071,Z4103⟩⟩,⟨⟨(R u1 Z205 1),(R Z1285 u81 81),(R (R Z2222 u111 111) u123 123),Z3547⟩,⟨(R u65 Z452 65),Z1464,(R u63 Z2399 63),Z3773⟩,⟨(R u15 Z781 15),(R Z1770 u33 33),Z2753,(R (R Z3930 u12 12) u76 76)⟩,⟨Z1076,(R u104 Z2052 104),(R u127 (R u125 Z3162 125) 127),Z4130⟩⟩,⟨⟨Z281,(R u82 Z1331 82),Z2266,Z3593⟩,⟨Z558,(R u62 Z1504 62),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3829⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u104 (R u98 Z1826 98) 104),(R (R (R Z2907 u88 88) u119 119) u128 128),Z3959⟩,⟨Z1135,Z2083,(R u63 Z3269 63),Z1135⟩⟩,⟨⟨(R u15 Z318 15),Z1381,(R Z2324 u111 111),Z3642⟩,⟨Z643,Z1606,(R (R Z2646 u119 119) u123 123),Z3874⟩,⟨Z961,Z1882,(R Z2962 u123 123),Z4053⟩,⟨Z1188,(R u34 Z2119 34),Z3335,Z1188⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1254,Z2185,Z3498⟩,⟨(R u1 Z423 1),Z1427,Z2364,Z3739⟩,⟨(R u15 Z725 15),(R u98 Z1739 98),(R Z2694 u114 114),Z3909⟩,⟨Z1037,(R u104 Z1991 104),(R Z3092 u59 59),Z4110⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1293 18),Z2228,Z3561⟩,⟨Z495,(R (R Z1473 u31 31) u61 61),Z2448,Z3789⟩,⟨Z791,Z1781,(R u62 (R u53 Z2762 53) 62),(R (R Z3937 u12 12) u76 76)⟩,⟨(R u18 Z1087 18),(R u104 Z2056 104),(R u62 Z3194 62),Z4138⟩⟩,⟨⟨Z293,Z1341,Z2276,Z3613⟩,⟨(R (R Z563 u76 76) u79 79),(R u62 Z1513 62),(R (R Z2615 u55 55) u59 59),Z3835⟩,⟨Z926,(R u104 (R u98 Z1837 98) 104),Z2922,Z4030⟩,⟨(R (R Z1154 u31 31) u55 55),Z2091,(R u63 Z3273 63),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z330,(R (R Z1392 u95 95) u123 123),(R u62 Z2332 62),Z3670⟩,⟨Z653,Z1623,Z2654,Z3880⟩,⟨(R Z966 u81 81),(R u34 Z1910 34),Z2969,Z4059⟩,⟨Z1192,(R u34 Z2128 34),Z3385,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1262,(R Z2196 u59 59),Z3517⟩,⟨(R u65 Z437 65),(R Z1441 u76 76),(R Z2380 u126 126),Z3756⟩,⟨(R (R u15 Z745 15) u31 31),Z1752,(R Z2699 u114 114),Z3916⟩,⟨(R Z1044 u17 17),(R u104 Z2041 104),Z3111,Z4115⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1306 18),Z2240,Z3577⟩,⟨Z512,(R u125 Z1491 125),(R Z2460 u40 40),Z3800⟩,⟨Z823,Z1792,(R (R (R Z2804 u114 114) u117 117) u126 126),Z3946⟩,⟨(R u82 Z1108 82),(R u104 Z2060 104),(R u62 (R Z3200 u61 61) 62),Z4156⟩⟩,⟨⟨(R u15 Z302 15),Z1355,(R Z2297 u61 61),Z3619⟩,⟨(R u15 Z622 15),Z1528,Z2623,Z3854⟩,⟨Z937,Z1854,(R (R Z2938 u59 59) u61 61),Z4038⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z2102,Z3319,(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z342,Z1398,(R u62 Z2339 62),Z3686⟩,⟨(R Z665 u79 79),(R Z1631 u31 31),Z2665,Z3884⟩,⟨(R u18 Z972 18),(R u104 (R u98 Z1942 98) 104),(R u62 Z2978 62),Z4067⟩,⟨Z1199,(R u98 Z2151 98),Z3460,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1235,(R u98 Z2160 98),Z3467⟩,⟨(R u104 Z388 104),Z1412,(R u62 Z2345 62),Z3719⟩,⟨Z694,(R (R (R Z1656 u88 88) u95 95) u128 128),Z2679,Z3900⟩,⟨(R u82 Z998 82),Z1969,(R (R Z3012 u114 114) u126 126),Z4075⟩⟩,⟨⟨(R u65 Z130 65),Z1274,(R (R Z2217 u111 111) u123 123),Z3543⟩,⟨(R u65 Z447 65),Z1447,(R u63 Z2394 63),Z3763⟩,⟨Z777,Z1766,(R (R (R u53 Z2722 53) u55 55) u61 61),(R (R Z3925 u12 12) u76 76)⟩,⟨(R (R Z1071 u81 81) u117 117),(R u104 Z2046 104),(R (R Z3120 u123 123) u128 128),Z4124⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1325 82),Z2255,Z3586⟩,⟨(R u15 Z531 15),Z1501,Z2488,Z3826⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),(R (R Z2883 u40 40) u55 55),Z3955⟩,⟨Z1129,Z2076,(R u63 (R u62 Z3266 62) 63),Z1129⟩⟩,⟨⟨(R u15 Z314 15),Z1369,(R u125 Z2310 125),Z3637⟩,⟨(R u15 Z632 15),Z1540,(R (R Z2642 u119 119) u123 123),Z3866⟩,⟨Z951,(R u53 Z1872 53),Z2948,Z4046⟩,⟨Z1184,(R Z2112 u97 97),Z3327,Z1184⟩⟩⟩,⟨⟨⟨Z88,Z1247,Z2172,Z3493⟩,⟨(R u1 Z417 1),Z1421,Z2357,Z3733⟩,⟨Z721,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2690,Z3906⟩,⟨Z1025,(R (R Z1983 u40 40) u55 55),Z3085,Z4104⟩⟩,⟨⟨(R u1 Z206 1),(R Z1286 u81 81),Z2223,Z3553⟩,⟨Z455,(R (R Z1469 u31 31) u61 61),(R u63 (R u15 Z2401 15) 63),Z3774⟩,⟨(R u15 Z785 15),Z1777,(R u62 (R u53 Z2755 53) 62),(R (R Z3931 u12 12) u76 76)⟩,⟨(R u18 Z1077 18),(R u104 Z2053 104),(R u127 (R u125 Z3163 125) 127),Z4131⟩⟩,⟨⟨Z282,(R u82 Z1332 82),(R Z2271 u76 76),Z3594⟩,⟨(R (R Z559 u76 76) u79 79),(R u62 Z1507 62),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3830⟩,⟨Z917,(R u98 Z1827 98),Z2912,Z4019⟩,⟨Z1141,(R Z2086 u33 33),(R u63 Z3270 63),Z1141⟩⟩,⟨⟨(R u15 Z320 15),(R Z1388 u95 95),Z2329,Z3644⟩,⟨Z650,Z1617,Z2647,Z3875⟩,⟨Z962,Z1893,Z2965,Z4054⟩,⟨Z1189,(R u34 Z2122 34),Z3337,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1256 u17 17),(R Z2191 u59 59),Z3500⟩,⟨(R u1 Z424 1),Z1429,Z2368,Z3745⟩,⟨(R u15 Z726 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2695 u114 114),Z3912⟩,⟨(R u53 Z1038 53),(R (R Z2010 u111 111) u119 119),(R Z3093 u59 59),Z4111⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1297 18),Z2229,Z3572⟩,⟨Z504,Z1478,(R Z2456 u40 40),Z3793⟩,⟨Z817,Z1789,(R u62 Z2767 62),(R (R Z3938 u12 12) u76 76)⟩,⟨(R u18 Z1089 18),(R u104 Z2057 104),(R u62 Z3195 62),Z4139⟩⟩,⟨⟨(R Z295 u66 66),Z1343,Z2281,Z3614⟩,⟨Z618,(R u62 Z1515 62),(R (R Z2616 u55 55) u59 59),Z3837⟩,⟨Z934,(R u104 (R u98 Z1838 98) 104),(R (R Z2933 u59 59) u61 61),Z4032⟩,⟨(R (R Z1155 u31 31) u55 55),Z2093,(R u63 Z3274 63),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z332,(R (R Z1393 u95 95) u123 123),Z2333,Z3680⟩,⟨Z654,(R Z1628 u31 31),Z2655,Z3881⟩,⟨(R Z967 u81 81),(R u34 Z1911 34),(R u62 Z2971 62),Z4061⟩,⟨Z1196,(R u34 Z2134 34),Z3427,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1264,Z2198,Z3524⟩,⟨(R u65 Z440 65),(R Z1443 u76 76),(R u63 Z2385 63),Z3758⟩,⟨(R (R u15 Z747 15) u31 31),Z1754,(R u53 Z2706 53),(R (R Z3918 u12 12) u76 76)⟩,⟨Z1051,(R u104 Z2042 104),Z3113,Z4118⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1316 82),(R Z2247 u12 12),Z3578⟩,⟨(R u15 Z524 15),(R u125 Z1492 125),(R u104 Z2472 104),Z3801⟩,⟨(R (R Z824 u76 76) u79 79),(R Z1794 u97 97),Z2859,Z3949⟩,⟨(R u82 Z1109 82),(R u104 Z2063 104),(R u62 (R Z3201 u61 61) 62),Z4162⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z1363 u31 31) u59 59),(R Z2299 u61 61),Z3620⟩,⟨Z624,Z1529,Z2624,Z3858⟩,⟨(R Z940 u17 17),(R u53 Z1855 53),(R u125 Z2943 125),Z4039⟩,⟨(R (R Z1178 u88 88) u119 119),Z2103,Z3321,(R (R Z1178 u88 88) u119 119)⟩⟩,⟨⟨Z345,Z1399,(R u62 Z2341 62),Z3688⟩,⟨Z671,Z1644,(R Z2670 u50 50),Z3885⟩,⟨(R u18 Z974 18),(R u104 (R u98 Z1943 98) 104),(R Z2989 u50 50),Z4068⟩,⟨Z1200,(R u98 Z2152 98),Z3462,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1236,(R u98 Z2161 98),Z3488⟩,⟨(R Z400 u88 88),(R Z1415 u12 12),(R u62 Z2348 62),Z3721⟩,⟨Z718,(R (R (R Z1657 u88 88) u95 95) u128 128),Z2680,Z3901⟩,⟨(R u82 Z1000 82),Z1971,(R (R Z3016 u114 114) u126 126),Z4076⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1277,(R (R Z2219 u111 111) u123 123),Z3545⟩,⟨(R u65 Z449 65),Z1453,(R u63 Z2396 63),Z3764⟩,⟨(R u15 Z779 15),(R Z1768 u33 33),(R (R (R u53 Z2724 53) u55 55) u61 61),(R (R Z3928 u12 12) u76 76)⟩,⟨(R (R Z1072 u81 81) u117 117),(R u104 Z2047 104),(R Z3121 u123 123),Z4127⟩⟩,⟨⟨Z244,(R u82 Z1328 82),Z2257,Z3589⟩,⟨(R Z536 u12 12),Z1502,(R u53 Z2499 53),Z3827⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),(R (R Z2884 u40 40) u55 55),Z3957⟩,⟨Z1130,Z2077,(R u63 (R u62 Z3267 62) 63),Z1130⟩⟩,⟨⟨(R u15 Z315 15),Z1370,(R u125 Z2319 125),Z3639⟩,⟨(R u15 Z633 15),(R Z1551 u126 126),(R Z2644 u123 123),Z3868⟩,⟨Z952,(R Z1874 u33 33),(R u125 Z2955 125),Z4048⟩,⟨Z1186,(R Z2114 u97 97),Z3328,Z1186⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1248,Z2174,Z3495⟩,⟨(R u1 Z420 1),Z1424,Z2359,Z3735⟩,⟨Z722,(R u98 Z1735 98),Z2691,Z3907⟩,⟨(R u53 Z1027 53),(R Z1984 u55 55),Z3087,Z4105⟩⟩,⟨⟨(R u1 Z207 1),Z1288,Z2224,Z3559⟩,⟨Z491,(R (R Z1470 u31 31) u61 61),(R u63 (R u15 Z2402 15) 63),Z3784⟩,⟨(R u15 Z786 15),Z1778,(R u53 Z2757 53),(R (R Z3934 u12 12) u76 76)⟩,⟨(R u18 Z1081 18),(R u104 Z2054 104),(R u127 (R u125 Z3166 125) 127),Z4135⟩⟩,⟨⟨Z283,(R u82 Z1334 82),(R Z2273 u76 76),Z3595⟩,⟨(R (R Z560 u76 76) u79 79),(R u62 Z1509 62),Z2594,Z3832⟩,⟨Z922,(R u98 Z1828 98),Z2920,Z4022⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2088 u33 33),(R u63 Z3271 63),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z323,(R (R Z1389 u95 95) u123 123),Z2330,Z3649⟩,⟨Z651,Z1618,Z2652,Z3876⟩,⟨Z963,(R (R Z1901 u97 97) u117 117),(R u62 Z2966 62),Z4055⟩,⟨Z1190,(R u34 Z2125 34),Z3339,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1259 u17 17),(R Z2193 u59 59),Z3505⟩,⟨(R u1 Z426 1),Z1433,Z2370,Z3747⟩,⟨(R u15 Z729 15),Z1746,(R Z2696 u114 114),Z3914⟩,⟨(R u53 Z1039 53),(R u104 Z2039 104),(R Z3094 u59 59),Z4112⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1299 18),Z2231,Z3574⟩,⟨(R (R Z509 u66 66) u76 76),(R u125 Z1480 125),Z2458,Z3794⟩,⟨Z818,Z1790,(R u62 Z2768 62),Z3944⟩,⟨(R u18 Z1094 18),(R u104 Z2058 104),(R u62 (R Z3198 u61 61) 62),Z4154⟩⟩,⟨⟨(R Z296 u66 66),Z1344,Z2285,Z3616⟩,⟨(R u15 Z620 15),(R u62 Z1516 62),(R (R Z2619 u55 55) u59 59),Z3840⟩,⟨Z935,(R u98 Z1839 98),(R (R Z2934 u59 59) u61 61),Z4034⟩,⟨Z1167,Z2094,Z3317,Z1167⟩⟩,⟨⟨Z333,Z1394,(R u62 Z2335 62),Z3682⟩,⟨Z663,(R Z1629 u31 31),Z2656,Z3882⟩,⟨Z970,(R u34 Z1922 34),(R u62 Z2972 62),Z4062⟩,⟨Z1197,(R u98 Z2145 98),Z3445,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1265,Z2200,Z3536⟩,⟨(R u65 Z441 65),(R Z1444 u76 76),(R u63 Z2388 63),Z3759⟩,⟨(R (R u15 Z748 15) u31 31),Z1763,(R u53 Z2710 53),(R (R Z3922 u12 12) u76 76)⟩,⟨Z1052,(R u104 Z2043 104),Z3117,Z4120⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1319 82),Z2250,Z3579⟩,⟨(R u15 Z525 15),(R u125 Z1493 125),(R u104 Z2476 104),Z3803⟩,⟨(R (R Z825 u76 76) u79 79),(R Z1795 u97 97),Z2872,Z3950⟩,⟨(R u82 Z1119 82),Z2064,(R u63 Z3235 63),Z4163⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1364 u31 31) u59 59),(R Z2300 u61 61),Z3632⟩,⟨Z628,Z1532,Z2630,Z3860⟩,⟨(R Z941 u17 17),(R u53 Z1860 53),(R u125 Z2944 125),Z4040⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z2106,Z3323,(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R Z347 u79 79),Z1401,Z2342,Z3697⟩,⟨Z674,(R (R Z1653 u88 88) u95 95),(R Z2671 u50 50),Z3886⟩,⟨(R u18 Z981 18),(R u104 (R u98 Z1944 98) 104),Z2994,Z4069⟩,⟨Z1202,(R u98 Z2154 98),Z3463,Z1202⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
