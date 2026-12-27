import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2568226 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 128655343566906) (lf 155655) (lf 155655)) (lf 32438747504683) (lf 8560262142083443769480) (lf 132507191877809)) (node (lf 1140973575) (lf 26941189333009) (lf 133605361344659) (lf 1958111)) (node (lf 47832446984199) (lf 4094074901) (lf 122610379350171) (lf 3473723)) (node (lf 990879889489035404) (lf 1414163272303001642) (lf 132506789159081) (lf 3252619))) (node (node (node (lf 11208302727) (lf 126458467762266) (lf 11208302727) (lf 11208302727)) (lf 102816082649227) (lf 7315497035) (lf 134706483716307)) (node (lf 95667109314694) (lf 132503030849705) (lf 16443416725) (lf 3514795)) (node (lf 10330573028832560988180) (lf 1396146674501730326) (lf 14832738461) (lf 3359055)) (node (lf 434221) (lf 35738221977629) (lf 131407546245291) (lf 95667175669776))) (node (node (node (lf 110511187435657) (lf 133057014022256) (lf 110511187435657) (lf 110511187435657)) (lf 11611234445) (lf 183623811153934) (lf 16712114419)) (node (lf 5570224147) (lf 1466419) (lf 118211661586583) (lf 3490079)) (node (lf 7969822190145161560200) (lf 66524816023607) (lf 1612345848116297798) (lf 3318163)) (node (lf 96218610196615) (lf 178126521466952) (lf 1639370194860736556) (lf 119856968712216))) (node (node (lf 11476787339) (lf 97318524510375) (lf 131955422724240) (lf 136905641238713)) (node (lf 117108525703317) (lf 102816485367955) (lf 119311441764505) (lf 3440943)) (node (lf 120409073885339) (lf 136901614297241) (lf 1071983720075411622) (lf 3178861)) (node (lf 7046766631) (lf 117661167575174) (lf 16040943791) (lf 105564793733166)))) (node (node (node (node (lf 1204363) (lf 119859653066816) (lf 1204363) (lf 1204363)) (lf 58827831894059) (lf 7181393995) (lf 1085498367919587536)) (node (lf 3154239499) (lf 62125695688721) (lf 1089990970819895442) (lf 8657969217)) (node (lf 100615582834823) (lf 12148170901) (lf 122610245066907) (lf 3350935)) (node (lf 19193348110) (lf 102816351084699) (lf 1080992019110232232) (lf 3539321))) (node (node (node (lf 13355835527) (lf 136354072559706) (lf 13355835527) (lf 13355835527)) (lf 837765199746654346) (lf 7315628109) (lf 134156727894226)) (node (lf 88520417992845) (lf 106114751766673) (lf 47834326425623) (lf 3457291)) (node (lf 119307280507029) (lf 101717107859607) (lf 1859683) (lf 3490127)) (node (lf 1482925) (lf 1441187618913452080) (lf 131407411962059) (lf 119856431841296))) (node (node (lf 900812294652502150) (lf 15906218125) (lf 7583965261) (lf 16443662517)) (node (lf 12013707411) (lf 63225878454323) (lf 999917878962176150) (lf 3227941)) (node (lf 3959660571) (lf 35737953443865) (lf 131407277777123) (lf 3342691)) (node (lf 127004935774343) (lf 14228750536) (lf 132507057873069) (lf 131951596797976))) (node (node (lf 13624500363) (lf 96218744414351) (lf 63228026200147) (lf 136905573990584)) (node (lf 1237015) (lf 133602945163411) (lf 136903762026649) (lf 3244337)) (node (lf 981870491076804746) (lf 106115288604825) (lf 66527500754985) (lf 3375473)) (node (lf 11879653543) (lf 7047028807) (lf 70926084186217) (lf 105565330604086)))) (node (node (node (node (lf 2617319431) (lf 131954281152576) (lf 2617319431) (lf 2617319431)) (lf 10994736874783114616842) (lf 120410282221707) (lf 1085497268139327664)) (node (lf 122887) (lf 62126769446953) (lf 14564368595) (lf 3227907)) (node (lf 118209782145159) (lf 1499191) (lf 999920078253801626) (lf 3506497)) (node (lf 106113677893785) (lf 12550750362) (lf 59930564976683) (lf 3359103))) (node (node (node (lf 7305658333200028598407) (lf 1982578) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417261) (lf 14832771277) (lf 1099011914909499570)) (node (lf 7674566190327676371080) (lf 132504104607913) (lf 1540278906820018198) (lf 3277077)) (node (lf 119307817394325) (lf 101167352135830) (lf 133606435250403) (lf 3473751)) (node (lf 56628003282983) (lf 1441222253865271344) (lf 1071986469458690250) (lf 131951059927056))) (node (node (lf 2885804043) (lf 26941189349391) (lf 7583965201) (lf 16443416757)) (node (lf 14161207443) (lf 63225610002451) (lf 1777753) (lf 3162407)) (node (lf 6107127827) (lf 106115288719541) (lf 131407143526567) (lf 3178857)) (node (lf 127005875298439) (lf 6912925767) (lf 16175177901) (lf 117658213859356))) (node (node (lf 86321394720907) (lf 1071953480082866342) (lf 63227757748243) (lf 16443613405)) (node (lf 5838675991) (lf 1089971177462849682) (lf 1117012018828214424) (lf 3391797)) (node (lf 121506840682651) (lf 7084382990303170461848) (lf 136905372803303) (lf 3391859)) (node (lf 12416589993) (lf 15638012103) (lf 13577380161132188991568) (lf 126456051843126)))) (node (node (node (node (lf 2617434119) (lf 1753174) (lf 2617434119) (lf 2617434119)) (lf 129204361732267) (lf 128656552321162) (lf 1666395641519816786)) (node (lf 96216999387271) (lf 97318524526737) (lf 16443449557) (lf 3326211)) (node (lf 963870386017198214) (lf 30239992635415) (lf 14832853205) (lf 3195205)) (node (lf 105563922071704) (lf 35738222026797) (lf 1630362445917274154) (lf 3473791))) (node (node (node (lf 84122371432583) (lf 136354877866086) (lf 84122371432583) (lf 84122371432583)) (lf 4094042157) (lf 15906480269) (lf 66528306159669)) (node (lf 7674638256168252833928) (lf 8855301943827497320616) (lf 122610110881943) (lf 3359007)) (node (lf 7969714099905612644488) (lf 35737953558581) (lf 1892455) (lf 3391835)) (node (lf 56628540137479) (lf 12953518240) (lf 1071985919098699946) (lf 100065759117336))) (node (node (lf 80396297311661228071944203) (lf 1360113478899417126) (lf 132505178546321) (lf 13872528070710125199416)) (node (lf 46732801122323) (lf 11289920815357093109778) (lf 66526426865689) (lf 3244331)) (node (lf 102814874558611) (lf 106115288719513) (lf 1071984270166999206) (lf 3441003)) (node (lf 1035927981128999046) (lf 118210990497927) (lf 16175194347) (lf 128653330300956))) (node (node (lf 918820095555379338) (lf 1450033) (lf 133605361361107) (lf 1933532)) (node (lf 47832446984211) (lf 4094074931) (lf 1558296054712582170) (lf 3473719)) (node (lf 8117288054694580748428) (lf 33539064487979) (lf 136904835915945) (lf 3539315)) (node (lf 15637881001) (lf 14027399305) (lf 13577380161131920359472) (lf 105565599039546))))) (node (node (node (node (node (lf 141838208024582) (lf 131953878499386) (lf 141838208024582) (lf 141838208024582)) (lf 58827026571307) (lf 1663051) (lf 132507057856721)) (node (lf 3154255887) (lf 62125695688745) (lf 1089990970954121427) (lf 1949918)) (node (lf 84023517546404981246148614) (lf 7852236853) (lf 121510733439179) (lf 3506491)) (node (lf 1812127759) (lf 1414163272303001626) (lf 136904835670185) (lf 3375481))) (node (node (node (lf 13355786375) (lf 128657491050586) (lf 13355786375) (lf 13355786375)) (lf 129205167055019) (lf 5167996941) (lf 134706483716275)) (node (lf 1187857) (lf 106114751783057) (lf 1761367) (lf 3547567)) (node (lf 10330573028832560988168) (lf 1396146124410372118) (lf 995415378645057692) (lf 3408207)) (node (lf 160532187676712) (lf 11658617006051033448476) (lf 130307900334283) (lf 100065222246416))) (node (node (node (lf 110512261177481) (lf 136355548954736) (lf 110512261177481) (lf 110512261177481)) (lf 15906218155) (lf 183623811121166) (lf 136905641320661)) (node (lf 3422773267) (lf 32439284441139) (lf 122609976533143) (lf 3522847)) (node (lf 1269787) (lf 66524279136281) (lf 1612345848116297766) (lf 3514795)) (node (lf 127005338443943) (lf 1679561) (lf 1639371844329504812) (lf 1245208))) (node (node (lf 13624270987) (lf 97318524510351) (lf 1728595) (lf 136905641107641)) (node (lf 954848893111279762) (lf 133603213615283) (lf 136903762043081) (lf 3457327)) (node (lf 120409073868947) (lf 106115288703129) (lf 1908841) (lf 3244397)) (node (lf 3825606697) (lf 126457260597382) (lf 16040911023) (lf 1425454)))) (node (node (node (node (lf 9799024774) (lf 1572928) (lf 9799024774) (lf 9799024774)) (lf 58827026554891) (lf 6107521035) (lf 1085498367919587504)) (node (lf 122891) (lf 35737416605713) (lf 5973385299) (lf 3162371)) (node (lf 118207768879239) (lf 16443154611) (lf 122610245001371) (lf 3375425)) (node (lf 19193315342) (lf 102816283967642) (lf 1117020816129196200) (lf 3187075))) (node (node (node (lf 11208417415) (lf 1884262) (lf 11208417415) (lf 11208417415)) (lf 1053937981860438154) (lf 14027432139) (lf 134156727894194)) (node (lf 114909770817679) (lf 132504104607917) (lf 1540279456911474758) (lf 3244301)) (node (lf 101715631349911) (lf 100617327796375) (lf 63229100089443) (lf 3539279)) (node (lf 12081004712) (lf 11806492703664571351088) (lf 131407411962027) (lf 1179664))) (node (node (lf 1138699) (lf 1062946280693907596) (lf 5436448785) (lf 16712114389)) (node (lf 14161191059) (lf 63225475784723) (lf 972895731106496662) (lf 3260709)) (node (lf 6107144219) (lf 66524816023593) (lf 128108608643271) (lf 3424615)) (node (lf 100617059360903) (lf 1630279) (lf 15906726093) (lf 136349643374616))) (node (node (lf 15944059559947) (lf 131403384971431) (lf 63227623530515) (lf 1121530463204868280)) (node (lf 1677910035) (lf 133603213598867) (lf 136903761928345) (lf 3162419)) (node (lf 981886983751221386) (lf 136902151184553) (lf 66528037642281) (lf 3457393)) (node (lf 12416524455) (lf 7047159881) (lf 62129722695729) (lf 117659958689846)))) (node (node (node (node (lf 1543626759) (lf 133053792796736) (lf 1543626759) (lf 1543626759)) (lf 10994736881380184383498) (lf 129206375243915) (lf 1990771)) (node (lf 3154239495) (lf 62126769446929) (lf 14832804051) (lf 3260675)) (node (lf 819738705199775878) (lf 31339772796967) (lf 990912328639266970) (lf 3522881)) (node (lf 106113677893777) (lf 102816283967642) (lf 58830516477995) (lf 3383707))) (node (node (node (lf 13745036271623) (lf 2031736) (lf 13745036271623) (lf 13745036271623)) (lf 3288703019) (lf 15906513101) (lf 133605831098546)) (node (lf 7674638247921714299016) (lf 132503030800529) (lf 122610110882003) (lf 3211543)) (node (lf 119309428007061) (lf 101167352037526) (lf 15705358563) (lf 3490135)) (node (lf 30239724199943) (lf 106115288670369) (lf 1071986469458690218) (lf 133050571571216))) (node (node (lf 5033287691) (lf 26941189316623) (lf 62127843418129) (lf 1117027414004367540)) (node (lf 12013756563) (lf 63225878437907) (lf 66526426882133) (lf 3211559)) (node (lf 3959644171) (lf 101717107974297) (lf 127008828350631) (lf 3309929)) (node (lf 819750800968704134) (lf 5839052807) (lf 132507057627309) (lf 119857237147676))) (node (node (lf 95117487743115) (lf 1071953480082866318) (lf 63228026183699) (lf 16376496348)) (node (lf 47832447000599) (lf 1089973376486105234) (lf 1794139) (lf 3359031)) (node (lf 121506572230797) (lf 9150418326558640242840) (lf 132506789404873) (lf 3424627)) (node (lf 11879653513) (lf 13490512009) (lf 13577380161132188991536) (lf 128655075131446)))) (node (node (node (node (lf 4764917767) (lf 126458199326806) (lf 4764917767) (lf 4764917767)) (lf 102815948431499) (lf 1679437) (lf 1666395641519816754)) (node (lf 79174434898054) (lf 132503030849709) (lf 14564368533) (lf 3350935)) (node (lf 963870385950048390) (lf 11437233557518980268054) (lf 14832853197) (lf 3227973)) (node (lf 105563922071696) (lf 35738222026781) (lf 1630361895557480490) (lf 3506559))) (node (node (node (lf 92919001325703) (lf 131957099724906) (lf 92919001325703) (lf 92919001325703)) (lf 7315267629) (lf 5436399631) (lf 66528305913909)) (node (lf 1812111379) (lf 8855234388183685070992) (lf 119311441649815) (lf 3408159)) (node (lf 7969822190145161576596) (lf 66524279136309) (lf 57731273482279) (lf 3473755)) (node (lf 10846928735012546469894) (lf 12953452704) (lf 1941613) (lf 102264782405656))) (node (node (lf 10403029131) (lf 1360113478899417102) (lf 131955422757064) (lf 13872528070710125068344)) (node (lf 10182981059645553156114) (lf 102816619602099) (lf 66526426767385) (lf 3309867)) (node (lf 120407060603027) (lf 136902151184567) (lf 8781695141208057757862) (lf 3457387)) (node (lf 1384489) (lf 127007083520135) (lf 16175194343) (lf 131951865233436))) (node (node (lf 918828891648401546) (lf 35737416622125) (lf 133605361377491) (lf 16376496348)) (node (lf 3691175943) (lf 4094107701) (lf 1558295504352788506) (lf 3506487)) (node (lf 990879889489084564) (lf 33539064487963) (lf 128108608430249) (lf 3277173)) (node (lf 15637749897) (lf 15638143177) (lf 132507192107241) (lf 119859250413626))))) (node (node (node (node (node (lf 1138823) (lf 133053390143546) (lf 1138823) (lf 1138823)) (lf 58827831877675) (lf 6107537483) (lf 132507057856689)) (node (lf 139279) (lf 35737416622097) (lf 981902380739747986) (lf 8658034801)) (node (lf 100615582834835) (lf 93091568025198314593337364) (lf 121510733439131) (lf 3522875)) (node (lf 157231907782670) (lf 1414163272302936090) (lf 1117024664621465800) (lf 3424633))) (node (node (node (lf 10134610055) (lf 131956025983066) (lf 10134610055) (lf 10134610055)) (lf 129204361715851) (lf 6241787981) (lf 134706483585203)) (node (lf 10035389090457605750796) (lf 132504104607919) (lf 48934106587159) (lf 3383707)) (node (lf 88520954929301) (lf 101717107957927) (lf 14967070935) (lf 3440975)) (node (lf 1417385) (lf 1581121) (lf 130307900334251) (lf 102264245534736))) (node (node (lf 900803498022609030) (lf 11879686285) (lf 183623408467982) (lf 136905641320629)) (node (lf 5570256915) (lf 63225610018867) (lf 999917878962176198) (lf 3178789)) (node (lf 1946378259) (lf 35737953542169) (lf 1612345848116068390) (lf 3162467)) (node (lf 100616656707719) (lf 1745097) (lf 16175177963) (lf 126454038577176))) (node (node (lf 11476885643) (lf 131403519221931) (lf 50033618231379) (lf 136905574121688)) (node (lf 954862087250813074) (lf 102816619585683) (lf 119311441666201) (lf 3506479)) (node (lf 120409073868939) (lf 136902151184565) (lf 66528037642343) (lf 3342701)) (node (lf 3288670217) (lf 1646665) (lf 1080995317913796782) (lf 131953073193006)))) (node (node (node (node (lf 1105927) (lf 126456722931776) (lf 1105927) (lf 1105927)) (lf 58827831861259) (lf 7181262859) (lf 1085498367919390896)) (node (lf 3154239499) (lf 62126769446957) (lf 7852433491) (lf 3187075)) (node (lf 118209782161559) (lf 16443187381) (lf 999920078253867210) (lf 3440961)) (node (lf 157231907782670) (lf 12550815914) (lf 1117024664621220008) (lf 3219847))) (node (node (node (lf 13355901063) (lf 1917034) (lf 13355901063) (lf 13355901063)) (lf 1053944578930204810) (lf 14832738507) (lf 134156727763122)) (node (lf 97317584773261) (lf 132503030833297) (lf 1540279456911474710) (lf 3457297)) (node (lf 119307817394327) (lf 828762948696850582) (lf 194620672491619) (lf 3342675)) (node (lf 1368103) (lf 1441222253865304120) (lf 131407411765419) (lf 126453501706256))) (node (node (lf 5033271307) (lf 1433647) (lf 7583965257) (lf 16712114357)) (node (lf 10403111059) (lf 32439284424723) (lf 999917878962077846) (lf 3309861)) (node (lf 50031738724379) (lf 66524816023577) (lf 128108608413863) (lf 3457383)) (node (lf 127005875364007) (lf 5839069255) (lf 15906726061) (lf 100066027552796))) (node (node (lf 24740957921293) (lf 131403384971407) (lf 63228026216531) (lf 136904768684216)) (node (lf 1677910023) (lf 837769598330101906) (lf 1117012018962530504) (lf 3277107)) (node (lf 1286173) (lf 136902151184537) (lf 13282160193960348811304) (lf 3482023)) (node (lf 11342766217) (lf 14027399367) (lf 70926084186193) (lf 119858981978166)))) (node (node (node (node (lf 2617368583) (lf 136352327729216) (lf 2617368583) (lf 2617368583)) (lf 102816082665643) (lf 129207314768011) (lf 64329148424243)) (node (lf 385039) (lf 91882494649641645356941328) (lf 16443416787) (lf 3285391)) (node (lf 963853893275631750) (lf 31339772796951) (lf 999919527894007962) (lf 3547567)) (node (lf 106113677861009) (lf 102816283967642) (lf 1630362445917470794) (lf 3408255))) (node (node (node (lf 40133852274697) (lf 128658296356966) (lf 40133852274697) (lf 40133852274697)) (lf 4094009387) (lf 15906611405) (lf 2007157)) (node (lf 7674638256168252850316) (lf 132504104607889) (lf 119311441748119) (lf 3490073)) (node (lf 119309428072601) (lf 100617260679318) (lf 16242229475) (lf 3539287)) (node (lf 56628540203047) (lf 106115221553312) (lf 1071986469458493610) (lf 136349106503696))) (node (node (lf 2885902347) (lf 25841409253391) (lf 62127843385361) (lf 2039929)) (node (lf 14161240211) (lf 11289668611578937106450) (lf 66526426882121) (lf 3309863)) (node (lf 6107127819) (lf 136901614297269) (lf 131407143297191) (lf 3342697)) (node (lf 1035927981531660455) (lf 6912794631) (lf 15906480301) (lf 1277980))) (node (node (lf 112710479093899) (lf 1071953480082833550) (lf 12470512453668838203410) (lf 1999084)) (node (lf 3691175955) (lf 1482805) (lf 1558296054712647754) (lf 3408183)) (node (lf 121506840682637) (lf 9150449853405299277976) (lf 132506789404841) (lf 3473779)) (node (lf 15637815465) (lf 14564335817) (lf 13577312604388730732592) (lf 131953610063926)))) (node (node (node (node (lf 4765048839) (lf 131955757547606) (lf 4765048839) (lf 4765048839)) (lf 129205167038635) (lf 5436448843) (lf 1666395641519685682)) (node (lf 95667176464522) (lf 106114751783081) (lf 16443482325) (lf 3449251)) (node (lf 1253401) (lf 1396146674501828646) (lf 14832853149) (lf 3293509)) (node (lf 105563922038928) (lf 33539064504349) (lf 131407546245347) (lf 3539327))) (node (node (node (lf 110512261111943) (lf 133056611369066) (lf 110512261111943) (lf 110512261111943)) (lf 7315365933) (lf 5033746447) (lf 1675403390463148084)) (node (lf 1812127763) (lf 8855301943827497320592) (lf 122609976631495) (lf 3440927)) (node (lf 7969822186296669536392) (lf 35737953558569) (lf 57731273252903) (lf 3490139)) (node (lf 10847144912192706764806) (lf 106115221553312) (lf 62129722712141) (lf 105563317338136))) (node (node (lf 11476770955) (lf 1360113478899384334) (lf 114912656949392) (lf 13872528070709319761976)) (node (lf 86321931657363) (lf 100617462112403) (lf 12691900403601361141784) (lf 3359023)) (node (lf 102814874558603) (lf 101717107875993) (lf 1044962122311188646) (lf 3506539)) (node (lf 3288670247) (lf 127008023044231) (lf 16175194287) (lf 133051376877596))) (node (node (lf 918828892453707914) (lf 62125695688749) (lf 120410953375891) (lf 16376496348)) (node (lf 5838659591) (lf 3825639445) (lf 122610379350227) (lf 3522871)) (node (lf 990879889489084556) (lf 33539064422427) (lf 136905372803273) (lf 3309941)) (node (lf 8560118009301034123400) (lf 14564270217) (lf 132507192107217) (lf 1523770))))) (node (node (node (node (node (lf 1204359) (lf 136351925076026) (lf 1204359) (lf 1204359)) (lf 32438747488267) (lf 7181279307) (lf 132507057660081)) (node (lf 3154255887) (lf 62126769446959) (lf 1089988771796639890) (lf 8658034753)) (node (lf 118207768879251) (lf 12416622771) (lf 121510733373595) (lf 3277117)) (node (lf 19193348118) (lf 1414162721943142426) (lf 1117024664621465768) (lf 3449251))) (node (node (node (lf 11208351879) (lf 133055537627226) (lf 11208351879) (lf 11208351879)) (lf 129205167022219) (lf 7315529805) (lf 133605898215603)) (node (lf 10035389090457605750792) (lf 132503030849681) (lf 48934106488855) (lf 3211529)) (node (lf 101715094462613) (lf 101717107957911) (lf 14967062742) (lf 3457359)) (node (lf 1482921) (lf 35738222010417) (lf 130307900137643) (lf 105562780467216))) (node (node (lf 900812294115631238) (lf 15906250925) (lf 1712209) (lf 16443662549)) (node (lf 10403094675) (lf 32439150206995) (lf 8191327264458147414166) (lf 3195173)) (node (lf 1946378251) (lf 66524816023605) (lf 1612345298024710182) (lf 3309923)) (node (lf 127005875314855) (lf 1745101) (lf 132507057873101) (lf 128653061865496))) (node (node (lf 13624369291) (lf 131403519221927) (lf 63227757764691) (lf 136905574121656)) (node (lf 954862087519248530) (lf 133603213631667) (lf 136903762043033) (lf 3522863)) (node (lf 837755303000948874) (lf 136901614280857) (lf 62129454243881) (lf 3285391)) (node (lf 7046832169) (lf 5436416071) (lf 1974385) (lf 102266795671606)))) (node (node (node (node (lf 1006706695) (lf 128655746220096) (lf 1006706695) (lf 1006706695)) (lf 10994520702001000833034) (lf 129207314784459) (lf 1085498367650955440)) (node (lf 3154239495) (lf 35737416572945) (lf 7852466261) (lf 3195139)) (node (lf 118209782145171) (lf 1098979476296319124) (lf 999920078253867162) (lf 3473729)) (node (lf 88521223381137) (lf 12550815898) (lf 1925227) (lf 3416479))) (node (node (node (lf 13356032135) (lf 1966192) (lf 13356032135) (lf 13356032135)) (lf 1053944579064422538) (lf 15906480331) (lf 1099011914909499570)) (node (lf 6493974569610265067656) (lf 106114751733905) (lf 1540279456911376406) (lf 3490065)) (node (lf 119307280507017) (lf 101167352135846) (lf 194621209395299) (lf 3424599)) (node (lf 30239724216359) (lf 1441222253865304112) (lf 129207851638955) (lf 128652524994576))) (node (node (lf 1812062219) (lf 26941189349415) (lf 5436416017) (lf 136905641074869)) (node (lf 12013723795) (lf 63225878470707) (lf 999917328870719638) (lf 3326245)) (node (lf 3959644179) (lf 66524279021593) (lf 131407143526599) (lf 3539303)) (node (lf 127005338427527) (lf 6912811079) (lf 16175177933) (lf 102265050841116))) (node (node (lf 9887797121271134789642) (lf 792729753094504590) (lf 50033618214931) (lf 1121530463204868280)) (node (lf 3691192343) (lf 1089973376620331187) (lf 977398781112287384) (lf 3309875)) (node (lf 10478164998020038606868) (lf 136901614182553) (lf 13282196226605859799080) (lf 3539313)) (node (lf 15637749927) (lf 14564270279) (lf 70926084186161) (lf 1490998)))) (node (node (node (node (lf 4764852231) (lf 119861129461846) (lf 4764852231) (lf 4764852231)) (lf 96218878664843) (lf 119860459298954) (lf 63228563054643)) (node (lf 96216999387275) (lf 106114751783085) (lf 14832836821) (lf 3293443)) (node (lf 963870386017198226) (lf 31339772698647) (lf 1810525) (lf 3178821)) (node (lf 88521156264080) (lf 35738222026805) (lf 1630362445917470762) (lf 3441023))) (node (node (node (lf 9740205152083120300038) (lf 131956831289446) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7315234859) (lf 14832738445) (lf 66528306159701)) (node (lf 7674638256168252850312) (lf 7084346957107568115856) (lf 122610110881991) (lf 3391773)) (node (lf 6789122479188201341064) (lf 1515577) (lf 16242262243) (lf 3211609)) (node (lf 56628003266567) (lf 12953518256) (lf 1062978719843958954) (lf 85772107743256))) (node (node (lf 5033385995) (lf 11142049619144025096206) (lf 132505178579089) (lf 13872528070710125199448)) (node (lf 14161436819) (lf 11289920813158069854226) (lf 66526426882073) (lf 3162411)) (node (lf 6107389979) (lf 106115288719529) (lf 1071984270166999238) (lf 3391851)) (node (lf 1035923583082487942) (lf 127008023060679) (lf 1080994218401956012) (lf 126454307012636))) (node (node (lf 95118293082253) (lf 1071952929991475342) (lf 133605092925651) (lf 1999068)) (node (lf 5838659603) (lf 3825639475) (lf 1558296054712647706) (lf 3424567)) (node (lf 720662262378037388) (lf 1531963) (lf 136904835915977) (lf 3506547)) (node (lf 12416524425) (lf 15638077641) (lf 13577380161132188794928) (lf 136351656640566)))) (node (node (node (node (lf 10134560903) (lf 1785946) (lf 10134560903) (lf 10134560903)) (lf 129204227498123) (lf 6241755211) (lf 1666395090623021106)) (node (lf 95667176464518) (lf 97318524493969) (lf 14832803989) (lf 3482023)) (node (lf 10330573011789929414664) (lf 1396146674501828630) (lf 14832803997) (lf 3342661)) (node (lf 864779649611399312) (lf 33539064438813) (lf 131407546245323) (lf 83572547584016))) (node (node (node (lf 92919001391241) (lf 136355146301546) (lf 92919001391241) (lf 92919001391241)) (lf 11879686315) (lf 183623811153990) (lf 1675405039931916340)) (node (lf 3422740499) (lf 8855301943827497287824) (lf 122609976631447) (lf 3473695)) (node (lf 7969822190145161576584) (lf 35737953558553) (lf 56631493189671) (lf 3539291)) (node (lf 100617059377319) (lf 106115221553312) (lf 62129722712109) (lf 117657945423896))) (node (node (lf 10403045515) (lf 1360112928808026126) (lf 131955422757008) (lf 136905641238745)) (node (lf 99516339658901) (lf 133602945179827) (lf 136903762043093) (lf 3408175)) (node (lf 120407060603019) (lf 136901614297257) (lf 1071984270166769830) (lf 3539307)) (node (lf 3825541159) (lf 126458200129735) (lf 16040943847) (lf 100067235512366))) (node (node (lf 1171471) (lf 35737416622121) (lf 133605092909203) (lf 3129472)) (node (lf 5838921751) (lf 7852204085) (lf 122610379350219) (lf 3391803)) (node (lf 990878240020267148) (lf 32439015923739) (lf 136905372803241) (lf 3342709)) (node (lf 1400875) (lf 15638012041) (lf 132507192107185) (lf 126456320278586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f8a422c47b0989 0x1f82423c7ab0512 0x1e9a3f0c2890526 0x1e863f087a1050e) (w 0x1ae23f0c3f50791 0x212e38588498f26 0x1d2c426c7870dc1 0x20ac2b28832909f)) (q (w 0x214e3c9870a90a3 0xe3a42ac157030d 0x1a8c3894857819a 0xec435087108e27) (w 0x50c1c748598d82 0x1e163c3878490b7 0x155a42ec1570ff9 0x13941e4485f8a62))) (q (q (w 0x218e3c986dc90c3 0x195a432c8490f05 0x55c3ff48678aca 0x1e4433f48699042) (w 0x1e4c3c1486b8d4a 0x21be3c9879090db 0x68c38e87410d99 0x1a7c3a648718782)) (q (w 0xcc243ac54710e7 0x21bc3c1487783d6 0x219c43cc67f10df 0x21f63c1865890f7) (w 0x1bca43fc8530db9 0xcdc198486d90da 0x220e0f7858c9103 0x1e44442c7930ed1)))) (q (q (q (w 0x222635186c2910f 0x1e740ab888b8312 0x1e043b1488d8cfe 0x223e0d185c10d92) (w 0x9da357c7430d5d 0x6d412c48918446 0x50c0ff83909127 0x1b7444ac18904b6)) (q (w 0xcca352c6a50d72 0xe4236ec1090396 0xb9c1c648978286 0x226e14383b09133) (w 0x1e7244ec79b0cfd 0x1b0c44fc67f0d46 0x1b8c3b686be8d87 0x151c0d683349143))) (q (q (w 0x229608584cc9147 0x96a453c1570311 0xbac00548a98412 0x1b143c586ea9157) (w 0xc72375c1a305ae 0x15ac2f948ad8682 0xfd426648af8506 0xf5c0eb48b187da)) (q (w 0xfb41f148b3805e 0x9cc03185b4916b 0x1a0c2aa84cc916f 0x22ee45081889173) (w 0x19d245ec30705d9 0x64440548bf8486 0x230e2e286089183 0x18b2462c4e70cd9))))) (q (q (q (q (w 0x17142d848c78c82 0x232e1b181aa9193 0x1c9a466c57d0cc9 0xac41de47278eda) (w 0x1ca63a18728919f 0x1a7437b48d18dca 0x234e35087028d3b 0x1aec37fc78f0dfd)) (q (w 0x234e469873c91ab 0x1bf23cbc7970cfd 0x91c1dd489f913e 0xda446548d78cf2) (w 0x138627088609197 0x974430c69f0dc5 0x1e4c37948d98e1e 0x1c623c9c70b0de7))) (q (q (w 0x1cde1e087370f1a 0xc8446dc6a10df5 0x1e1c39748dd8d82 0x12bc46fc6bd0e5f) (w 0x1ae644286b891c3 0x1e62471c69d0d79 0x1b8e33f86e30eda 0x1a8c37348e584ba)) (q (w 0x239e39787248dcf 0xeea474c21704e5 0x73419a48eb852e 0x23be28d83c891db) (w 0x19a2350c6a10d81 0xd0441948f189ce 0x23d63f788f39016 0x61247bc2970355)))) (q (q (q (w 0x1a54376418591c2 0xf0234ac6cb05b2 0x1a6c36748f98e2e 0x17c13b469b8346) (w 0x23ee32086688d9f 0xe3247bc29d11ed 0xe3247ec3b7047e 0x2a47fc38f00ca)) (q (w 0x240e3f189018442 0x16d2482c22304e1 0xa941db49078446 0x242e320862a9213) (w 0x1ce2486c5310b65 0x1904332490f8f1e 0x244e39386be9223 0x1a1441949158886))) (q (q (w 0x24662e7860c922f 0x246e40586871065 0x24760e185750abd 0x247e3f188f70775) (w 0xeea37bc84d0ded 0x24540c5484d8556 0x248e470818a9243 0x157a492c7870e49)) (q (w 0x9da493c1cd0bc6 0x214c3c84929839a 0x9da3c8c67f075e 0x15942a248538442) (w 0x216642c818a9257 0x1a0411086cf0721 0x24b6295882c8d9f 0x207a497c30901cd)))))) (q (q (q (q (q (w 0x62a498c7d50296 0x183a499c25d1142 0x7bc30748b5916a 0x182c1fb858a926b) (w 0x5243eb49378c1a 0x1d0c3cd49398ffe 0x62a360c6c10f37 0x245c417493b8d86)) (q (w 0x24fe16d838c927b 0x250608282e50661 0x250e1fa83fb0c1d 0xdca4a2c69f0ed5) (w 0xec24a3c1a50352 0x1e1c3b94949850a 0x25360b081969297 0x143c28a842d0831))) (q (q (w 0xade0f882b6929f 0x20820eac1eb03a9 0xe3a4a8c7ed036a 0x7c40d54953860e) (w 0x255e37b825e92ab 0x1b144acc78b0d15 0x82c4adc1a30006 0x1e3c3b8495d8406)) (q (w 0x2586104825e92bf 0xeba4b1c1ad0a8d 0xcb243fc25b10fe 0x1a2c00149658582) (w 0x21b432e468b8d1a 0x8fc116468d8642 0x259e3c786de90db 0x25a619f83410f95)))) (q (q (q (w 0x151a351c6a30e09 0x1a7c37c4705836a 0x19403385b892d7 0x18403185b892db) (w 0x25c61a083b092df 0x1c824b9c5c50b65 0x1a7c3874721910a 0x1c3e31a86728d3f)) (q (w 0x1daa442c49d0a45 0x1dae1d8869f8d3e 0x19da4bac2cf0ff9 0x146447749778c6a) (w 0x14524bcc50d11df 0x194a4bdc16308fa 0x1e4c18f497d8932 0x25fe18586768f27))) (q (q (w 0x1c3a3b8c9670ee1 0xe42387c6190b76 0x20c3d549818a0a 0x26163b6875a9307) (w 0xe0a3a6c96b0e99 0x8242cc496b859e 0x26263c78756930f 0x1254243498b8dea)) (q (w 0x263e1ab83b6931b 0x9d2303c6070bad 0x1e1c3ac4991853e 0x1dce30c85950ee6) (w 0x1d5a4c9c5730c11 0x6d418e475792ce 0x265624e867892cf 0x1ec24cbc64b0ced))))) (q (q (q (q (w 0x93414387e5050a 0x26661a188148fcb 0x1d2a4cdc47b0a29 0xbc26747878f0e) (w 0x125c1e4499d8056 0x18340fa858a933f 0xff41e449a18c12 0x1bdc12c49a38932)) (q (w 0x269616083348def 0xaf24d3c1a506e9 0x203a15ec2bf034a 0x165215fc80d0a56) (w 0x158c336470f8e1e 0x26ae18383709353 0x199433481f90b11 0x26be4c28598935b))) (q (q (w 0x75a4d8c86104b5 0xcd44d9c33103d6 0xc4ac8716936b 0x178429947178782) (w 0xb344ad49598bc6 0x7c41b949b78586 0x18aa4dcc3bb0772 0xb9c19a49bb8a52)) (q (w 0x26fe2b18666937b 0x19ca4e0c2e70729 0x1bdc19149c38932 0x10e02183c88def) (w 0xe3a4e2c3ef07c1 0x11ec26449c785ce 0x229627088a49393 0x19924e5c49d0c51)))) (q (q (q (w 0x19a24e6c58309c6 0x13224e7c66503f2 0x1e8a4e8c4cf07de 0x68a4e9c7df0106) (w 0x10dc05946958d2a 0x177c48644378862 0x1454216850e921b 0x275e078818693ab)) (q (w 0xcc24ecc2e70c65 0x1e3c35d49db85ba 0xe0c46a818893bb 0x19fc437865a93bf) (w 0x2786487879490df 0x1c5a4f1c67f09ea 0x157a202c4050816 0x18a24f2c3f707da))) (q (q (w 0x19c20c49e78a62 0x62a4f4c50f0a1a 0x194a4f5c31f11c6 0x187a4f6c30b0c4a) (w 0x182a4f7c59b06fe 0xfcc02449f18562 0x183a4f9c1f70046 0x6441dc49f58ae2)) (q (w 0x1ce64ee873893ef 0x27760ab84f910aa 0x119623784650e2d 0x13e2237c5630c1d) (w 0x1cea4fcc4090296 0xe323adc75b0eda 0x5240c349fb8616 0x19fc360818893fb))))))) (q (q (q (q (q (q (w 0x1dda4ffc0950d83 0x280639e86190e86 0x18aa501c5cb0b61 0x227c18f4a0585ce) (w 0x236e46d8732913f 0x1b0c0c34a07863e 0x282e042893a9413 0x62a506c8e3063d)) (q (w 0x61a507c4ad11be 0x15d42ac48e191c2 0x1e6c3994a11838e 0x21523cdc4af0cfe) (w 0x1e5433f4a138d86 0x28562d2838c8f2b 0x71450bc35d0665 0x1c7e38f83c09433))) (q (q (w 0x1cca50dc6030cc9 0x3fc3cd47338e86 0x287e11388aa943b 0xe1c510c6a30f39) (w 0x1c5437e4a238cfe 0x131401684c88dfb 0x289615883b68e2b 0x289e38a83e30989)) (q (w 0xcbc198802b03ad 0x28ae2e583c89453 0x19fa516c0ff030d 0x15942a04887910e) (w 0x28c60f88332945f 0xcc2519c357065d 0x7ac3364a3581a2 0x156251bc5790ab2)))) (q (q (q (w 0xb7c3154a39838e 0x1c6c1e04a3b8c8a 0x156401783e08e37 0x220c2b04a3d8aae) (w 0x15c433248838aae 0x29061ad8332947f 0x19ca521c6410c51 0x55c1c34a458c82)) (q (w 0x29261b08332948f 0x18b2525c1ef0b11 0x13e2526c64505be 0x190433a4a4f82ae) (w 0x1c7638e83c094a3 0x15042a381e10add 0x294e2ec868283c3 0x143239ec7430e79))) (q (q (w 0x59428a4a55892e 0x2886510867e94af 0x268252cc0ff063d 0x1a420b4a5b8bb2) (w 0xe0a52ec5b30b62 0x24943a54a219442 0x19fc4f084f68e97 0x27860fc83b6924b)) (q (w 0x19e252fc3d1087d 0x15c43044a61885a 0x2996042818894c7 0xcba533c33f0761) (w 0x622534c3310056 0x19a2535c085122a 0x3244974a6d86b6 0x266e292899a925f))))) (q (q (q (q (w 0x2862433c68510cd 0x1a144574a198212 0x1a5e34b8002915f 0xa34cc6990005) (w 0x1a44001468f8d1e 0xe34980028d23 0x68a02cc6a900b1 0x1b1c0d146938d8a)) (q (w 0x1b1636481a28d53 0x68a363c6cb0345 0x1bc418241a38d9a 0xf0638c83c0860b) (w 0x19fa364c79d0cfd 0x1e3c35b467f8f32 0xc163c783048d6f 0x162356c76d0d59))) (q (q (w 0x1d0c35a40598eda 0x1b2e3c587448d6b 0x1b5a366c78b0da1 0x1e3434746d18f16) (w 0x1aa63c686a88d1f 0x1a421e0c78d0781 0x1e0436246918f02 0x1b5e3c0871a8d8b)) (q (w 0x1b1a001c7670005 0x1d0434b46c78ece 0x1bc63a0871c8d2f 0x27b234cc7090d31) (w 0x10cc3034709892a 0x12c40c184448c0f 0x243c397872709f6 0x1c663ca87970cfe)))) (q (q (q (w 0x1c8a38dc40914bd 0xc9c45e471d921e 0x1d0e01483e28e83 0x18323a2c39b0759) (w 0x1941154767886a 0x1c06889b48edb 0x1e2e03281688f03 0x1c2a3c6c0d5071d)) (q (w 0x1a5c377478f90d6 0x1e7647384448f33 0x272a4dac5cf1341 0x125431949cb8926) (w 0x244c0c449ed8c56 0x1a0a537c44514bf 0x243c3ca4a718bb6 0x29d6068848494e7))) (q (q (w 0xec253bc0d70909 0x1a643964a798f1e 0x29ee1a586ea8e5b 0x26f419881c706e9) (w 0x297e52f844094fb 0x26ea53fc08508a2 0xb0444049bb8582 0x2a0619b83b69103)) (q (w 0x133a541c1e9065d 0x11cc2024a8588fe 0xd941b581aa950f 0x2a2e39384449513) (w 0x1332546c4950ced 0x9c0054a8f81d2 0x2a4e31a86189523 0x1d523a9c6f10ea5)))))) (q (q (q (q (q (w 0x257c30c4a958d32 0x2a662e28a5c952f 0x12ac2ca89850e61 0x11b420483d10a56) (w 0xf4404281848e63 0x2a6e3258672830b 0x2a7623184030a19 0x1a7e1d8869f0bf1)) (q (w 0xe3a3c0c0d70f01 0x2a860a18a9f8582 0xeea500ca0109e9 0x10b42d84aa384f2) (w 0x2a9e28b8678954b 0x19da554c5cf0cf1 0x10244f14aab8c8e 0x147c29083c893c7))) (q (q (w 0x1d92557c679155b 0x71c50b47658d36 0x270e24b89c2942f 0x133426280d10911) (w 0x176c2b985569563 0xc2c1c74ab387ae 0x2ade15a83ba956b 0x2ae61f883ed0c11)) (q (w 0x2aee30683f70c15 0x183a42fc5df10bd 0x173c1e44abd856a 0x2b0629885b0957f) (w 0xbfe32e82ff0c79 0x2b0e32384770c51 0xefa17fc2ff0cad 0x192431543bf856a)))) (q (q (q (w 0x10fa563c2df158b 0x1062212c425083e 0x103c2d84ac9885e 0x171433c4acb8b8e) (w 0x230e2ec88c2959b 0x1652567c3cb0999 0x131220fc429083e 0x177c341442987ae)) (q (w 0x2b4e46589f695a3 0x2b560e883db0ac1 0x2b5e2b083f10ab1 0x2b6633b8625071d) (w 0x297256dc161071d 0x2b062988ac1085a 0xf2256ec6230ce9 0x2ae42624adf87b2))) (q (q (w 0xfd41fd88c295c3 0x2b96160831e95c7 0x17642e28ae315c1 0x1924171862a95c3) (w 0x2ba6310867495cf 0x89c575c15d0721 0x2ba65748a5c95db 0x2bbe28880d5090d)) (q (w 0x1e32578c3d10955 0x8fc3b6478d81ae 0x8741c84af3871e 0xf141f68ab095eb) (w 0x2be6231861c95ef 0x35457dc4190a21 0x2bf64f484870012 0x84257fc2e7065d))))) (q (q (q (q (w 0xeda108c6c50db2 0xbc0e946d986b6 0x118c201870e9603 0x155a387c50f0a22) (w 0xbca580c5591602 0x2c0e19a8333060e 0x12c2582c3370761 0xf22583c47101ee)) (q (w 0x137c1e44b098afa 0xfbc51e4b0b89c6 0x1c4c5824b0d8aae 0x13ac27483c8960b) (w 0x125c21887e0961f 0x2bbe577850c8fc3 0x19b2588c5cd0cf1 0x15341994b1386da))) (q (q (w 0x2c56086866d099a 0x199a58bc5d50cf1 0x280a58cc64d06aa 0x193433b4a03881e) (w 0x2c762e586789637 0xbc258fc5250d05 0xe34590c39101a6 0x2c962ef85349647)) (q (w 0x2c9e34986d1041d 0x132a594c2e50669 0x19a419984950a9a 0x2cae1b0810d0cda) (w 0x132a596c3550cd1 0xb6c1c74b2f88c6 0x2cce1af866c9663 0x7c43364b358af2)))) (q (q (q (w 0x17142ec857f0c16 0x2ce601f813e966f 0x2a1a59dc64d0355 0xb44e24a8788d2) (w 0x2cfe25b8556967b 0x2cb25a0c46d15e1 0x28dc5804b2d8c8a 0x120624086329687)) (q (w 0x18425a2c8ef1489 0x16ec33a4b47855a 0x2d2e07781869693 0x2d3621a842f0a19) (w 0x2c2c5a6851b1489 0xf225a7c47b0a4a 0xb8c3164b518862 0x1dc0574b538c8a))) (q (q (w 0x2d5e2e8867496ab 0x29125acc5c50ce9 0x23bc5adc3c90b9e 0x29dc3154b5d88f2) (w 0xb9c5144a778c52 0x2d86002811296bf 0x199a5b1c1f50b11 0x192c4d64b658c6a)) (q (w 0x15c40eb4b67878a 0x192c1e44b698afe 0x2db62e6867496d7 0x2d0a5b7c2ad0c19) (w 0xf225a1c66d06c2 0x19c43324b71932e 0x23bc54d83c896e7 0x2dd6384867a9537)))))))) (q (q (q (q (q (q (q (w 0x1a6a5bbc3c50a45 0x62a5bcc28d0522 0x9e42f94b7b81fe 0x2df633383b70ac6) (w 0xee25bfc1930771 0x10b44cf4b8186b6 0x2e162b1855e9707 0xee41dd82a91195)) (q (w 0x11fc08784c8970f 0x2b8c4e183c89713 0xf1c2764b8b8b8a 0x3fc42a44ed8786) (w 0x27c62ba89f0971b 0x19725c7c7390319 0x1bc43be4b9190f2 0x2e562e28a509727))) (q (q (w 0x19e25cbc20d0b35 0xfec4414b99885e 0x1ccc3bb4b9b8aae 0x2e7e31a861c973b) (w 0x2e862bc836f0cd9 0x2e8e2bc835f0ccd 0x19da5d2c3c70bad 0x11b42564ba78c82)) (q (w 0x2eae455838e9753 0x283e078846d141d 0xcba469c8d30709 0x19343344bad8582) (w 0x2ec607789dc975f 0x19925d9c64d0ce9 0x29aa5dac6730fc2 0x3bc4f54bb787a2)))) (q (q (q (w 0x2eee32486769773 0x1d725dec6490ce9 0x1a8c1c24bbf8e52 0x2f0e24889e89783) (w 0x19d25e2c0d7090d 0x9e41db4bc7848e 0x2f2e0ff85969793 0x220a5e6c14d09ed)) (q (w 0x23d432c48838a62 0xac068800a979f 0x1a4c368821281a3 0x2f4611083908da3) (w 0x1fda5e9c1ff04b5 0x88c1ca4bd5869a 0x2f66151827497af 0x2f6e0a781530d31))) (q (q (w 0x2f7613d827f0d25 0x2f7e0a881550d2d 0x2f861cb83450759 0x68a48cc4571231) (w 0xe425f1c27b04fe 0x12443144be582c2 0x26413a4be78932 0x2fae111839097d3)) (q (w 0x9da5f6c29b04e5 0x1432436c27510da 0x248a5f7c51101aa 0xa9c13a492381e2) (w 0x2fce0e1855897e3 0x2d0253ac49114e9 0xe323cec3d10f3a 0x10bc20b4bf585c6))))) (q (q (q (q (w 0xbfa5fbc5b90b66 0xda41de42ff9726 0xd8c1dc4b93855e 0x2fee15483ba97f3) (w 0x19e25fec2eb071d 0x7bc0ec4bff848e 0xb8c322862a9803 0x30160e182709807)) (q (w 0x301e1c880d30719 0x1f0a604c14b0311 0xcfc47a8c0b89ce 0x303e477850e981b) (w 0x19aa608c1ad04b9 0x1b9c608466b8c6a 0x304e18582f09823 0x133260ac4330cf1))) (q (q (w 0x143a60bc4c501a2 0x1d342a34c19892e 0x69414d89368e9b 0x307660a83c89837) (w 0xf2260fc42b08b9 0xfbc6074c199832 0x2a610c4cf0992 0x124c5a84c23819e)) (q (w 0xbb2612c5150a22 0x309e31986290616 0x1324614c3ef07c5 0x11f623e8c2b899e) (w 0x18ca616c47b0c65 0x30be23d86290616 0x18ca618c23512b5 0x30be23d8c2f05da)))) (q (q (q (w 0xcca4eac9d51831 0x90c3054c19839a 0x67e152819e9867 0x155c2b081ef03a5) (w 0x30de104882c986b 0x20ba606cc0d0fdd 0x30dc3fe4c3990a2 0x30f628e87d49877)) (q (w 0x20ca61fc7570b31 0x6c44ad4c4190ce 0x10d42914c43836e 0x1862622c6770cea) (w 0xa243d24c478a56 0x3126167861c8f4b 0x962625c95f0c39 0xb3c18e4c4d8dce))) (q (q (w 0x31461858674989f 0xeda533c28714cd 0xfc42664c538556 0x16a452a4c5587f6) (w 0x13240148c288b53 0x13445674a55899e 0x16843848674959f 0x1582614c391071e)) (q (w 0x275262bc0270052 0x275626784c907ae 0x158262cc65f0ce5 0x124c2884c5b805a) (w 0x256a62eca57090e 0x2eb262fc201040e 0x9641c08bad835a 0x1582630c6e70d46)))))) (q (q (q (q (q (w 0x6d44154c638a6e 0x14645468c0e98cb 0x15c42ac4a8d878a 0x11be223846e98cf) (w 0x208a4d2c1ad1349 0x1b44ad4c698a56 0x14ac30d4c6b80d6 0x31be3208a0498db)) (q (w 0x19d2638c57d0c11 0x260433b4c738b96 0x31d627e86769303 0x19d44c085a10d06) (w 0xfec53b8667117a 0x35c63983c91616 0x2f9c320862b0c52 0x31ce5b681aa9303))) (q (q (w 0x260433489cf060e 0x16e24c0c6410c56 0x110a63bc5b3085e 0x11442fc4c7987a2) (w 0x31f604a893a98f7 0x1f8a63fcc650fdd 0x5243ed4c8192ce 0x5243ea47db9006)) (q (w 0x32160f886669907 0x321e2ec85c90b65 0x1b6a644c0ff13d5 0x1102107c20f0d2e) (w 0x1a044f4471d8e3a 0x9c402f8a909917 0xe446038a9184e6 0x1222647c215191b)))) (q (q (q (w 0x194a648c5050926 0x19e4649c675093a 0x325e10a81aa992b 0x32660e581090669) (w 0xf8264dc5dd04e1 0x14c42b04c9d95ae 0x32862988558993f 0x9c2651c0d50c59)) (q (w 0x2c42652c1f103d6 0x1582649c5cd1926 0x124c2424ca78796 0x26564ca86529953) (w 0x175a655c8bf0486 0x19d411584350bba 0x21b2656c8bf0cee 0x306a657c2770432))) (q (q (w 0x32c62e88c1b8bba 0x864659c5cd0b65 0x8541c84cb58bc2 0x15742ef8536996f) (w 0x17843414cb98abe 0x32f6183838c9977 0x162a65fc9590c55 0x178c3414cc198aa)) (q (w 0x33162ed89429987 0x30aa663c3070669 0x17143054cc98bc6 0x333623f8c2a9997) (w 0x13d41e58a8b0e75 0x333e0e583349517 0x157a668c5e117ed 0xbc41c74cd38bbe))))) (q (q (q (q (w 0x335e10d839099ab 0x19d266ac95319a9 0x176c2994cd98bfe 0x14ac3f84cdb8bb2) (w 0x337e11f839099bb 0x175a670c1f10775 0x19d41118ce3886a 0xc3465e8ce58cee)) (q (w 0x33461118cd099cf 0x16e2448c5e11121 0x88c6524ce98446 0x33b61b583bc99d7) (w 0x19da651cca317f9 0xc34671c67519c6 0x339e67383b899df 0x44a678c5051951))) (q (q (w 0x2fa2679c4c90e2a 0x2641374cf58382 0xfdc301845a99ef 0xac13a4cf98866) (w 0x33f63408cfb804a 0x33fe199832f1846 0x2d42680c8ef0a45 0x19e445f8b51893a)) (q (w 0x17845f64d038486 0x341e10c8c869a0b 0x199c33483fb1495 0x117c1e184609a13) (w 0x11861e3845c88bf 0xc2c4fd8065071d 0x90c12382709a17 0x1841164d0d8d02)))) (q (q (q (w 0x6946528d0f84ea 0x17ca688c1f103d6 0x34561438d138aca 0x148a4c9c5db1325) (w 0x2d4433c4d178862 0x176c3054b518cea 0x1ca42204d198ae2 0x19c0b34d1b913a)) (q (w 0x18442ed858a82cf 0xdac1db458b8c1a 0x1e544c485969a3b 0x19343394d1f8412) (w 0x348e20484f89a43 0x143a692c4590791 0x1d2c2a04d2782c2 0x2ac400383e28e97))) (q (q (w 0x8242cb4d298912 0xfec1f7885e9a57 0x275629289d49a5b 0x1cfa697c8d104b9) (w 0x17403e4d318dce 0xfcc05b80b30326 0xd6c1974d338786 0x14ac43a867e9a6b)) (q (w 0x1fdc26b87b890eb 0x34e61ad866c9a6f 0x20cc69dc4d70f85 0xa741ab83bc9a7b) (w 0x350606b82f29a7f 0x18ca6a1c30b0c4a 0x34f440c4d4588c6 0x3526185832e9a8f))))))) (q (q (q (q (q (q (w 0x24a26a5c3ff0165 0xfc451349298bc6 0xa5c1db4d4d898a 0x354603082709a9f) (w 0xccc19780cf05e5 0x22de11288b69aa7 0x1ea6a8cd5104e9 0x60433c805b0872)) (q (w 0x2e7430f4d5582f6 0x9d25cec46d1752 0x19b26abc1f503de 0xe3a6acc4c507e2) (w 0x19b46a342e185c2 0x70c0d54d5b89a2 0x8846114d5d8a66 0xee26afc38f0722))) (q (q (w 0xaac0d54d6186da 0xf226b2c2b11ac7 0xabc0d5464f8c9e 0x37c0a04d678552) (w 0x13ba6b4cb0f06ce 0x181a6b5c3c3078e 0x12d453a4607848e 0x29d606a8c90896b)) (q (w 0x2b2a422c5251089 0x17844834acb8bb2 0x298e2ed8a62920f 0x2e4a648c19117f1) (w 0x34ec40c4d6d832a 0x27c62ed89f09a77 0x24726b0c1911ac1 0x178c602491d8bb6)))) (q (q (q (w 0x341610c8d04980b 0x333a665c5d91995 0xfd457b4ccf8222 0x30361d28c0c95ef) (w 0x324a664c6811991 0x1a1468a4c938352 0x22de2f088b69a2b 0x339a6acc4e31ab1)) (q (w 0x17846454ce78352 0x21ee342887a9917 0x27a595c4df1655 0x46204ec09d000a) (w 0x328a04fc117000e 0x1a24533411785d6 0x299e2ef8ac08233 0x175a441c5df1105))) (q (q (w 0x251c1db4ac18486 0x35be0e58b029947 0x1a0a6b8c2a30775 0x14ac2a14d738bba) (w 0x35de1a883b69aeb 0x9c46a882430459 0x35ee6bb81aa9af3 0x9d26bec3d10a89)) (q (w 0x10ac20b4d7f835a 0x360e2318c2a9b03 0x3616179800703ad 0x24da6c3c3e30999) (w 0x36262ee81cd037e 0x18626c5c0250665 0x19043334d8d950e 0x36463208d089b1f))))) (q (q (q (q (w 0xccc684c1cd1a11 0x156456b858c9b27 0x16c403482288b1b 0x2040534d958b66) (w 0x365e31186728103 0x1eaa6ccc2a31015 0xb741974d9b88a2 0x199c185833085bb)) (q (w 0x367e14e81aa9b3b 0x206264ecc9d0ac1 0x2ea6418881f1752 0x13226d0c4090b35) (w 0x3340b44da3892a 0x369e06681129b4b 0x13ba6d4c171032d 0x1db41c74dab8972))) (q (q (w 0x36be0d4893f1b5b 0xcc26d8c2b1131d 0x191c68b4db3821a 0x17443054d178c1a) (w 0x1d6e3ad859a9b6b 0x2d5a6dbc5d10cf1 0xe326dcc5d1132a 0xc941c64dbb8486)) (q (w 0x36fe02f8dbd84de 0xeda6e0c2db0355 0x371649f8dc384c2 0x1c1a593c235164d) (w 0xa741db47078d8e 0x5a26e4c36b1b8f 0x372e603839100ce 0x32326e6c5650cb1)))) (q (q (q (w 0x18a26e7c2230bc2 0x11ec38a4dd188f6 0x51c0a286989ba7 0x37560b08510828b) (w 0xe2a52bc41514ad 0x26413b438b85b6 0x16d459285b69baf 0x37026ecc403164b)) (q (w 0xcc26edc2a9055e 0x37761738aff0056 0xac0e28dc10661 0x33be0d48cee9bbf) (w 0x37863848a750ced 0x132426783ef133d 0x87444c8c929bc7 0x379e30286749bcb))) (q (q (w 0x194a6f4c5050909 0x37ae6718c95174a 0x14cc4ac83dd0abd 0x37be2838dca9bdb) (w 0x37c632584970cd1 0x19b26c5c0271b15 0x9da6f9c3f707ea 0x5741c54df58396)) (q (w 0x37de172838c8717 0x25ba6fcc5e10b71 0x32526fdc8910bc2 0xedc6fecdeb048e) (w 0x380608783309bff 0x3702701c1cd065d 0x38161988333038e 0x3272703c2db1bd5)))))) (q (q (q (q (q (w 0x7a41db4e09838e 0x4b425c81149c17 0x7d40f48d390666 0xe3c36c83b91b82) (w 0x383622384429a73 0xd0c26b80f30d19 0x383e167831e8d1b 0x6ac1b882ab1b69)) (q (w 0x157c18681eb0652 0x12e4261866d147e 0x6aa6dac5710bb6 0x384e1aa8e1186be) (w 0x111270ac52507c1 0x266a70bc89d0e52 0x19a270cc06500d2 0x6fc1994e1b86e2))) (q (q (w 0x2144464e1d86ba 0x388610a8c069c3f 0x1f4a711cb510c19 0x6244538e258292) (w 0x82461f88a89c4f 0x19d43028666987f 0x1dc412c4e29876e 0x2cec71447718c36)) (q (w 0x28961db82ab144a 0x2cee30d894b0d79 0x207a337cb0f0cdd 0x55c7124e298812) (w 0x34ac4c5831c9c4b 0x10244ee498b836a 0x38b62e881aa9c57 0x38be512836506d6)))) (q (q (q (w 0x262e167852b1315 0x1d4a718c5db1601 0x79c2b78421091a 0x166c30f861b07d2) (w 0x262c12c85430a8e 0x21cc430852b0412 0x1bd44af86f9130a 0x1d4e0da82cf063a)) (q (w 0x28924c5c5d912e5 0x15c47184e339512 0x182c3308b569c6b 0x38bc71982ab144a) (w 0x38dc2ee87e29c6f 0x1efc5dc87ea9c6f 0x38e464487ee9c73 0xe3c04a8af70582))) (q (q (w 0x148c0c9817108ba 0x29441b6835b066e 0x1a04426864b1c6e 0x198430884310c16) (w 0x38cc1558a250cea 0x11644774e399c5e 0x1844426836d032e 0x38bc51286750cc2)) (q (w 0x38e428e8e330556 0x1ffc62183209c73 0xb3c16882c50d3a 0x38ee0c589eb0d7a) (w 0x1efe07f80ef0f7d 0x20f44028e2b104d 0x12c3f787bf1c76 0x5d4558824b045e))))) (q (q (q (q (w 0x65c04a83ed0a3a 0x934528823108ba 0x3402117c4310a2e 0xeec117819308b2) (w 0x184434085db0862 0x198c325860b1996 0xd6c19b86750cc2 0x38cc1558a2506da)) (q (w 0x19e471c8e371c5e 0x16c03d422f9c5e 0x9ca402c18102f6 0x20f60028027045a) (w 0x762512c14b0f9d 0x3c43f5483d907a 0x1f123dfc7bf0f72 0x27e23f5c1b501de))) (q (q (w 0x22844534d01921e 0x313a717c25b1c57 0x6d44994e33836a 0x96c46884409c6f) (w 0x16ec20185989c73 0x38f60418e2e9c77 0x20e2626cc4d0d91 0x38f271fc7f7036a)) (q (w 0x11ec6104e3d8412 0xfec4224c218a4a 0xfd44224e4187e2 0x3fc190484587da) (w 0x9640288c309c87 0x5245a54e4584ba 0xa1c3b58d149c8f 0x34560f482768ed7)))) (q (q (q (w 0x22b42a186351375 0x1e1434e87870cb2 0x32ce10e8cb29377 0xeba724c21d1131) (w 0xcfc1d64e4b850e 0x393e6ef83329c9b 0x2a728c2cd0645 0x246a729c1070216)) (q (w 0x395e44e8e558c9a 0x342c72cc8570015 0xc3419783310056 0x2544994e5b8616) (w 0x397e326893c9cbb 0x395c1db82791cb9 0x3a419781ad0fc6 0x395e186830b0662))) (q (q (w 0x3a4730c0950315 0x1a84186830b0662 0x227a72bc7e31cae 0x398e3f78e5511ea) (w 0x14a40ff89731059 0x218430d825b1152 0x1aec35f893d12be 0xedc13c818b1276)) (q (w 0x193441882cf1cc6 0xc3431a86810c92 0x25472b87ef0fc6 0x3bc3e149738fc6) (w 0x24ec3ea89f71cc7 0xe3c3fe80950292 0x1f8c18589ff0286 0x39961868e570fde))))))))) (q (q (q (q (q (q (q (q (w 0x27ec733c86117a5 0x25cc0c587fd0d7e 0xedc13c87e3012a 0x317c3fe4e69861a) (w 0x96c0d781ff071a 0x302435f886104ba 0x27dc29287d5103e 0x3fc07d87c31032)) (q (w 0x20c73480ef01ea 0x1fbc3f1830b05ea 0xad43d582791cae 0xc341db8e651cbe) (w 0x19641f5856c98bf 0x193441988f50cb6 0xa1c0da869b0eaa 0x96c12f81dd04f6))) (q (q (w 0x202c3f1863505ea 0x1e5c3c286c90dce 0x395c3f78c5f1caa 0xc8412983b087d7) (w 0x1b241f587130dfa 0x395c3f787e311ea 0x7fc62f8e551016 0x19344b987fd13f6)) (q (w 0x25ce3998ba88adb 0x397e29280ff1031 0x7fc1c688a70ff9 0x25444e83eb0d42) (w 0x317c72a87e30616 0x1fbc2b68e5f103e 0x11b462443eb9cae 0x312628e86768adb)))) (q (q (q (w 0x1e863f287a11021 0x29e215cc1f10571 0xc9413847e58682 0x86c44c4e57871a) (w 0x39a6173862c9ccb 0x39ae19f87930231 0x269a736c0cf0991 0x234c27c49a78352)) (q (w 0x39be0e68d0c91a7 0x22aa738c1c104e9 0x39ce6a882750132 0x6aa73acb790efd) (w 0x16e273bc299053e 0x4241994415882a 0x184c6a94e7983a2 0x96c00a81bc9cf7))) (q (q (w 0x1b3634986cd04b2 0x165a73ec22504e5 0x315c64e4e7f930a 0x3a0e0a9868a9d03) (w 0x1b22742c5710ccd 0xa4c63d4bc19782 0x18cc4f684849d0f 0x3a2e0f481d89d13)) (q (w 0x9d2746c2a50775 0x6441dd4e8f80fe 0x3a4e6878c049d23 0xe1446ac8d50319) (w 0x19141b286689d2b 0x3a6607d868a9d2f 0x332a74dc3071211 0x2aec5564e9d8aea))))) (q (q (q (q (w 0x5da74fc5d10cf2 0x37408d4ea1848a 0x3a9639c89f89d47 0x3002753cabb11dd) (w 0x13f43164c01804e 0x3aae6a3886e9d53 0x19b231fc48d0c7d 0xdbc2e7857f161e)) (q (w 0x3abe12186789d5b 0x5ea57cc63515f1 0x1e3c1d64eb181ba 0x3ad613c8a789d67) (w 0x2aea75bc2cf1441 0x3ae62be894316e6 0x344275dc30d0ced 0x3af60fc85dd1996))) (q (q (w 0x388a75fc6851b99 0x1b0c5324ec19576 0x151c1f4856e9d87 0x10d41e44ec58a86) (w 0x62a763c60d1286 0x60c1914317862e 0x53c7414ec984be 0x235646a83869d07)) (q (w 0x3a62765ce830d25 0x6bc4db4e9981ea 0x3b3610082070366 0x256a767c3650771) (w 0x18fc30f4ed1835e 0x1dfc296863f8c36 0x14b6349869b0d96 0x264a365c5311301)))) (q (q (q (w 0x2942769c5db13ca 0x3b562948d2b0b76 0x1a5a76bc8ef0ced 0x96276cc08f0112) (w 0x35c1764edb8402 0x17142ec860c9dbb 0x3b1e24b8ec69dbf 0x96a770c6390345)) (q (w 0x14c464e4ee39142 0x1b3610486cc9dcb 0x3b9e11f82470b69 0x183430785d31611) (w 0x2c2622b8d248ba7 0x8241c04d258ba6 0xacc15681aa9dd3 0x354467d8c229dd7))) (q (q (w 0x3bb60e68c19065e 0x19d275ec2a11d79 0x354467f4eef861a 0x3bc655d8b5099ff) (w 0x35e2779cacb1535 0x17345284ef5835a 0x363c1fd8b629def 0xfec5564b6391f6)) (q (w 0x3be647d8d8f174e 0x19342c483fb0cd1 0x19346714efb9632 0x7e451c4efd8352) (w 0x3bfe2988ac69473 0x18f2780c4591325 0x123e32c865d091e 0x183a31ec7650b85)))))) (q (q (q (q (q (w 0x1e4232ec57308b2 0x221c2fc4765850e 0x2abe7808aae910f 0xd842bb84eb0cd9) (w 0x1e544c4859a9e03 0x3c163aa8ec49e07 0xf3c2a04f078d36 0x3c2e04a88a69e13)) (q (w 0x293a240c2e90901 0x10244c34f0d8a2e 0x3c3e0df8d52930f 0x62c0d680e90665) (w 0x192c2cf8aee9e23 0x18e0318ee69e27 0xb62348c6910d55 0x8409e42d98f32))) (q (q (w 0x1e6614289708d57 0xccc0ff81ad04ad 0x62c0a180e90722 0x95e37388890312) (w 0x2baa4b8c1cb19fd 0xf2c2af4aeb8442 0x62c450825e9e2b 0x3c6612183909e2f)) (q (w 0x6b412982750fc5 0xb6278dc27900fe 0x121c28942d98186 0x88c04287ae9e3b) (w 0xec278fc0950fc6 0x3c8619e828f851e 0x283607f8a0d1459 0x1c121d1c7070745)))) (q (q (q (w 0xce4349470787a2 0x375e1118dd69e47 0x3c961e485830cd9 0x1f8a5cfcb9f0cd1) (w 0x95c3644f2798fa 0x3cae14280831e53 0x2dec5168f1f112d 0x3cb666f83b69e3f)) (q (w 0x1372685cd0b0355 0x12bc258848b0e6e 0x31e41e8844f0896 0x19a4098830e8897) (w 0x3cb40a18ec289bb 0x3cbe2bc855e8e6f 0x13ba798c171071d 0x19a4333849707f6))) (q (q (w 0x85414c82729e67 0x352e6f98d4a9e6b 0x2f564b48bd50f71 0x26664b489990f79) (w 0x3982643c21d190d 0x6fc13a4f3781e2 0x28c413a4f39853e 0xd9c3344f3b837e)) (q (w 0x172c03d4f3d8c9a 0x2406e822b02fe 0x2e9c33c82f10486 0x3cfe3208c4480f7) (w 0x2a7a0c5830791 0xf227a1ca6911fe 0x3d1e5568f459552 0x19a4336864b0afa))))) (q (q (q (q (w 0x23960da88e49e93 0x1aca7a5c1e91601 0x2522081c1030d1e 0x1c4c12b86b3866e) (w 0x95e04186c9050a 0x6aa7a6c9770c39 0x19d27a7c35d06a6 0x3d3c1984f519cb6)) (q (w 0x63c12b87aa9ea7 0x2f4c1c642578fc6 0x2c6c03d838e97a7 0x66c5f2851d02c2) (w 0x19dc280839080f7 0x3fc63e4f558486 0x6a41218b209eaf 0x241158c069643))) (q (q (w 0xf4443a4f5985e2 0x36b41c64f5b836a 0x19e4280838e9b5b 0x19047548a449ebb) (w 0x15fc159860a9d53 0x397c63e4f5f8d02 0x128c29387ef1ec3 0x3bc42e94f638fc6)) (q (w 0xe445ab823f0c96 0x149a2e9c6811e32 0x3ab47af4f658946 0x174c2808db69ebf) (w 0x3da627588ee9ecf 0x6ac7b5cb1b1e7a 0x1a244178f5f1ece 0x3d8c7b2807b1016)))) (q (q (q (w 0x1ed41a087a280f7 0xebc1d682851ec7 0x1a42d3822a9edb 0x19e43848f190a26) (w 0x14740b08677071e 0x16043074f6f97ca 0x19dc38485129ee3 0x17146dd822a9ee7)) (q (w 0x20bc7ae838d11fe 0x27ac42c82c1050e 0x1fbc47a809501fe 0x1ec48d8f651016) (w 0x169c564407b8fc6 0x263428985a780d2 0x58433b8ba70cf2 0x308a564cbe50a3a))) (q (q (w 0x4f46e081090436 0xf2433680410b06 0xe440738361161e 0x3d74280851b093a) (w 0x393a7bac6790cea 0x352a727c3610212 0x2dc4005866d1b16 0x91c2808165161e)) (q (w 0x250478c82490baa 0xa1c7944d4b86c2 0xb6c0d58f5f105e 0x2504727800b11fe) (w 0x352c7ba4e4f86c2 0xd844a08e4f0352 0x66c40580951a97 0x1ec1b089411592))))))) (q (q (q (q (q (q (w 0x393e3f184a30a4e 0x6ac6e0864d09b9 0x1a244178f5f1ece 0x2b240cd8e4f1016) (w 0xd844a084a30a4e 0x3c6464a44dd80f6 0x393e1c781ab05ce 0x2ca78cc35d06a6)) (q (w 0x116c00580391b16 0x91c44c8653078a 0x90c6db82490baa 0x19e433b89410352) (w 0x23bc22c80b29e53 0x14040b28f289eeb 0x3ca60d481a51c9e 0x37ac7b982b31ee9))) (q (q (w 0x89c034805d00c2 0x23fc0b282e70722 0x6ac01f8a190016 0xcc4092830e80c3) (w 0x3ca403082db07d6 0x3dbc0cd807b1282 0x20aa030cf6509ba 0x202c419882f0ed6)) (q (w 0x226419285370b1a 0x2c442dd82431b76 0x6ac28086791b6e 0xcdc48d86811c9e) (w 0x3d94030835d06a6 0x1863f1807b09ba 0x37aa03dc1a51c9d 0x16e2092c391044e)))) (q (q (q (w 0x372c17884dd8c46 0x16e6340838d180e 0x1172250c4a1125d 0x1dae55d860d0862) (w 0x972727c68b0ec1 0x1b9c4448949062e 0x132a18bc2850e26 0xc5c3644f2987c6)) (q (w 0x38b218bc7ab010e 0xadc3364e2d9d5a 0x15f42e98abb1d5b 0x38b433c8171155a) (w 0x3cf418b8689105e 0x202c3f1868109ce 0x18440c819b0fde 0x1e64352870a862f))) (q (q (w 0xa1418b891b1066 0x202c3f787ab010e 0x16e433a43178fc6 0x148a2dcc5cd043a) (w 0x192c352c60d08ae 0x36dc5ab85d1055a 0x3a9460447998d02 0x149449886c09d4b)) (q (w 0x3d7c3cc81aa9ecb 0x3cf47b28689105e 0x202c29284e7012a 0x19e23ccc18f1032) (w 0x1a92753c6811d4e 0x2d5c2e88db7093a 0x27fa352c2ad0d02 0x14943ea881f0296))))) (q (q (q (q (w 0x1e6448d88191ecb 0x1843f18317031e 0x38435581d6862f 0xccc0f784e71656) (w 0x1aae1b088c5021a 0x25040cd8ac90a4d 0x3d242c4479986c2 0x122426588b30a9a)) (q (w 0xb9c19981ef0d56 0x139c08688c50336 0x25043cc85251b66 0x2062355c31706c2) (w 0x1224265406180c2 0xe40eb8b2b0a9a 0xccc0f784a1027a 0x43446282e70cd2))) (q (q (w 0x1842928db309ce 0xd844a086ab031e 0x3044199454d862e 0x7fc0d6825e8d57) (w 0x246c12b83168f33 0x95e405819b0a9a 0xcca18bcf650fc5 0x1a041ae82b3126a)) (q (w 0x24d66e08f529167 0xc5a595c1a91b71 0x63c030854d1236 0xcdc336406184ae) (w 0xc5e7ab87ee84af 0x20b446183cb1c19 0x20ac45485710abe 0x6b40da88610e4e)))) (q (q (q (w 0x2dec14289330d7e 0x1fbc3d58e5f105e 0x2543fe83170d12 0x153640c86810a4e) (w 0x30460da8d2f18f1 0x1536030854d0fc5 0x3aa2697c3170fc5 0xe0c2e288310582)) (q (w 0x82437f882d12d6 0x5244fe8e950d76 0x397c41780950736 0x1ff434487ef0faa) (w 0x15340c785271a5e 0x153603088190fc6 0x1f8c40c891b062d 0x1aaa18bc80b0a9a))) (q (q (w 0x153649d86c901d2 0x1532355c2091445 0x5243604d2f812a 0x354a706c18f0faa) (w 0x8245e04e95838e 0x153438586b29d53 0x1f540c787ab10d6 0x1ace3c880950736)) (q (w 0x1acc1428e0d0f55 0x1843f187fd012a 0x2dbc0d546b3862e 0x38b25b7c6811c5a) (w 0x246c33b86791caa 0x19b27a4c51d1c1b 0xcbc534812d16d2 0x277a7abc3610662)))))) (q (q (q (q (q (w 0x3d243ea839b0292 0x1ff43f18527012a 0x20bc7ab82c100c2 0xc5c359891b0d12) (w 0x173c62c43179016 0x3b7c55d8c1e8d67 0x277e34085c50b6a 0x31660d683370665)) (q (w 0xec21bec37d04b5 0x20c262cc25d18b2 0xe0c36583970a5a 0x6d40d78ecd1056) (w 0x1954100882d0fde 0x3b340868a489d9b 0x43462c4a49835a 0x246c41987e50fde))) (q (q (w 0x2184385825d1492 0x38f471786ff12be 0xa1435d86bf1092 0x207c3d581571e16) (w 0x1843f180950ffa 0xeb2766c3170a4a 0x11027a4c347072e 0x16d45b78403088e)) (q (w 0x139c79e8e2d166e 0x1a24417891b0d02 0x7fc104882d113a 0x1a8437f8727070a) (w 0x3c2c1cd86bb0d7e 0x207c3ea8931012a 0x1f8c766818f0ffa 0x202c18b852500c2)))) (q (q (q (w 0xc5e2b8866c80c3 0x205e40b80ff0fd9 0x50c19987990721 0x2b223ccc18901d2) (w 0x6aa766c3611282 0x2c840d54f579b76 0x2ad43344b219eae 0x3d961718dac956b)) (q (w 0x13a647d84e91e7d 0x5a27b9cdc11451 0x24ba7bac005000e 0x24be09f81370936) (w 0x6aa7bbcdc1071d 0x844974f798616 0x24be0848a690666 0x5ae002800702d5))) (q (q (w 0x2c3c020864f0cd1 0x55c3f3464f9ad2 0x193c29086769ad3 0x19b2327c3670c9a) (w 0x3dee58783c90afa 0x6aa7bec57f0cd9 0x37c09b4f7f8b06 0x28a4195813e9f03)) (q (w 0x192c1e48f0107fe 0xd84587866d0cd2 0x3c062908b1687ff 0x3c0477c83ff1aa5) (w 0xffe1b081a9034a 0x19b43348f7f16d5 0x3dfe1b08b0f1e7a 0x19b447d81ef1aa5))))) (q (q (q (q (w 0x3e1606f8d549f07 0x363a7c3cf830355 0xcc419982f303de 0x2c03a81790252) (w 0xd847c381ab1432 0x7b409b40758a42 0x37408281ab0666 0x847c0407580ea)) (q (w 0x42450c83330356 0x57c0ad800a8253 0x1d61b0807482f3 0x5e403a864f1f09) (w 0xd841ff8f7f0252 0x75c6a940758a3a 0x174455d8d19168a 0x4a634081a9034a))) (q (q (w 0x3dfc0bcc51b1551 0x19da094c3610252 0x1b9c44a43ff9ef2 0x2312327c6c90d42) (w 0x1a92554c36f0afe 0x2ce2352c6811d3e 0x2afc5574b3986ba 0x97a557c6810cba)) (q (w 0xb9c7a946e38dc6 0xd4c16f8db2957f 0x37e06f813a9ea7 0x2543648b050a99) (w 0x153634089188277 0x24ec35086e70f31 0x1e6604a889d0d92 0x1afc160886117a5)))) (q (q (q (w 0x246607f8b7b13d6 0x112c2578f151055 0x182c3d584d103d2 0xdbc2bf8f5f0cda) (w 0x1c9c7168f670356 0x1afc7b5882f0e5e 0x31f45bd86890d7a 0x1fbc07f8527012a)) (q (w 0x20643f1811d0d02 0x3b346a5444b9066 0x2541b08f2b0f56 0x2d1478e4b058fc6) (w 0xf0c1e3851b0822 0x38b40058f7f02ca 0x2b24417892f1ece 0x149c58286891ed6))) (q (q (w 0x18422583611282 0xa1c3f244119066 0x3c643cc444b8d0e 0x1a843f781890286) (w 0x25463e889d1cbe 0x1a1c32a87e30a4e 0x255c19144118822 0x255e1f589948f33)) (q (w 0xea23b2c6890ec9 0x3ae41cd833704f2 0x146447787d51ef6 0x3834340851d0a36) (w 0x1a24424882f0e16 0x25463e8b7b1236 0x1a4a1d4c7ef01fe 0x3f40c48e831e92)))))))) (q (q (q (q (q (q (q (w 0x9ec13f86a10e26 0x4ec44e86c918fa 0x2b2604a891b1066 0x9e41c18bad04b9) (w 0x1afc09486ff10c2 0x1d940c4882f0d76 0x1f54497839b0292 0x254564807506c2)) (q (w 0x10443fe85270752 0x1d603087e31032 0x4a634085311c11 0x13821d4c64f1139) (w 0x14a4653441188ae 0x1a04714859b088a 0x14841b78f7a8c9f 0x174c33c81ab0a3e))) (q (q (w 0x30240c487d50286 0x2d42497ce2d0ffa 0x6d44158a6313ca 0x218412e8ac9835a) (w 0x3cf4716892f0d7e 0x246c34484e7105e 0x149440f86810752 0xea63f787fd012a)) (q (w 0x4e441580e1155d 0x6ac12f803f036a 0x2f8c35281ff05ea 0x1f540a18bdf0722) (w 0x3a407d8c090312 0x1b2463e86a10dce 0x1ff404a881f113a 0x1eac143882f04f2)))) (q (q (q (w 0x1a940d540e1850a 0x382497cf5f1e7a 0x1534270892f1236 0xa1c142882f0f56) (w 0x1843f783a904f2 0x3863f180750a4a 0x2da21d4c13b0fc5 0x20bc09f83330042)) (q (w 0x1a242738361118a 0xea4497c10d1236 0xea6030807501c2 0x43459c84111165) (w 0x104435289348823 0xa1c142882f0f56 0x38408683a904f2 0x1d429287e300c2))) (q (q (w 0x105c2da40e18ffa 0x1a04780821d0b9a 0x7ac2ac43a98a4a 0x30fa208c68103f2) (w 0x294441685bb1c52 0x81c76846a58d96 0x3d407d8399072e 0x6341d5825b04ba)) (q (w 0x1b2435087130dce 0xeae3f788f5113a 0x252c1048a4904b9 0x1e5c51186e70d46) (w 0x1a9441882cf0d92 0x254472882b0756 0x1fbc292881f02ae 0x2b24715825c8757))))) (q (q (q (q (w 0x139c79e882f1c5a 0x1a041d5891b0d12 0x1fbc04a8525103e 0x243c78686788757) (w 0x22ce53386788d4b 0x1841d5892f0275 0x18603a80e10fc6 0x4ee44e86a11e15)) (q (w 0x3d7c7168ef116dd 0x4ea1d5c6811e7a 0x149440f83ab1236 0xa1c417854d09c2) (w 0x18414287ab04f2 0x1863f1807501c2 0x2fda03ac6811d01 0x392455f40e18d02))) (q (q (w 0x13e454384f68757 0x24be1b78f7c8a9b 0x29261b386450cd1 0x2d42557c1b51af9) (w 0x332c76f85c507ee 0x2b2628e8678957f 0x2c16167846d0c3d 0x18a431580d71179)) (q (w 0x18a476e862a9673 0x297453085b096d3 0x255e4ab867496df 0x255a56ecadd0719) (w 0x1a045b748b39166 0x2eb63408cb296df 0x2f4e2d785a315b9 0x2fde1c682c10645)))) (q (q (q (w 0x2d0e3408b0d1685 0x202a61fca1f18ed 0x119c38b406180c2 0x35f627f86789a97) (w 0x291a706c6810b62 0x1d6c5274a478412 0x38345b7475b8412 0x27dc291867896df)) (q (w 0x16240d583c3048e 0x2d9c79e83b703ea 0x149c462822f09ce 0x8fc0d54e0d89e6) (w 0x255a716c1f51c57 0x38a429585950b76 0x383441688311056 0x18427987951312))) (q (q (w 0x3a060da8d749c1b 0x3ae66f582b10355 0x207c7ad85251031 0x20b43f788311056) (w 0x622706c7e31c1a 0x3b463508ecd9262 0x97449986e51cbe 0xedc6b08279012a)) (q (w 0x27e26b0c7ef036a 0x19dc487881f0a2e 0x24cc62f86df1cbe 0x1f5404a81ab04ba) (w 0x27dc13c82ab0562 0x6d46b0893d076e 0x383441687ef1056 0x32526b0c7e300c2)))))) (q (q (q (q (q (w 0x1a747194b219642 0x1fbc418882b0ffa 0x36e40d54e0d8f2e 0x2c84706893d1c67) (w 0xcdc1b6836906c6 0x2c863f180611ac2 0xedc13c80951151 0x358419b8e0e9ac3)) (q (w 0x232c6dc8dfc9ac3 0xeec1dc836d06c6 0xd8c7158b229b73 0x6441dd83b906d2) (w 0x27dc1b689569c1b 0x261c0a685bb0faa 0x207c72f8d609e1b 0x8241678a231e1a))) (q (q (w 0x1e5c34e80610ffa 0x1b2437387951312 0x20c43f787e3105a 0x1f5404a8c089ac3) (w 0x3c347b0881e9e1b 0x1b244448d611c1a 0x35863f180610fde 0x1102719cc911c65)) (q (w 0x26144c385ed012a 0x5341c387010e4e 0x23522f6c2090812 0x397c04a88d58292) (w 0x20bc3ea85ed103e 0x8241b6822f13ee 0x6b432745ed859e 0x2184393898504be)))) (q (q (q (w 0x13cc04a8a470e02 0x23543ea464f8412 0x6b42ac85751c66 0x207c72f80950f32) (w 0x1a042f6893d0c9e 0x1ff441882cf0412 0x1f8c030882d0fde 0x17b66b08b210a6e)) (q (w 0x193e204814b14fd 0x2d0c59185791c55 0x193c40f85251ed6 0xdb411783b7105e) (w 0x2c023ccce0d0faa 0x232c1db82b10c0a 0x1e6449e89570ba2 0x1a046dc81950f56))) (q (q (w 0x35842f6882d0a6e 0x201a2f6c0611642 0x1e663ff88031b9a 0xda41b1884d0355) (w 0x7a42ac48d58772 0x6a4671495783ea 0xaac7b28d649643 0x17443b58db69687)) (q (w 0x1a045a183b71196 0x13a47aa8ce28ed7 0x255a274c64114a2 0x36b467182bb0c46) (w 0x3d5c7ae49578d02 0x36e60ca83ba9ac3 0x20ea3b5cb430ed6 0x20d25a1c8030412))))) (q (q (q (q (w 0x16442b1853d0abe 0xf2c5a185f70bf2 0x96c0d684410886 0x1da4373872704ba) (w 0x1a0443586c90cfe 0x16465fc81aa8a7b 0x31ac4db840d00b1 0xe7416682810366)) (q (w 0xe1c12d825f0472 0x1afc37f8861070a 0x2540a481890d76 0x6440ca87d50f56) (w 0x24f429e40598412 0x366c6c78281810e 0xda415781f50f56 0x1641dd8279105e))) (q (q (w 0xa02166c82d0ffa 0x91c3d58d9b14a2 0x2fe416681ab0552 0x1ff402c83bb04f2) (w 0x16446a882f105a 0x17b43f180610ffa 0x346a02cc7ef105a 0xe4404385011c52)) (q (w 0xaa411f87ab1b36 0xdb4465893d11ae 0xeec46a882f0772 0x16441687e300c2) (w 0x255c49e87368503 0xcdc41583b709d2 0x149440c89191822 0x366c423864f103e)))) (q (q (q (w 0x20b42f6876b105e 0x6443ea80590fde 0xa040ca80950f56 0xee202cc7e300c2) (w 0x6a415d428186b2 0x6541df42cd834e 0x13a63d28802877f 0xaac6b282db1b59)) (q (w 0x335c69c453d876e 0x3d0c0848c2302ca 0x37f22f6c3591282 0x25047a185ed05ce) (w 0x22a22f6c359076e 0x1cde35f88611792 0x6443ea814914c9 0x21c39b83b90ed7))) (q (q (w 0xd641df87a58f56 0xefc29e87fc877f 0x20b403083590fc6 0x1e940ca8280877f) (w 0x20b403083590ffa 0x182140c7e300b2 0xaa42c8453d876e 0x19e22c8c1951726)) (q (w 0x6ac79682470a02 0x207c2f6833303d2 0x16443d582cd0c9e 0xa044fb87d50a7a) (w 0xd6441683bf105e 0x18202cc06100b2 0x239441b42818772 0x16d42dd85f70fea))))))) (q (q (q (q (q (q (w 0x100c1e581ff19a6 0x2514220844304b6 0x1b2433f87290dce 0x27921dfc681113a) (w 0x8a44c9800503a6 0x23bc32485b50a6a 0x19e433a81ab09fe 0x1a041db82b10556)) (q (w 0x3192114c5c516de 0xedc13c825d1166 0x1fbc11785c50452 0x14f62b185f48453) (w 0x16d441585bb19a6 0x7fc0d681b50796 0x96c12e8a6b0806 0x20bc4238d9b14fe))) (q (q (w 0x1afc4a288610452 0x1f543d5876b0292 0x65404a87ef0ffa 0x16434082810322) (w 0x340a114c0610fc6 0x6ac4ef8edf1576 0x171446a81950766 0x1641b183690d02)) (q (w 0x182140c0610452 0x1ae42fc45919b72 0x211c6cd88510ed6 0x14c43fe882f0f56) (w 0x17345b78675132a 0xda402c83bb0356 0xdb4140893d06c6 0x16462c880610452)))) (q (q (q (w 0x17b633a842d1109 0x142c0be45f591ae 0x161c1df46b989fe 0x20bc4598d9b03aa) (w 0x91c04a8279127a 0x9143408ee70d72 0xdb41b18d670576 0xda414080590fc6)) (q (w 0x8a403085910766 0x235c27f85f483ab 0xaec1238ee703aa 0xa042c883b31ace) (w 0x1a04114836906c6 0x2ada0eac06100b2 0x8744ef4229832a 0x8a611483b71196))) (q (q (w 0x171433a8c5f0355 0x8a415882818556 0x8a6030805903aa 0x874773850b1b95) (w 0xedc0ca82bb15ea 0x16434089f70772 0xefe11481d500c2 0x5845918bd301c1)) (q (w 0x232c57a821d1dce 0xd8c3408aed1d22 0x18402c81d5077e 0x16461b185b88b0f) (w 0x2bd42c885011621 0x1641df85871196 0x31ea1dfc1d500c2 0xf2c4a2855f10a2))))) (q (q (q (q (w 0x366c6048a6b0d7e 0x1f543d5881f1262 0x149c462893d105e 0x9e404a89f70d02) (w 0x137433b4587876e 0x2c8c1c685010a16 0x1afa26ec6810722 0x206478f84dd1cce)) (q (w 0x7a42c385250fde 0x2541db827903ea 0xefc0d383691ada 0x1843f181d50452) (w 0x19d20eac0590b1e 0x8a615585c51ef2 0x91c77385ed0cf1 0x149c6d982290576))) (q (q (w 0x6544fb80590d02 0x7541ac83b70772 0xa041db422980c2 0x18402c81d506b2) (w 0x91c6be8ee68503 0x8a414082bb077f 0x1a041dc83b7032a 0x1840ea835900b2)) (q (w 0x366c0a48bb68453 0x1eac40c87d51056 0x43409487fd105e 0xac40f483331aa6) (w 0xd6402c89f7076e 0x8a46b68a19034e 0xcca02cc06103aa 0xa061ac810d1c16)))) (q (q (q (w 0x149c00581650249 0x2bfc199812d1626 0xedc15881f503d2 0x1644a082810772) (w 0x8a40d381a51432 0x16603081d506b2 0x1860d4864919c5 0x4961c788ff02d1)) (q (w 0x28da0eacf330ced 0x354a114c681167e 0xa060e385791b1e 0x65a26ec5c513e1) (w 0x161e1dc83b7056a 0x3a9a2c8c3d1106d 0x64c5fd45b98ba2 0x17d678588248bdb))) (q (q (w 0x1ae64148157100d 0x9723d2c1710cf1 0xd545d748079e22 0x22ce68b8678910b) (w 0x233a01bc037023d 0x2f9c53b411f86ae 0x2f9c2c184ee919f 0x248a46acd8f11f6)) (q (w 0x20c507491987a2 0x17642e28d9492af 0x277e6ed8a28932b 0x349c1c78a8d1789) (w 0x30aa53bc1610a3a 0x29fe19984cf005e 0x2a361998555099d 0x2a55bc3b31d41)))))) (q (q (q (q (q (w 0x275259fc10f0222 0x34c581833501ae 0x3a524eacb03066a 0xb6c6d74b43834e) (w 0x2e4e6ed83b696df 0xaac30888b116a1 0x336c56381ab0ba2 0x1a0c2ed822f1982)) (q (w 0x5c42828f74976f 0x153c56184f0978b 0x2f4e26484cf07de 0x18a25e3cbc719c5) (w 0x2fee32088fb096a 0x132426783ef09e1 0x31ae2b28b9098bf 0x25f64be8da30ca5))) (q (q (w 0x1e041ab8ddd0015 0x16ac56389d90356 0xe3c03285e51c92 0x2a3c0c89905ce) (w 0x2f1633c83bb178a 0x25f64be8de30ced 0x37024efc2af13bd 0xedc198833303d2)) (q (w 0x340e1ab81aa9983 0x8fc12180d51789 0x399444c89d9071e 0x12ec4e24bc585ce) (w 0x91c15d44bb805a 0x1f3c0a587fa938b 0x276e08289da8f9f 0x345e5148d851aa5)))) (q (q (q (w 0xeda58ac4e71629 0x21543e94d1b978e 0x350c68d4d2793fa 0xd640868db3151a) (w 0x2a3634185db15a2 0x3dca68dc8bb04b5 0xedc53882b118a6 0x1f4c4c387d89a73)) (q (w 0x317c2d48be68fa7 0x1222d4c47b1ba6 0x2d605780b507f2 0x28421fcc24d0f41) (w 0x57466b47a18bb6 0x19762ed865c9423 0x3cea66bc6891d0d 0x1a044b84d858d02))) (q (q (w 0x8a62bc822892e3 0x36726d1c22f1655 0x33c42b4d9d86aa 0x226e344889a90af) (w 0x344a6d7c5e31dd9 0x1a0467f4d138d0a 0x1ee0d4807a99ff 0x34ca1d4ca110751)) (q (w 0xd7c7c14d3387da 0xa061af82809b73 0x375a6e9cdef0721 0x69c6dc4dd78bc2) (w 0xa060d382809b73 0x1f926e2c3511b89 0xab469247e58d0e 0x37be49f81aa9a4b))))) (q (q (q (q (w 0x2bea230c3c508c1 0x253c2438493078e 0x382e12181aa95f7 0x383633a830b1451) (w 0x35da719c63519c5 0x8fc1154e65859a 0x3a1e1a883b89ccf 0x3302748ca751bc5)) (q (w 0x16a46154e959a06 0x2edc59545a988f6 0x294c5b78e95034a 0xcc46a08a7e9d43) (w 0x17fc6284d419a06 0x35041a88d770662 0x314675086831b46 0x1e7640f8e290f39))) (q (q (w 0x2dbc6a0cdb10355 0x21c4544ea19656 0x3bb633f88611d4f 0x21c2fc872118f1) (w 0x2b446cd882b10a2 0x9344238eed105a 0x20c4034eed8f56 0x3c3612687ab108e)) (q (w 0x5243e188c10fa9 0x271c3fe4f1181e2 0x1f5450481430292 0x3a845b78dfe9e2b) (w 0x23043ea81490ffa 0x62407887c306b2 0x227435083a51276 0x37fe1268819012a)))) (q (q (q (w 0x382c1218eb9131d 0x207a4c7cc950722 0x1f0c0cb8a0f14ee 0x29de41888191a8e) (w 0x1dbc37388891129 0x325442885bb0be6 0x34e413c82cd105e 0x20c53b8359076e)) (q (w 0x31f244ac24d0f56 0x29de0ca87c301e2 0x20646ff8ad1112a 0x24ec7888188912b) (w 0x1eaa69cc89d0d42 0x1ff469c808314ee 0x22561d28819112a 0x29de4168ad11055))) (q (q (w 0x1f0c32d886513ad 0x23f419b83591a8e 0x32b40a1822b0c6a 0xb9c44c838f00ca) (w 0x3c5232dc8191066 0x6540c987c301e2 0x1ff469c80830f56 0x1a0c1d2824d0cb6)) (q (w 0x1f0a32dc819112a 0x219640c8d471246 0x366c3ea814914d5 0x21940ca88c10f56) (w 0x1e0404a83d10ffa 0x294c5688a77105e 0x93440c865b0b1e 0x196e44a8683074a)))))))))) (q (q (q (q (q (q (w 0x227443086a11e19 0x8bc417835b0cfe 0x376c1c748658cb6 0x50c0a487fd076e) (w 0x3c450487d506b6 0x21940ca81930f86 0x27f232dc8190cb6 0x574005486581e2)) (q (w 0xee244ac391180e 0x382c6f748fd8cb6 0x29ae64a8dfd0b9a 0x21842b585650d99) (w 0x19fc5c8882d0c72 0x351c1188c931d56 0x20c441787fd0356 0xeec13c8a6b1066))) (q (q (w 0x23f419b835706b2 0x15ae32d8e870622 0x1b36426811f0355 0x2e0432d8e870ad6) (w 0x114463c456b8cb6 0x34ec4288b9091fb 0x196c1ab83b89bff 0x226471583ba9d43)) (q (w 0xaa47764eab9d0e 0x206441787fd0356 0xeec7508eab1d0e 0x20822b5c56b0cb6) (w 0x15aa750c7d7029a 0x15ae32d8e870d9a 0x20c4416879d1055 0x1784482465b9032)))) (q (q (q (w 0xb9400546cd837e 0x2c04c81968f3b 0x36f41c8816502c2 0x163275cc2151c42) (w 0x37ba776c1cd0bc6 0x17842d94def8446 0x115622a86f09e1b 0x345a378c3cb151d)) (q (w 0x21c2547cd5303d2 0x3182438c5bd0362 0x114c22a4c618412 0xb3454744538346) (w 0x3c3e0d38f0e88ab 0x2d0a788c14314c9 0x10a41e44b4386ae 0xd5c14e8dae8853))) (q (q (w 0x3c66610881e9e2b 0x1bac36980010379 0xbe40ee80018d52 0x291c1c2825f0472) (w 0x1bfc43082091152 0x1bae0ab86bb0d7e 0x1f8a78ec3571e1d 0x37844be4f1f8ad6)) (q (w 0x1754705838d064e 0x32546fe81a5076e 0x25f65b7898f1bd6 0x277c0cb8aed0015) (w 0x33040868111021e 0x3c7c4be8c930766 0xedc6bb8d0293bf 0x25f464989df1e57))))) (q (q (q (q (w 0xd5c53549df9e3e 0x277c1dd8e870772 0x29ae5e2822a93bf 0x277e4ef87810d05) (w 0x1944283842d0a45 0x17140b886750b62 0xe3c5b78acd0bb2 0x2cac0d58dc11d0e)) (q (w 0x29aa79dcdb10a6a 0x2264299838f00ca 0x277c79d8a5305ce 0x37f4132893e93bf) (w 0x29ae0a18a08927f 0xecc6e2832d01d2 0xa5c6e08dfd071e 0x196a196c9df053a))) (q (q (w 0x36f403f8d471d72 0xd5c64a81ab1c16 0xcb41db8d7706b2 0xa74366432d93be) (w 0x295232dcc931bde 0xe346de83271bc2 0xd5c64a898f1c16 0x1a0c49f83b71aee)) (q (w 0x3a1c6fe493f8cb6 0x196c49f832d0776 0x32c46bd432d93be 0x6aa32dcdb1054a) (w 0x2b1413582151466 0x1a0c17388990a66 0x277c32d832d1976 0xb040a486aa865b)))) (q (q (q (w 0x28a43ea87fd105a 0x2a3c22a81a716fe 0x260a22ac7e30766 0x6ac41688a90552) (w 0x196e37382790ffa 0x3a1c54783570d92 0x115619687e308aa 0x34ac2a1863910e1)) (q (w 0x14ac32c84d909b6 0x20b4118885118d6 0x20c441588330f86 0x26243fe81ab105e) (w 0x1e5c3c387850f2a 0x35dc19b835906ae 0x115419687e3076e 0x20b44288d7488ab))) (q (q (w 0x21c641788311056 0x1f8c13c83b31a5d 0x24fe22a8c931e56 0x24fc7438d030771) (w 0x288a22ac4551926 0x16fc16086931d06 0x1964689832f05f6 0x25140d681b1036e)) (q (w 0x19fc6308c4d0f0a 0x214410486c90f2e 0x20bc4158833105a 0x2a0c51441b18ffa) (w 0x2f1c31a81b0927f 0xcb43f183b704f2 0x263e1608a468363 0x18d46e8862b103e)))))) (q (q (w 0x1e5c35187850cb2 0x20cc41688510d92 0xcdc29987fd105e 0xcb43f1856b0362) (w 0x9e469741b188aa 0x16a24efc7e3076e 0x3c2c0c5881f01d2 0x18d432c87891112)) (q (w 0x6ac428809516da 0xd5c3fe882f1066 0x277c19b835106b2 0xcb43f1856b0362) (w 0xd8c4550d06 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(27,46528334626506628647457288874960748550),(33,954875282531164297),(44,14966702233),(48,133606770819253),(49,8781708622316568699019),(58,8523413698179507732623),(61,1116995524207419546),(64,10035389090457605701639),(78,11678122127),(79,117659959230615),(90,435805674616520401644369838214),(104,116009685147786),(111,65288783476248604570755222),(112,8670987650769452613770),(129,25993897478173524536410118),(139,134156727574675),(140,11806425149669825175577),(143,1085473625350676640),(146,981887535050621074),(148,601709892007997355495731306630),(157,70374851567663),(162,224852074258438),(179,914332989407846546),(181,119859250946183),(188,16175030477),(194,3800425643781877055505),(207,72844311567401956903420048),(209,222104838832168),(216,614090803521227673239272407168),(234,1121530461996646552),(240,891425031574052344718489616454),(263,17531121683048928624328710),(264,32038452888361113923944458),(276,9187519004481060266153),(279,16712081601),(299,136904768684089),(320,1121523313292009641),(327,11806492703664302792721),(347,7084382987553988771984),(348,8855301948225745174700),(350,1080969475564880016),(351,8634112159971199967296),(358,1080963428250927248),(364,34456525915544701768908806),(366,828762948898177171),(368,102816485163155),(383,7626502960197297506168624367894600),(386,126034796609696959604080660),(395,1121528813870317752),(406,74961887318286147924713600),(446,91276150149420264703877134),(453,6899906541816393212043),(465,2250764014361208225820),(468,8670974135570443640989),(469,8966176068551893524630),(479,8781708647608423424173),(480,216059672625224),(501,134705141162158),(508,1080969473349263407),(511,120958292951208),(514,3357685765020355543046),(520,1040455773703315625),(522,8781708649257690808459),(527,1630361895557636173),(530,183624683593798),(532,69823657410009293121011916),(539,8154384215269987958920),(549,544997681681326127),(553,34155253821937817462571025),(559,16107839632),(560,14295900304),(562,27506272503542194532073478),(567,1085498363892015185),(574,69521425968616430548181126),(576,1094498968963309715),(583,931043344366741608341088698420),(592,134702188167317),(602,119861331779735),(605,14564253847),(622,1085496718316282025),(624,119311441690777),(628,8855274904080005603375),(630,136354006221005),(662,7504788693721075031186426613301288),(670,13577853039093062697008),(678,104576326562183575138156550),(693,74961592134352171284037679),(694,111829918476942290041921591),(707,1085473625417679000),(709,74962293209714411527602344),(710,74962256325246109491724454),(712,1080990361923018823),(723,15906463915),(732,1085490120441069741),(745,9187564038825650266266),(758,106114483200145),(762,10552618593926716547119),(771,130307833077937),(798,4132561606655254822952),(799,112443752355270242096021554),(807,508965587872096273),(813,1072126803302867754819865870383),(814,1085494517279621265),(821,1121523865061097589),(823,9187577554573475643545),(831,3473536),(837,213856219643910),(838,38690090808156164995727385),(839,216055242899462),(840,147885521977350),(841,213308745809960),(842,34456525915544702910005266),(843,222652312666118),(844,224851335921670),(845,224853617901608),(846,3449143),(847,38689795660247138023440432),(848,3514655),(849,3547451),(850,1878130793093087291),(852,216057524879400),(853,4722848400468722704410),(854,3481873),(855,3514641),(857,9187564044325423358157),(858,3514649),(859,3416349),(860,1117012566838542363),(864,8590147598),(865,2351232),(866,218256548134952),(867,220455571390504),(868,3539072),(869,1121529913650503862),(870,8670811988390934077609),(871,1004405532986228875),(872,32038674276311596202786826),(875,218258695880776),(876,136902151168176),(878,828762948495417479),(881,576486593645559822),(883,3547439),(885,5821333838919515698717910599327758),(888,999917878961037335),(889,3383607),(891,16624574910307145563291670),(894,3547447),(895,3416379),(898,13208332681418425950255),(899,13208332681419566800943),(900,136355885244595),(903,7505387889043061214556849848541282),(905,3547457),(906,999917878962176135),(907,3099395317538511470598),(908,4722776358269995270214),(909,12322906983029065572432),(910,190770636734478),(911,224306009833544),(912,3023183),(915,3481935),(916,3514703),(918,186368428949510),(919,3449175),(920,34760602292582301121052759),(921,3514711),(923,86747548829283254440157198),(924,2842911),(926,3514715),(928,837771247530205330),(929,126457260597391),(930,11806492703664504242205),(933,1508763056686776390),(934,1400676115538296870),(937,2434173912501107104681488659439663),(939,2973999),(941,32342381650910975959195695),(946,62126769537071),(947,8892402621749313249456),(949,10552406893410900205585),(950,1053937981860438171),(952,287236849347309189185243791398),(953,35063092006408789468790858),(960,601711403460451292614340567214),(962,3449209),(963,3449191),(965,981878737481195666),(966,14161502355),(967,2629760),(968,70373106745392),(969,1445686270402904086),(970,3408000),(971,3440768),(972,7626800101776549144912080545464376),(973,576509136654090262),(974,842273747645841542),(976,1085494518957400233),(978,129753177890971),(991,117659959230487),(999,981886983817609243),(1001,896339318646545811890508259356),(1005,1080966175620202523),(1008,14832836817),(1010,66524816007216),(1013,8486186851289478258711),(1026,66498447125093785481150608),(1027,91284451747277604525563918),(1035,981902378725490711),(1054,39549279527957141547062042993867686055),(1058,1094495120404390089),(1059,95667176218673),(1060,3383583),(1061,2629919),(1062,132504104575136),(1063,2941231),(1064,136354877808745),(1065,8781492448434473517195),(1066,157236270161942),(1067,12550594707),(1068,4722659247634971279374),(1069,12550815771),(1070,12482994203),(1071,1094503917638443206),(1072,3481903),(1073,3383599),(1074,1288077326143430681),(1075,13872496542763753201752),(1076,1035947773545725979),(1077,3383424),(1078,71939720181062681064751242),(1079,576527280542253112),(1080,108208011530572937998155814),(1081,3481959),(1082,4722884455657577693222),(1083,824256599686439062),(1084,3088512),(1085,544999334170386520),(1086,15200693644017212915768),(1087,38688024574640084908064782),(1088,100615380738099),(1089,74962367014719950362837190),(1090,136903694672053),(1091,576522881690370096),(1092,3547423),(1093,29058351118),(1094,70374851567630),(1095,4021867631414115401768),(1096,1058448728514674830),(1097,11142297321521979711530),(1098,102815746990214),(1099,12550750235),(1100,133603213631658),(1101,1441214007528063023),(1102,3506304),(1103,576491542320398358),(1104,2482463),(1105,108205613165563492789141574),(1106,8191322754810400415879),(1107,157236270161934),(1108,11142315338119512449038),(1109,1094477525801844870),(1110,11437526296992653131814),(1111,13577348635934796931113),(1112,999917328803635350),(1113,606664070385780553419255578780),(1114,72846562326922064265871494),(1115,1062978716488294539),(1116,8523395679932774670486),(1117,20334198798),(1118,837771247731761298),(1119,16375980203),(1120,88521223381056),(1121,132506923630800),(1122,1121523864993988761),(1123,136905506832562),(1124,1085498367852429514),(1125,106115288629401),(1126,1121530463808848073),(1127,9003105606939157668054),(1128,2744623),(1129,27808651491857247890653210),(1130,75264598406561664846864536),(1131,120959232483488),(1132,1445681871819423758),(1133,2810167),(1134,1292563883072208918),(1135,2810143),(1136,396364600662245398),(1137,2547999),(1138,4722830383871055749134),(1139,2810191),(1140,8781442908839042203787),(1141,106114617548960),(1142,1040432131183337622),(1143,14832853192),(1144,1121530462063755417),(1145,136352327213111),(1146,136352328237113),(1147,106114953126063),(1148,213310893555784),(1149,136905506881720),(1150,12322934004626560786446),(1151,12550815883),(1152,842269349062525062),(1153,842267148361449518),(1154,8781708627814328426662),(1155,1062978718233223343),(1156,132504104665263),(1157,136905506963634),(1158,1094504467595583658),(1159,3416411),(1160,136905507012824),(1161,2744607),(1162,157785287868430),(1163,16644055153),(1164,463919145969459214),(1165,16644571265),(1166,1085494517078286505),(1167,106114952986670),(1168,43985162911758),(1169,396364600662237198),(1170,576511335945879578),(1171,1044962120432017583),(1172,1040432130981970062),(1173,13208413754460270542886),(1174,128650578813027),(1175,1121528812863299737),(1176,14631010331),(1177,216198623187353614),(1178,6899906536868456636566),(1179,74962293218737005958398120),(1180,1035930179346415643),(1181,8590114830),(1182,16644964481),(1183,8486331036855090684078),(1184,842274297670213779),(1185,1085498366644265136),(1186,3481969),(1187,1116994424628682904),(1188,11806492703664302841873),(1189,3449203),(1190,8080516165936191045776),(1191,8634076146023963771018),(1192,8486484158686758821927),(1193,102816753819802),(1194,101716906614956),(1195,34759975017706603029930001),(1196,16040878255),(1197,1918659564040838266886),(1198,32340684347767820887670790),(1199,3416435),(1200,11142315338119445266446),(1201,1612380482732572742),(1202,828762947891413043),(1203,11437445227251558137903),(1204,1116976274834137143),(1205,11585073225236054728730),(1206,1071985919098314891),(1207,1071985919098216587),(1208,8228076619823022727303),(1209,15828396406213748391958),(1210,102262299353139),(1211,1802357),(1212,999919527894008008),(1213,8191340775256492564627),(1214,41210976806738424973013350624150347950),(1215,14765433011),(1216,1121529913650462902),(1217,9664061455),(1218,3481963),(1219,13355929156955450859567),(1220,3416427),(1221,132506923581610),(1222,1103514963975757970),(1223,11585361481452877209647),(1224,8781438401940410212494),(1225,1085497268072218825),(1226,8892389113697733558444),(1227,16711909589),(1228,1116998270905163831),(1229,1094495120404332698),(1230,999917328870465671),(1231,121510599164104),(1232,74962293218737005958660296),(1233,134704738697353),(1234,100615380688935),(1235,1116998273120706712),(1236,136903694680169),(1237,7084382990303103352984),(1238,9187577558973267247304),(1239,1914089222441615402),(1240,1914056233065988110),(1241,69519986937908557633470598),(1242,74962293218733705947357384),(1243,17833685210871661313736710),(1244,9150454355355659141272),(1245,69955552220664109067963232467118645286),(1246,1094477526070509718),(1247,136905573728361),(1248,1094477526070542490),(1249,15839469781),(1250,8855504605810728960144),(1251,133603213631642),(1252,8966117539351138853014),(1253,133605831188693),(1254,1121530462063894697),(1255,136905573990569),(1256,999917328870744214),(1257,819750799357165583),(1258,599232802560849078357547335830),(1259,157236001456153),(1260,1094498968359362743),(1261,828762948898070675),(1262,414381198463688726),(1264,128106058088617),(1265,576519582350270546),(1266,1071983718934585510),(1267,1099011915513651410),(1268,8634076146574324023500),(1269,252231819058135054),(1270,133605831123122),(1271,7505387856700126030729720984199195),(1272,1085497268072095913),(1273,109413823348873),(1274,9187564047074940551344),(1275,106115221397657),(1276,1558304301117038621),(1277,134702725243050),(1278,157234122432534),(1279,8590319642),(1280,35063091961364546388115530),(1281,1071985919098839245),(1282,1099011914909311159),(1283,1544765462205054998),(1284,8590147606),(1285,8590114833),(1286,391843957598208026),(1287,4243161012903637884942),(1288,102815948316811),(1289,70374851567638),(1290,1067482319538315442),(1291,1040432130579177622),(1292,100616656593031),(1293,9187577559523492823249),(1294,576509136654090295),(1295,8966176068551625236614),(1296,576493741612089370),(1297,576493191252230170),(1298,837755298705260571),(1299,8486502191785355919560),(1301,130307900211400),(1302,157236001693722),(1303,13208413754460270772294),(1304,824256049930616982),(1306,950360688727310483),(1307,9187550532427432263849),(1308,8781690634856899731625),(1309,1121529913046130869),(1310,8781695141208057888968),(1311,1121530463808970968),(1312,1121502422369616022),(1313,136905506963666),(1314,136905507045596),(1315,11585037213481465954351),(1316,1121529912375025817),(1317,1080992019110232231),(1318,1121529911972389045),(1319,1558296054712582203),(1320,16712098028),(1321,16175161566),(1323,8670969634171383144587),(1324,1396163716999209010),(1325,74962293209729256948105416),(1326,8781713157805590659276),(1327,43985431379982),(1328,15839371467),(1329,1121528814205984976),(1330,19193348113),(1331,8966180598543021744346),(1332,101167352135815),(1333,10402922518),(1334,1121530462130938039),(1335,40686628061198),(1336,16175128798),(1337,2842752),(1338,133055739748507),(1339,14899036262),(1340,70373106712624),(1341,2454453832017956928785391987032082),(1342,41210997066852412905024768521708699798),(1343,69521425950599285541626006),(1344,12953452601),(1346,8966117537150907105427),(1347,4243161010154053894150),(1348,136902151184556),(1349,7342218522535402225678),(1350,69823657405493597120684185),(1351,599232499111769452597506089134),(1352,8781442908838840983698),(1353,1666466560019808338),(1354,198463056855046),(1355,1878064824006230098),(1356,8892402629447102709964),(1357,1121526064285843656),(1358,999920078252826699),(1359,12550619187),(1360,12549775387),(1361,12953321521),(1362,8781713157805590683853),(1363,1933405),(1364,1121528812796190873),(1365,16309256405),(1366,14832697501),(1367,13208337187767973240879),(1368,73148203422957272563351750),(1369,1085494518957662409),(1370,9187451429043555442842),(1371,58337496888945382551404692),(1372,1085498367919333575),(1373,1085498367919333552),(1374,8892402627796627103889),(1375,16175161520),(1376,1080994218401956011),(1377,133605831139541),(1378,133605830860978),(1379,133605830877365),(1380,15839486109),(1381,1085496717980950733),(1382,16175161564),(1383,999917324843294791),(1384,15772475614),(1385,106114416091289),(1386,8781690634857973473415),(1387,1071983720075436198),(1388,1094495669891588250),(1389,120409074057373),(1390,1094504467058352298),(1391,968390481809039495),(1392,8892389111500656754889),(1393,132506923507913),(1394,1396214294534086678),(1395,133605830910133),(1396,73451025254746527417131212),(1397,102816082534539),(1398,129205166907531),(1399,73148203431966121018425546),(1400,1540287703315832914),(1401,8633918497494803005611),(1402,129205167038618),(1403,8929224050653896777929),(1404,1666466566462398514),(1405,599233709365912283561411625098),(1406,599233709365916789913845137612),(1407,1094477526137757862),(1408,71939646596776408078729384),(1409,8929061901822569136274),(1410,111829881506892948957519927),(1411,1540294300318351379),(1412,132505379938449),(1413,136903762043084),(1414,8781695141208057913558),(1415,136903761952921),(1416,15772385453),(1417,1121523865061171353),(1418,75264155666690047064072345),(1419,14765629613),(1420,136904768413877),(1421,16711909557),(1422,15772385485),(1423,15973703895),(1424,134156526633141),(1425,1089973926376145066),(1426,1090000867967975594),(1427,18438258805648117498970122),(1428,842273746773524627),(1429,136355684163757),(1430,1121529912375042229),(1431,972895730300797011),(1432,102816619602074),(1433,1121523865061089449),(1434,1121523315305275561),(1435,1121528814138753193),(1436,9003105606937009922230),(1437,1292596872448065586),(1438,119311374540951),(1439,118209782145162),(1440,12618090917005437370455),(1441,8929264569304701395113),(1442,1121529913717514440),(1443,8892393620597372199057),(1444,1998957),(1445,157233853972505),(1446,1067475172176052429),(1447,1121529912576647383),(1448,15839404232),(1449,1121529911972421813),(1450,53199119357155448965939336),(1451,16376537261),(1452,16376537323),(1453,9187573055922724569288),(1454,9187573055922657452232),(1455,73450729886136926427529384),(1456,819738705199775883),(1457,9187573055373639614641),(1458,136904768422005),(1459,1121528264047395029),(1460,9003105606937009897652),(1461,136905641001160),(1462,16376488109),(1463,1053945129424298158),(1464,136903963279560),(1465,1121526614914212056),(1466,1117022464725639347),(1467,995415378108162204),(1468,1842034374364004401),(1469,157236001693710),(1470,911199133549191296853885198444),(1471,106115221397649),(1472,136902151168160),(1473,121510599155912),(1474,1071983718196101225),(1475,106113610752145),(1476,8966117537701804040339),(1477,132506923507916),(1478,1288079527045980215),(1479,190767012429838),(1480,576527279736946744),(1481,7121285486749557350545),(1482,136905507086571),(1483,13355924648406880313355),(1484,14765629643),(1485,74962256325246109492125894),(1486,34760233285634986286137366),(1487,111834825765780588316999730),(1488,1121523315305160857),(1489,1121530463137489065),(1490,1080994218402029740),(1491,16712098012),(1492,12618662937388286410774),(1493,1094477524124123270),(1494,1058470172212813997),(1495,136903694680245),(1496,3394610777814538313753),(1497,16712040629),(1498,1121530463473434833),(1499,601711705064649343770830373014),(1500,252231819058159630),(1501,16309256373),(1502,16309387445),(1503,2974031),(1504,576493741612023834),(1505,70730351792736862870347980),(1506,8966135539454050754733),(1507,134156526633137),(1508,12953518129),(1509,1630397080600928354),(1510,12765561280206010277917),(1511,931005870027791523546487750760),(1512,102816082509963),(1513,5030639292806548077605995165188246),(1514,1116992773347090489),(1515,1058448728716075162),(1516,8781519470032237764750),(1517,224854087524358),(1518,1747432393037717551),(1519,222657211752454),(1520,11806492703664504217625),(1521,1819489987075645487),(1522,120409073991837),(1523,133605831155925),(1524,8781442908838572466311),(1525,129205167055002),(1526,8892402596458196713614),(1527,999920078253801619),(1528,8892402596457726746766),(1529,8781695141208057569449),(1530,133603213615274),(1531,11437823592292419944470),(1532,106115020095641),(1533,9187573047676252913815),(1534,133603213394067),(1535,14765400237),(1536,1049465169229701263),(1537,1121529913046163637),(1538,1040428282691272873),(1539,12550750355),(1540,157236269916174),(1541,136903762042904),(1542,977399328853729337),(1543,999919527893991578),(1544,31133049948863736691679246),(1545,1103514961828012178),(1546,14765662413),(1547,8191327264457341853834),(1548,1040432681274695830),(1549,9150670557827942441133),(1550,120960507846856),(1551,114912589840528),(1552,1094495120403939478),(1553,98416425255046),(1554,8191340771957957787802),(1555,8966135548799832473746),(1556,9150661550077656916122),(1557,8486502191235264069766),(1558,1094498968963571890),(1559,73450582456316567458594962),(1560,18438037404183536125165574),(1561,8892402627794479456427),(1562,71939609680754869359984774),(1563,128646820257835),(1564,136355549855849),(1565,128655343083563),(1566,14832853020),(1567,601710798849949524908637053062),(1568,13873068499916429254744),(1569,31131758528153741401669642),(1570,134155050057884),(1571,13651113095330943262802),(1572,16376357021),(1573,1878064824006098994),(1574,576487143736950822),(1575,11437499272096421175334),(1576,41210976809213096125764496544505381014),(1577,132504104665261),(1578,1049460773398061206),(1579,1071983720074961031),(1580,6491118844266153752437046743785486),(1581,8781690634855624401031),(1582,4908892835657731691631724427624587),(1583,74961592138866218084008086),(1585,8929296117045101379750),(1586,126447528566823),(1587,9187564047074940698790),(1588,8634058074443668545626),(1589,4722911480553876947000),(1590,13651113095330943262770),(1591,1121529913046163639),(1592,9187564047075276095689),(1593,134156190646440),(1594,134155385659603),(1595,1071985919098724522),(1596,1504258906229702670),(1597,13577380161131920097297),(1598,8590319638),(1599,126456051392551),(1600,11437765008663691845682),(1601,10469466139),(1602,1121530463204548777),(1603,1085496717980688557),(1604,391843957598208014),(1605,8818534579561804955823),(1606,1071959527463968938),(1607,1071959527463968941),(1608,106115020071065),(1609,136355684114605),(1610,136355684122804),(1611,842272098110234792),(1612,824256600088977543),(1613,1085464278964977830),(1614,8781690634858845749382),(1615,8966189605742276296870),(1616,8966189605742343676070),(1617,9150454355355390812312),(1618,1071958427885191337),(1619,1071983720075149383),(1620,995415378779332754),(1621,1117025760575856811),(1622,1099009716422795402),(1623,71937949244090909535092874),(1624,1117025214175502509),(1625,1071985919098577069),(1626,129207784300717),(1627,102816082665626),(1628,1089998668676251814),(1629,15772401839),(1630,102816753819818),(1631,1099011915781652655),(1632,7121285486749557293206),(1633,15503966383),(1634,1085494518353567920),(1635,833266548525547670),(1636,8818512056613516525702),(1637,132506923630768),(1638,73450730043779953600913542),(1639,968374537145409671),(1640,8670987648018593210506),(1641,1058473471284658342),(1642,8929066406522781909138),(1643,1657386792259166225),(1644,134156593782961),(1645,16175194339),(1646,8486321992267675230262),(1647,102816216883354),(1648,106115288604832),(1649,134156526633132),(1650,9003092074696912765099),(1651,8855306452925152616608),(1652,8781708649256550097071),(1653,8781708627814932406441),(1654,1121502421899878560),(1655,131957100322997),(1656,995413179554291858),(1657,67103352950441142543122578),(1658,8781442908838773792903),(1659,6494042137350181625991),(1660,15906709713),(1661,1071953480082710663),(1662,1004399485672153223),(1663,8228076619823022727334),(1664,1878059874660343837),(1665,869296445190471852),(1666,1085496714558021774),(1667,1085496717980590253),(1668,75264635363083714307678375),(1669,1103484724587069579),(1670,1067475718978773158),(1671,589330187723269991831885406374),(1672,8781704123665549222057),(1673,13577348635934797389872),(1674,8781447412438468468878),(1675,599232499111769452597506064552),(1676,1121528814205984944),(1677,216198623455821838),(1678,136902151110825),(1679,4722852930459850465327),(1680,136905037152437),(1681,1558304301117038618),(1682,9187564047073665196177),(1683,1288149350664855574),(1684,4908912643605202259445476209877192),(1685,13355929156955920621615),(1686,1094503917571219657),(1688,2842927),(1689,497712046973484638866670493838),(1690,1121502422369714342),(1691,9150404799260976144438),(1692,5940428100319830302734),(1693,117657945710681),(1694,136349643120727),(1695,869295345141883040),(1696,1085473625350766764),(1697,134704335896755),(1698,133605830836307),(1699,136353804386393),(1700,1103483076057931942),(1701,284752506234715910802440798214),(1702,8597218688323234226386),(1703,106115221545133),(1704,1071953480082833547),(1705,8929061902373466046630),(1706,8117342099539577962640),(1707,1071984816164249742),(1708,9187478466036227449016),(1709,1044952773643403353),(1710,8634098642579275219111),(1711,842269347921715334),(1712,8228234248009272410280),(1713,1085473625149415592),(1714,132504104632497),(1715,106114953126033),(1716,837769592356388891),(1717,119311374590104),(1718,106114214731921),(1719,73146875099735434166681735),(1720,106114617442449),(1721,16175055023),(1722,13208386729564038815782),(1723,106115154485424),(1724,71939831077705953421156518),(1725,869295345209016488),(1726,129757339148491),(1727,1071953480082636839),(1728,119860794843274),(1729,8486502191231237406803),(1730,8228072111824878878862),(1731,69521425955105635021537414),(1732,74962293209700666021634215),(1733,101167351849095),(1734,916110692163142767420910403590),(1735,136905507012792),(1736,9187573055373639614631),(1737,75264635363083714307678358),(1738,71939794188743396533059756),(1739,1094504467058622643),(1740,97318524297280),(1741,9664602193),(1742,1121523862846480534),(1743,869293696008708268),(1744,1630361895557619754),(1745,133057081778349),(1746,981870491076845706),(1747,819740354534367366),(1748,995384038738034832),(1749,8228225254555254980759),(1750,1053945129088696492),(1751,1040432681274704047),(1752,132504104657065),(1753,968375087236792473),(1754,75264524642108318028071063),(1755,16175038637),(1756,1121515066954801321),(1757,130304678707373),(1759,463045494264190460142392926347),(1760,842273747646120104),(1761,869295894897713319),(1763,106115221545129),(1764,136902151102633),(1765,981896331747737756),(1766,113643749955257346237980728),(1767,129205167063215),(1768,1099011914909573335),(1769,995407130629849244),(1770,8191345281055143190685),(1771,8670811983992216232071),(1772,1090000867967713355),(1773,7121285486199533084817),(1774,1094477526137757831),(1775,6899911046515666509959),(1776,1117025762656280731),(1777,8191349782456284315798),(1778,1117021912755003565),(1779,134156593733809),(1780,8154424767462272884882),(1781,9150675063626861543596),(1782,70730720759141332610760839),(1784,136904030462136),(1785,136903225057464),(1786,8781474434036232470663),(1787,102816619511955),(1788,1058470170803429546),(1789,8670987630975357599883),(1790,9150675063626861543601),(1791,614087780616067538595424903224),(1792,968375087236792467),(1793,1040432681274720431),(1794,8523238036351483216022),(1795,614091408353126401925044396204),(1796,71939609680763665520074886),(1797,130304208887976),(1798,71335109688299976599650472),(1799,11437499272096421175318),(1800,1121498024323219628),(1801,136901614297260),(1802,1004423126850265222),(1803,70373710807054),(1804,1094495120404078731),(1805,616567892008974100318041473176),(1806,824254950418882710),(1807,70374851567633),(1808,102816082665619),(1809,1085498367919325360),(1810,119857236893723),(1811,1288149350664855566),(1812,14630608971),(1813,98967926169768),(1814,128105185681579),(1815,3357573160184586780686),(1816,72846340961487379959759016),(1817,131957100216437),(1818,75264524642109965081100456),(1819,3800277003555106373646),(1820,2951812344557387202574),(1821,1630433370859986986),(1822,3948013091778749390865),(1823,9150620988537844391975),(1824,1094502817254269129),(1825,1396163716999208998),(1826,6125438744705404038538038238920710),(1827,1288061932712206361),(1828,1094503914618151085),(1829,11806492730053185994799),(1830,11806492703664571342873),(1831,200662080110598),(1832,11437247068317056942099),(1833,118207768879242),(1834,134703060787329),(1835,71937986182620551457398954),(1836,842270996987723910),(1837,134702725259445),(1838,26391433494550),(1839,122610243788823),(1840,19193520150),(1841,10200997911),(1842,8855306450726129352848),(1843,1053939631262097546),(1844,1099011913835569335),(1845,34154552728568326877552662),(1846,8191327264458147258515),(1847,8744797145060078903469),(1848,8781442908838773768327),(1849,601710797078850408706309669009),(1850,1679904787778666545),(1851,98967926202513),(1852,1040432681274515591),(1853,6863017558368784269427),(1854,8781708621766947094667),(1855,1914089222441812010),(1856,108203104088588605979025455),(1857,213858971246598),(1858,1121530463808970936),(1859,106115154485408),(1860,8966135553199758000274),(1861,1035927981732978822),(1862,132504104591520),(1863,1071953480082833423),(1864,73148203436467520950984854),(1865,4827792911429812183138106617438374),(1866,7121285486199600152726),(1867,1121529912375124149),(1868,213858702778378),(1869,1085473625216540847),(1870,1085496718316142761),(1871,1085498363892572317),(1872,8486484144393913065499),(1873,64684246671374755394920582),(1874,481935743770664974),(1875,11142315338119512449041),(1876,4722848401019082498074),(1877,8965986917367544086688),(1878,616564265231515253681335664784),(1879,14765367467),(1880,8117288054694580789395),(1881,70373106745400),(1882,97315369525304),(1883,4722884429816101527578),(1885,14765465781),(1886,1085469777194246313),(1887,13872496542763753201720),(1888,132507124990128),(1889,8590147601),(1890,891425031574052344718489354278),(1891,8892402621749917253808),(1892,767614100285683728870908674075),(1893,2176950012070290743302),(1894,157244793782286),(1895,136902151151776),(1896,235859875168270),(1897,1085497268072161446),(1898,109416974248172158869528623),(1899,16376357064),(1900,222654258888719),(1901,11142099159290017587238),(1902,950361788171845811),(1903,132506923434160),(1904,14905514211441377640488),(1905,1292559484488859662),(1906,73451025250240728497700998),(1907,1071985917487882413),(1908,11585037196439035723823),(1909,132503232192657),(1910,74962256293718160435437736),(1911,15839207605),(1912,1085498367919399088),(1913,75264524664632913973436616),(1914,71939831077705953421156391),(1915,136905507037357),(1916,136905506619549),(1917,75264487744095128357609640),(1918,136905305702581),(1919,1094503917570941109),(1920,13758734493),(1921,576519582752784426),(1922,1010267275345448851108805279782),(1923,7261399777570449922909246547361830),(1924,1612345848116297801),(1925,157236270161967),(1926,1062978719843737770),(1927,8929061902373466005673),(1928,19194404881),(1929,41377191158393622280046047883471577302),(1930,1040437629077020841),(1931,211692274780913678),(1932,1094492917287010394),(1933,130845172359183),(1934,8929093428670369226921),(1935,74961592134352171284414592),(1936,11806492703664235683857),(1937,14314966166514163875880),(1938,9187451442788792991913),(1939,11677990934),(1940,69521204589670402100478086),(1942,869297544769151130),(1943,9187550532425552830630),(1944,995398333932773533),(1945,9187577548526832779416),(1946,8781492448434943303822),(1947,157236001628185),(1948,8781474434036165386382),(1950,136903694655641),(1951,1121529912509497500),(1952,1121524414548639913),(1954,132505916833992),(1955,132505379864733),(1957,589329584920792334981152489639),(1958,1666452816124330034),(1959,101717107900569),(1960,129754922934453),(1961,1094492919233421465),(1964,599233708074473546525510582444),(1966,1062972122304307378),(1969,9150404794861318774800),(1970,8966171564952132108460),(1971,9187564038827797864621),(1972,1121517817948741785),(1974,792356585258722914493996171311),(1975,1117013116661907613),(1976,8892402614602017669289),(1978,119857237680263),(1979,842273747176325274),(1980,134702188298408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568226,get4 s2568226 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568226 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31e222acb491a25 0x343c13845a99b36 0x99c6a48ce28f13 0x114e2df845293bf) (w 0x344c1a785f90c6e 0x37fc3d5885110f6 0x20ac419882d0f86 0x351c33f89451062)) (q (w 0xbd41db8279105e 0x6c46a78f0f0356 0xa8c1db434f865a 0x114a1a7c1b1069e) (w 0x344c2fc863703be 0x2514428887b18d6 0x20bc419882b0cfe 0x20c441688710f56))) (q (q (w 0x6ac17a83b704f2 0x353c78787970f0e 0x1502229c32d0362 0x214429589fd094e) (w 0x20c4415882d0faa 0x114c3fe8819105e 0x1a841a781950322 0xcb43cb8787113a)) (q (w 0x20cc6ff882e869f 0x32ec1a7833706b2 0x23dc1db434f8362 0x20cc6ff833708a7) (w 0x1eac0428d38894f 0xe9425381950ffa 0x20bc2998ac71032 0x6c4196834f1976)))) (q (q (q (w 0x129e14e83bc869f 0x6c44758d3f0355 0x353a1a7c34f1d0e 0x20ac0d58c6b066e) (w 0x35dc4ef86828b7f 0x20cc2df83510352 0x20bc0d8832d1e3a 0x371a438c1b11976)) (q (w 0x20cc2df89df86ae 0x32ec4388533158e 0x247a2dfc82f0362 0x6b449548719d0e) (w 0xd6426683330796 0x14743874a29821a 0x28243ea881f0286 0x133407489fd10aa))) (q (q (w 0x257c3c385410796 0x1e543cb86a11312 0x2144418852b113a 0x13443fe882b105a) (w 0x6c41a78cbb0b7e 0x26942a3470f865a 0x133423183cb0c3e 0x112421f49a58992)) (q (w 0x11ec1e588f91c52 0x22c26484cd0d16 0x62407480eb01da 0x3c6221fc14913fa) (w 0x282c0a1815701d2 0x1f540c987ab1d86 0x1f0c26c84db087e 0x1a8439487871452))))) (q (q (q (q (w 0x1ff4416889d0f2e 0x20ac41984d11976 0x6c41a7832d0e1e 0x93441788710b7e) (w 0x53469141b18362 0xd3e0748c7c865b 0xd3c6288db1176d 0x35cc3f181b10ad6)) (q (w 0x25f478f41b18362 0x133a21fc1b115a2 0x2f142a78b3f0c42 0x1941158cad1e3e) (w 0x10fc1738899071e 0x10fe0d88ad10d06 0x3a440f81ad13a9 0x25463e88a704be))) (q (q (w 0x227436486a10dce 0x16fe3f187fd0412 0x1bae04a86eb1e15 0xe141c3839d0001) (w 0x9f40c987d50292 0x218412d8283108e 0x3c5c35d86bf0dfe 0x11ec5e980e90316)) (q (w 0x2a3404a86eb103e 0x8242df86130d06 0x15ac4178a770ffa 0x14e4188843f0fc6) (w 0xd5c75540018362 0x3a1c1dd83b91bfa 0x1b2432d83ba887f 0x2f4a2dfce871686)))) (q (q (q (w 0x62c40f80e908f6 0x25430985390dd6 0x2a8c45486e50d42 0x16fc3418a8d012a) (w 0x1f8c2b58a770ffa 0x14e41888001087e 0x6c466181b115a2 0x3802000c1b114e2)) (q (w 0x3346af41b185ca 0x9841c6456b822a 0x196e6e085bf865e 0x3802375c1bf1aa1) (w 0x25c73e470f85d2 0x18b424c8c5e90e3 0x11fc5c482e9021e 0xb9c4d989bc92fb))) (q (q (w 0xcd406b8b0293ab 0xb944d98b289453 0x28ce11088989367 0x29561c8821b1eed) (w 0x4da53bc79d071d 0x123a06ec0dd031e 0x47462f4a839cea 0x17841128414951b)) (q (w 0x11de23b862c882b 0xe52551c10f1651 0x143a581c22305ca 0x66405a4b898a3a) (w 0x21c62f08870816b 0x25225e2c2271315 0x12446c3478f8f1e 0x2a628c489078a)))))) (q (q (q (q (q (w 0x21d44074b039606 0x30aa630c80d1026 0xd2c1474c5198a2 0xd2e4da83c8851f) (w 0x2652375c2a10dd5 0x172460d49b59656 0x29de5e88a768b93 0x4f251ac0d71469)) (q (w 0x23221f9c3ef07e6 0x10c2004c1b8bb2 0x67440240438b02 0x343e0328898900b) (w 0x34e06980d50c65 0x352a697c52b1b41 0xb046a24d3988e2 0xeb444083829a7f))) (q (q (w 0x325a381c7110e06 0x1c4613a827703e2 0x5fa440c02f0999 0x8841ca4d4582c2) (w 0x11de32384769a97 0xba46afc47f0c65 0x36f64d383329b0f 0x3176004816518b9)) (q (w 0x2bba6e2c1ad1aa1 0x11f2217c3c7085e 0xa1c46c447d821e 0x2cfc54248d99136) (w 0x97a542c5370016 0x2f242f94aef8dce 0x20dc0da88ac9793 0x91403e4def8fea)))) (q (q (q (w 0x273c4d5862a9bff 0x15c458649ab8cd2 0x124c24e862e961b 0x380606580e48c5f) (w 0x183273ac9990fd1 0x38dc3f44e7d9af2 0x1f8a71bc095101a 0x2f6603f809517b2)) (q (w 0x1ce427bc15709ed 0x38a45d84eb990aa 0x2ec63f7882d0f86 0x284a78cc0ef1415) (w 0x1ce46914f1f81de 0x1b8e0da86e29e57 0x3cee04c82e90015 0x1f8a3b3c4310ecd))) (q (q (w 0xad415287ab1d4e 0x10d452d4ea784f2 0x3b9c3b34f438862 0x33c7944f49885a) (w 0x15fc5994f55800e 0x3d5e23f82ec9667 0x36ca7adc0cf0e81 0x152c3144f5f86c2)) (q (w 0x263c3154f618cca 0x1d6c39f85290d46 0x1d6e0ab84091a46 0x18a431583651ead) (w 0x13da4c7ca6d0cd2 0x3b0c3d54a6d94e6 0x3dce7b084c49ed7 0x129a7bbce1f0f55))))) (q (q (q (q (w 0x324447581ab06d2 0x3c2c40f44a78322 0x22961ec88a49ef7 0x1e54487832d0fa9) (w 0x20b47148a4e865b 0x309c06786329efb 0x3df27c0c4c91eff 0x145c7c1c795121e)) (q (w 0x3e1e40f891b1f0b 0xcd43118e6f0ce9 0x38740e68eed0356 0x3bb602c8f53021a) (w 0x19727c4c8dd030d 0x1c40054f8b854e 0x29ee1a08a7a9f1b 0x3e3e2e285d91575))) (q (q (w 0x3e3c41788511505 0xeb41d8839704f2 0x2b0c2914a839066 0x3e465338531086a) (w 0x5bc1d682fd14f5 0x1adc38980bf0466 0x28245108bc10f22 0x1f541cd87950d92)) (q (w 0x29b20b7c6130a2e 0x299c33889e708c6 0xd3408142fd8a2e 0x30420580910682) (w 0x13dc52788a71506 0x243c35087130f06 0x2274364886b1412 0x5bc55682fd0f2a)))) (q (q (q (w 0x246c419880b02ae 0x3e1c30985170946 0xf0c5bb416f903e 0x17145a88a5a85fb) (w 0x13da35bc2fd0817 0x284c39e80e9165e 0x19240d548a7913a 0x3d0c249852294b7)) (q (w 0x29cc5e64a7b944e 0x124c6224a838faa 0x19045bbcf73165f 0x2b0c6224bcd82de) (w 0x19045e68f738a66 0x11fc3a04bcd82de 0x31542998d4d0c56 0xddc5e68aad0aee))) (q (q (w 0x5bc320866511f6 0x2f362498f3e8e83 0x3a479fceb9103d 0x118c5e68aad18aa) (w 0x145c3a08ad11a9a 0x1d060b786410cca 0x2f3625f8f5b118d 0x2cbc7b0cf610995)) (q (w 0xddc47d8bcd0c82 0x207a597c6411ee6 0x1f8c3adc82d0eb6 0x22fc5e382711f0f) (w 0x2ce419283070356 0x15f42bb85330c56 0xddc28b8b2f155a 0x190433288fb139e))))))) (q (q (q (q (q (q (w 0x1d063a0868102de 0xbf47c88b951359 0x1a244534b2f8c82 0xfc440f880b105e) (w 0x1d045978aad0afa 0x145c0b786410cca 0x2cbe5388f728e83 0xcb649e832d1059)) (q (w 0x32fa59cc5170eb5 0x330c3418a271eae 0x24f40008b390fc6 0x1d045978b2106ee) (w 0x32fc7ab8628965f 0x2ce666186830a66 0x18a4214c4290a65 0x2cba5cac3c50786))) (q (q (w 0x35cc7c34b2f85fa 0x24f47c24f578a2e 0x208a7c2cf571ee7 0x18ac2948f851a3e) (w 0x459c82ed0fc6 0x11fc7ab8b21127a 0x19d42dd8aad172a 0x18ae1bb8741165e)) (q (w 0x27862c589e10c21 0x176c4f88d630ecd 0x2ce66b289e0965f 0x18ac324867116a2) (w 0x27825cac2fd0e82 0xcb440f49e19ac6 0x3e02196cb950a2e 0x30dc3f144298852)))) (q (q (q (w 0x243c27b881e972b 0x6d45ca825f0dbe 0x1f8c41587ef012a 0x29b261bcd731566) (w 0x30dc536c81f127a 0x145c21484630c42 0x2ab4290864706ee 0x1842214c62b065a)) (q (w 0xfb40d58c378556 0x347e55984c51a9a 0x2e3e27b8157171d 0x25468f8463103e) (w 0x36c43f18bb701d2 0x1a0c49e8cdb1ae6 0xcb455684290002 0x145c31586710c92))) (q (q (w 0xbf453d432d8e82 0x30d2214c5c514ce 0xf5c56b84cd0056 0x2a0a315c5df0a62) (w 0x289c231881f127a 0x145c21482fd1f22 0x2b841e44429865a 0x299e2e285d915d2)) (q (w 0x1a840ab80950319 0x1324074881f113a 0x147c533893d0fc6 0xcb465d84290a42) (w 0x2b8639e84f694f7 0x299c53d846314d9 0x145c21485210a3e 0x35e4305432d865a))))) (q (q (q (q (w 0x33c265854b0aa6 0x272c23b8e9b05da 0x1a0415287670a46 0x1924597852285db) (w 0x1d6c214c6470ce2 0x145c1768a6d8fc6 0x3d5431942ed86ee 0xddc1768533184e)) (q (w 0xa9453642ed85fa 0x148c21887670696 0x1d0428b82ed0926 0xbb619682fd0d02) (w 0xbb4536cf910815 0x3e0c40f42ed85fa 0x2d2c3e14a7b927a 0x247a574c1570fde))) (q (q (w 0x2ba47b5819517f2 0x24f40ab889d0d42 0x2ba248fc81f049a 0x16440f8ae98d86) (w 0x1d04176893d123e 0x6445d842ed865a 0x247e28b82a50776 0x33c4f886710c59)) (q (w 0x157c015811303a6 0x1a042b983d70996 0x2ae42654b2f80b2 0x309c3198671019e) (w 0x2ab459785330c52 0x1fac5774bb18d02 0x2e3c5568ab30e7e 0x254231862109ee)))) (q (q (q (w 0x1645d88b950eb6 0x145c3f7891f0fc6 0xddc176832d0e82 0x13de28b8a7b103e) (w 0x19d415882ab14b5 0x247e2e28f8f0e7f 0x247c253893d15d1 0x3bc0c64a5b955a)) (q (w 0x1fbc3e18157012a 0x24f444e86a114f7 0x247c52d87e300b2 0xbb427b881f155a) (w 0x39f2176c32d0e82 0x7340d58d0d16a2 0x148c4e585331e2a 0x1a041528d770ece))) (q (q (w 0x2d444d044f785fa 0x1d6c17e86710852 0xddc28b84f70fc6 0x10a617e8a6d0d02) (w 0x2f6227bcf73103d 0xf8c3d58c09005e 0x1b244538ec31112 0x145c0ab893d0faa)) (q (w 0x13dc7c882fd0d02 0xcb43a082ed0852 0x3a7c0d54429903e 0x13de6d882a51aee) (w 0x2ab455d82791c5d 0x2e543ad80950ce2 0xbb427b87e30a2e 0xcb43a084290d02)))))) (q (q (q (q (q (w 0xcb648f8aac85db 0x1d0419682ed103d 0x64c6b842ed8852 0x13dc49e8f7689ef) (w 0x13dc09d87e289ef 0xbb449e87410852 0x2f3426542ed903e 0x152c1e48493098a)) (q (w 0x294429984350aee 0x263c1b281ab16da 0x190447d8665139e 0xbb61bb874105da) (w 0x10a617e8f911e85 0x278227bcbd50761 0x19244c3863d03b6 0xe7439d8c45130a))) (q (q (w 0x5344698d23073e 0x2e54714841b086a 0x20b417e85230faa 0x145c6b987e30fc2) (w 0x179c0b782ed092e 0x1d9c1528058873b 0x1a0417e852309e2 0x5bc1768497073a)) (q (w 0x3df439c8a7a873b 0x30da1cfcd730fc6 0x2b1c0d5473b8ba2 0x29c41cf85331b62) (w 0x34c4753439f8a2e 0xe7c34089431efa 0xf243f083fb0e76 0xe74290882d09c2)))) (q (q (q (w 0x5bc17684970a2e 0x1484214439d9ee6 0x14a4784439f9716 0x1e0c3c3862905fe) (w 0x21ac3cb8635091a 0x214420d846310f6 0x3e442918a831056 0x125c26886130a2e)) (q (w 0xe7c417893d1066 0x2f2217fc2ed073a 0xcdc3b486750b76 0x21ec635886b0c6a) (w 0x2ab4696882b10a2 0xe7c49e882f05fe 0xbb4268839d1066 0x31120b7c81f02de))) (q (q (w 0xbb40b78641092e 0xbb40b784e3155a 0xbb6680879482df 0xbfe4de888113a9) (w 0x25440686e30fd1 0xe7e7368cf2873b 0x2fa2246caeb1755 0x3cac0c44741839e)) (q (w 0x13342318a8a8eb7 0x4444de48818992 0x56400548a783a2 0x22644e3806502b3) (w 0x247e4f1882c91a7 0x1fbc3e18f190f55 0x178c0e18f2e930f 0xf740e78560931f))))) (q (q (q (q (w 0x56424649a18bc6 0x574455448d95d6 0x5624f0c38d0722 0x28440d5415982ba) (w 0x5660ac8baa9423 0xeea52dc19106e5 0x9e46464a6d82e2 0x241a541c7e514f7)) (q (w 0x26ea545c435085a 0x125c51349bb8682 0x1fac18e4ae98926 0x1fbc3cb869d113e) (w 0x39d44b34aef97aa 0x1a74577880d0fd2 0x25412d49678f2e 0x124c24e8e6895df))) (q (q (w 0x20dc0da87f4971f 0x2d4c4e78e1a9763 0x3d225dbc493093a 0x2ee43e04bc98bb2) (w 0x5be0b787fc979b 0x3982315cd2d0c55 0x3a457248dd91ba 0x1b246f186330dfa)) (q (w 0x2f6628b89e308c6 0x2fa6042829310b1 0x36825fcc39f0c65 0x26142948a8303fe) (w 0x278c231867f0c52 0x1f54176882c9507 0x145c40f891b05db 0xbb6176881e9813)))) (q (q (q (w 0x26ea61bc0ef11b9 0x20ac428870d036a 0x20cc386c3411136 0x1fbc48d8cf3905e) (w 0x32ec29187e30852 0xbf46048f9115d2 0x29ee53d83b08853 0x3a444887430995)) (q (w 0x1bcc456831f035a 0x88c1a08a7b0e16 0x11dc24b82c11066 0xbf454585230926) (w 0x33cc3f146f38d02 0x1adc3f7891b0de6 0x30247c8816f0852 0x25412e44299016))) (q (q (w 0xd041d8870b10c6 0x20cc225882e8d6f 0x330c3f18a710de7 0x2f6441647438fde) (w 0x1c40ac4c09903e 0x63c02088a50172 0x3bc3d788b10f8e 0x237413c828501d2)) (q (w 0x1f8c41a81b50d6e 0x2e20acc3411ae6 0x10423f88a51f1a 0x22c46f187c1031e) (w 0xa1407480ef0f52 0x6d435b88dd04f2 0xd040ac8bd91042 0x14cc556891b0a42)))))))) (q (q (q (q (q (q (q (w 0x10a44198d730fc6 0x3022020c16f0e86 0x566299891b1332 0x229424686f30fc5) (w 0x2ab4290804102b2 0x1fbc3a1842902de 0x14bc3a68dee8083 0x1a5c1c987470582)) (q (w 0xf2c025822702ba 0x139445284cd0016 0x3d46f187c908fe 0x237407480ef01f6) (w 0xd043868837036a 0x20cc3f7858f0c26 0x299c65d87e30c56 0x246c28f85210082))) (q (q (w 0x202c214816f155a 0x8546868adc8083 0x15cc2bd80610356 0x12340e789a11bda) (w 0x56661b87c28097 0x29e413c865d130d 0x1643f786f317aa 0x18ae48d804b0fc6)) (q (w 0x132c231891f103d 0x6ac150894319fa 0x2b9c34085171962 0x21f235bc3d90a66) (w 0x2144541886b0c6a 0x20b441988f5105e 0x246c35b891b103e 0x1a04556862b091a)))) (q (q (q (w 0x145c0b784290082 0x6d461b46b78fde 0x1c3641a87c70de7 0x246c4f18d3f12cd) (w 0x208437987c08e87 0x1d1e299870d0e86 0x1d1c3f687430fe5 0x1adc3f1805917aa)) (q (w 0x2ab428b862b0a66 0x18ae214816f0082 0x13dc38588490311 0x9dc200807f09ca) (w 0x7a40fa81f308be 0x50c17181ab053e 0xe341ec85c504f2 0x12344838c8d0722))) (q (q (w 0x6aa35bc91b0446 0x14c442f8ae70af6 0x218c577457b87ae 0x7fc27b87438e16) (w 0x17147c785b504f2 0x33cc3f747478d02 0x1f8c02c857b0e8e 0x2bb41d484170d6e)) (q (w 0x1a0448d85210c56 0x10a40b78041155a 0x3dd400540419016 0x18941c6838f0442) (w 0x4d41dd442988fe 0x289c27888f7076e 0x2ba45738c450852 0x1043418cc312b2))))) (q (q (q (q (w 0x2f1c651442982de 0x10d459c457b99c6 0x179457385230862 0x18ae341853315d2) (w 0x29c4176c93d05d9 0x10428b84290c56 0x1024440442982de 0xcdc200870d0982)) (q (w 0x17fc0d583b703ee 0x1a0c33a8b570bf6 0x10a2260c53315ce 0x167456e442985fa) (w 0x189409245ab8b56 0x3b44372462b88fe 0xedc13c809504b6 0x18ac51384f11196))) (q (q (w 0x10b42db81ff043a 0xbf42918c45086a 0x32ec3f185ab1586 0x5bc34184291f22) (w 0x26742ae44298082 0x2f4c1cf811307f6 0x2ff41c786230c4a 0x15ec32489b902e2)) (q (w 0x15ee53883d70d06 0xeec465823f13c1 0x15ec0c889f7114a 0x2f322bdcaad0a42) (w 0xedc19b87ef0982 0x189433a85fd0bfe 0x1a0c160853317f2 0x13066b987e3012a)))) (q (q (q (w 0x20ac3f781b502b1 0xac435bc3b7066e 0x1f841fd873b0356 0x2ab46b987e30982) (w 0x2b9c4dc8171071e 0x5bc214857b0a66 0x1fba260c5170082 0x9941db83371812)) (q (w 0xe4426085e5127a 0x148434189b902e2 0x10a42bd853315ce 0x2252132c16f0082) (w 0x22941dd88cb047e 0x195a260c19113ee 0x38fc35e87851872 0x18d40748f171cc2))) (q (q (w 0xe7c3148de309a2 0xe3c614809503fe 0x2b9c4dc81710722 0x294c2d587e3127a) (w 0x130413285df1976 0x1a0c2148521155a 0x110a132c16f0082 0x254766439f812a)) (q (w 0x1f8c1cf872b1112 0x111c05583cb04ea 0x15d40f58abd0abe 0x148c23b82e30356) (w 0x251c0cb83b30ece 0xa947b244298b0e 0x251c21483bb1372 0x145c17686810b0e)))))) (q (q (q (q (q (w 0x10a6132816f0082 0x148c218834b05d9 0x145c21485331586 0xbb613282fd0d02) (w 0xa94214cc8f1195 0x10a41db44c19212 0x164260806111ee 0x1a040b7804105da)) (q (w 0x2ee43e142ed84ca 0x39c4160807f0fde 0xeec57381ab1e62 0xa942998cb1066e) (w 0x1a04246804b1212 0x1041768aad04ca 0xac4662404b82de 0x189c33a8b2f1c16))) (q (q (w 0x3cc41c882e30c46 0x3d92214cab302e2 0x1ada260c9b9109a 0x3cc421482e31aca) (w 0x99402587e30982 0x5bc02082ed155a 0x26e40c989868097 0xbb40258061127a)) (q (w 0x23ac465404b8082 0x12c0c889f700b2 0x12e132804105da 0xe3464682e311ed) (w 0x3ca2176c6810446 0x13c47ba847f10ae 0x10a623b838f024a 0x17c21a845b0165)))) (q (q (q (w 0x372c0b4805b0b6a 0x19d202dc2fd0722 0x16c222dc6230b4a 0x2b0c291842d086a) (w 0xedc0fb805a8983 0x116c0cb8c731ace 0xb8c17589b90c46 0x1a0426082fd0852)) (q (w 0x3e4420582ed00b2 0x9940b7804105fa 0xb8c6cf405b8096 0xbb6111838d191a) (w 0x102e57385a51ddd 0xe3479883b91372 0x10040f780308853 0x19c431484b3097e))) (q (q (w 0x117c04e845b14ba 0xf40b881930722 0x22ac0d589b907b2 0x2ab4290842905c6) (w 0xea41768aed065a 0x994340804b00b6 0xbb402c816f0082 0x1a04025805b0752)) (q (w 0xf6020816f04ca 0x1eaa020c1f116c5 0x1f54416882f0c9e 0x125c5db404b903e) (w 0x19040b7805b988a 0x2ba46224265807a 0x2ddc17e803d0c82 0xf4320826509ce))))) (q (q (q (q (w 0x16e320805a84cb 0x85452882471919 0x3cf402c89cf0356 0x994340805b09ce) (w 0x16e01e864102de 0x124c7b08f750225 0x301c17e8c45135a 0xd941b68e0b0722)) (q (w 0x10d458588fb139e 0x5bc02d822f0cea 0x5da02dc03d0c82 0x49c095800b02ba) (w 0x162093cc55114a 0xbac0938681191a 0x14cc124890b1356 0x3be46718bc71582))) (q (q (w 0x2c2c33285770afa 0x32f40d541278c82 0x49c4c085cd0b4a 0x19042908ef9139a) (w 0x29b41c84127955a 0xd946398e0b178e 0x2734332857d024e 0x29445568b0b1df2)) (q (w 0xf4320805b0a42 0x1c7427a403d82de 0x1e2c44c405b8812 0x336c093cd87138e) (w 0x343c4e342658d06 0x229c196c00b05db 0x100601e816f0753 0x10042f28ccf0659)))) (q (q (q (w 0x5bc132868305ce 0x153c6154265807a 0x11fc0828d87150a 0x994003800912fa) (w 0x6aa132c03d0d06 0x100614d8e031dde 0x23fc1ba870f0015 0x15d420080591ea2)) (q (w 0x1d9c1a58609114e 0x10c43408b8f05ce 0xb9c53e434b886a 0x100408781688803) (w 0x3bb47a882ed1756 0x2e3c2918435114e 0x100429981268803 0x99417e85230696))) (q (q (w 0x49e01e816f171e 0x8ac4d380591149 0xbb46678ddd0792 0x49c29088d31132) (w 0xf40b782e7171e 0xbfc088832c824f 0x6aa132c97d09e2 0x9947a98db306ba)) (q (w 0xbf47c885231516 0x49c7248b8f05ce 0x346a132c03d02de 0x9c057809507f2) (w 0x1f8c4de82b90042 0x5cc0888ddd03fe 0x234c44c814302e2 0x294c1328cbb138e))))))) (q (q (q (q (q (q (w 0xf4093816f1c92 0x26f40e289d48043 0x3d4411381ab167e 0x10d42168a8b0b6a) (w 0x39245c78f910a46 0xdd2057c681007a 0x26f41d581c50816 0x234c44c81111bba)) (q (w 0x49c0b78021015e 0x13c42654021807a 0x2ca41ac85330aa6 0x18ac0d8810f1b0e) (w 0xb9c62282fd024a 0x47c7554127971e 0x840938f31087e 0x47e01e816f05ce))) (q (q (w 0x1a0c5298ad10f01 0x49e173838d0446 0x234c74381111d29 0x392409380af1e62) (w 0x840b782e7023e 0x11fc1d44021807a 0xcc2057c6411cd2 0x392470988fb096a)) (q (w 0xb9c73480af0a66 0x840b7864118de 0xcdc5bf4021807a 0x289c5748d28807b) (w 0x43c00540af8042 0xcc208fc335199e 0x49e0d58dc1197a 0x49c0df8ca50665)))) (q (q (q (w 0xe2c50841278d02 0x2c012827682df 0x37d20b9c2e50656 0x1c443f14265804a) (w 0xbfe13987e28573 0x12b2196c733095d 0x23345ad434b940e 0x1d2c22243758c82)) (q (w 0x190c4e7438b87a2 0xeae46f84b08753 0xfe640d8c890fe1 0x762200cc890f71) (w 0x30041394027804e 0x2154512440b9936 0xd945914429830e 0xd9464b443f876e))) (q (q (w 0x116e1db8d1d087e 0x1aea22fc0850315 0x372c6fc44b5952e 0x1bc422144c18446) (w 0x15ee3258a3e8a9f 0x1f8a2c3c30d06e1 0x16ae13c82891b5e 0x18ae1aa8d490cd1)) (q (w 0x7c451c86cd0a6d 0x306419a89a71b82 0x662321c1cd0bc6 0x162203bc0b300ee) (w 0x5240c4458998aa 0x11f6292847c8c9f 0x3c3a32bc5dd17d9 0x3b8c0c546b783e2))))) (q (q (q (q (w 0x30c2386c0830de3 0x2f402a801903be 0x62c0c4825d04b6 0x6617d88890dce) (w 0x2da0efc5db13e9 0x91c0ef407780ee 0x641d740b794c6 0x61a00cc7130762)) (q (w 0x2ee07581210176 0x1c3e38986e718b1 0x19b41f88a4b0665 0x1642738361099a) (w 0x1c760a1818c87e3 0x62a3a3c6c30319 0x4c4072474b9112 0x5fc0be849b0612))) (q (q (w 0x241c8838f00ba 0x164341413182ba 0xcbc0b9833282fb 0x126e2f08223037e) (w 0x23821dfc681077d 0x374c592474d81d2 0xb9406683948ecf 0x1e2e48784fa8f03)) (q (w 0x1ea6172838915f5 0x9da3dcc05f14a9 0xcac6e0827100c6 0x2d02031c5e10442) (w 0x23ea40dcc7911ce 0x249242fcbfb169e 0xd4c198487d88da 0x22560b185269103)))) (q (q (q (w 0x3a92453c0591b55 0x145c477881f012a 0x19e43f187d5105a 0x8fc14d8f0118ee) (w 0x19040d583c90a6a 0x15fc33a864d0c96 0x1834531860918e2 0x1a24417891b0d02)) (q (w 0x14a450048cd9016 0x20b4592898b0806 0x11b43f1808700b6 0x6ac418823f0536) (w 0x3bbc3d586350c82 0x37cc22c8bb503e2 0x111c3408abb07ee 0x1a24417891b16a2))) (q (q (w 0x202c40f8819119a 0x19b46f984ee80b7 0x182c15081f100b2 0x16a469c6810afe) (w 0x15f45a8405b954e 0x2334344882f1236 0x82437848df9016 0x1f0c2e980f10ffa)) (q (w 0x1f8c02c882d0a02 0x9e414d83bf0cf2 0x1eac04288df0c16 0x1a24417891b0d02) (w 0x16e405805b1032 0x174e22c84571535 0x20aa46fce550ce9 0x157c3f78c0d0de6)))))) (q (q (q (q (q (w 0x1f0c25c84b70666 0x1f8c02c866d11a6 0x7a415081f10c96 0x1a042bf860b176a) (w 0x3632379c689105e 0x110441580110a7e 0x1c9c4f280a7073e 0x1afc0d6895f0d5a)) (q (w 0x1a0473089330d76 0x461f28085088e 0x29d424480cb02ed 0x67400880e90996) (w 0x1643f08ab905fa 0xa6c33c8b510fc6 0x18d43408279048a 0x207c3d586411062))) (q (q (w 0x1bcc0d5805b0a4a 0x246c3258b0911be 0x202c344882f119a 0x1a2441786811de2) (w 0x4633a880b119a 0x1a0403f80950571 0x286c3f0867680b7 0x1a2441780111236)) (q (w 0x2f2c59140cb9016 0xb3c35d87fd1312 0x2140778bb90316 0x1f0c29587ef1062) (w 0x2ccc49783371056 0x250c6f983ed0aae 0xf2441885370f56 0x192c32081ab1612)))) (q (q (q (w 0x181c30180cb0c9a 0x17442dd891b0d02 0x20bc2e2882d0b9e 0x32e008880b0d12) (w 0x1a042bf8c850c1d 0x24bc79e81aa82ef 0x1ce45a542b9961e 0x207c3ea893113f2)) (q (w 0x1fbc4778aad0a2e 0x19941aa857d0cee 0x524506453f8cd2 0x20c4356c2cf0c0f) (w 0x1f541c7862d0ffa 0x1fbc28e850109fa 0xcdc18383550cee 0x149c0ea8e551236))) (q (q (w 0x395429f8b0b1032 0xae43e185c5105a 0x1a2441785d10b9e 0x14fe405891b0022) (w 0x21c26889191031 0x19b43d584e31056 0xf2429b85590fc6 0x7a415081f10566)) (q (w 0x5dc307864b0c82 0x1a0429f81ab0afe 0xae43e180cb0b8a 0x1a2441785d10b9e) (w 0x4648d80111016 0xf2c18f88db095d 0x13ea065c55f0582 0x14ac41f417788da))))) (q (q (q (q (w 0x1bce72785c28a7f 0x1f8a20bc42d082d 0x34140d5473984ba 0xa6c6198656919b) (w 0x21448a845e8caf 0x236e008868291a7 0x237e3d58e3d1059 0x23863328e550355)) (q (w 0x239e41786891015 0x20b441887530fdd 0xd9c0d549159056 0x32f4591491f86de) (w 0x165c2958830924b 0x1ff441682091056 0x25f6167880292cf 0x1f0a4c3c01114e1))) (q (q (w 0x384c48a495792ae 0x83410286f29333 0x26ae1fd8666841b 0x2a524f0cd730fc5) (w 0x784046801508e2 0x1e1c45482590956 0x1d7c3ac86e70e5e 0x246c32a820912ce)) (q (w 0x14ac1bb88e70bce 0x20ac1e8882d1062 0x20c432088ce83c3 0x246c268881f0e62) (w 0x1a462e48cf9032 0x2bf24fac22b12cf 0x22f2503c6410ce2 0xc1c06b81ab06be)))) (q (q (q (w 0x266448d890b0c52 0x246c32a8667066e 0x336c2ec85db0bce 0x1ff447385dd0fc6) (w 0x259e4b38cac9333 0x259c65e8e111645 0x239c2ec8a070ba2 0x1fba4b3c0111236)) (q (w 0x12ac39a86fd1902 0x18a450282c108c6 0x266419b89671216 0x442e88a070cce) (w 0x336c2ec891b09a2 0x20ac40c83d10bba 0xcca4b3c8e70bb6 0xe4459181430e9a))) (q (q (w 0x17640d281e913ea 0x20ac40c83d10bba 0x1d3600888e70bb6 0xb040a18b3b0311) (w 0xe341c880951333 0x14ac3a681ab047e 0x18d432086631062 0x246c2688bb30cea)) (q (w 0x176441685db1056 0x259c47385dd0fc6 0x1ff452881e08e9b 0x259c30882790e9a) (w 0xfec2718819119e 0x13441e183c507ca 0x176c4158cdb1236 0x17743f185d9105a))))))))) (q (q (q (q (q (q (q (q (w 0x1c5a0f0c8e711b6 0x151c1058093079e 0x1b9c3c3825904ba 0x1dcc3af875908d2) (w 0xf9629584090b2a 0x1d3640f88ef0cf1 0x176441682d107ca 0x6d413c85cf0836)) (q (w 0x17743f185db1056 0x10f42ca43e591ce 0x21cc4c2825d0a8e 0x186c3bc87750dce) (w 0x24fc3f781b507ca 0x20ac29585dd0fc6 0x239c2ec882d0bb6 0x10243a643e584f2))) (q (q (w 0x186c3ba89850b2a 0x14ac30883e50582 0x198c1e488310b9e 0x18d432586410cbe) (w 0x20b42ed882b1236 0x78447388db0bb2 0x233c24b8bc287cb 0x19d42e78b0b0792)) (q (w 0x246c00881e107ca 0x20b42ed882b19b6 0x78647388db0bb2 0x246c308865f0ce9) (w 0xf960f085bb11ce 0x125e0da82cf0ee1 0x82424b8a8f0fdd 0x14ac13c87e30ffa)))) (q (q (q (w 0x96a3a6c82b1062 0x186c3bc86e71306 0x9e447382c11dd6 0x206427189788eb3) (w 0x1c1c201881f08c6 0x1e1c2cd8da10c32 0x1b7c370898912be 0x24fc3f781b504b2)) (q (w 0x17743f180110eb2 0x198c326863504f2 0x19d432088310a56 0x246c0f085bb07ca) (w 0x176441685db1056 0x2c8a3acc8e711b6 0x198c3a6875903fe 0x176441686350c82))) (q (q (w 0x193447385db0bba 0x7842dd83e50cea 0x201a3a6c91b11b6 0x1de437388891306) (w 0x24fc1608eeb0c36 0x198c418852b0e9a 0x19d431a864d0c82 0x7842dd83e504f2)) (q (w 0x1774415882d0fc6 0x246c46d85db0bb2 0x180446d41e191ce 0x207a1f2c1e111ce) (w 0x174c41588311036 0x239c48d8d19148a 0x2c34415474d888e 0x165429488cf0eb3))))) (q (q (q (q (w 0x102422087231312 0x2e2c4168447103e 0x1d342fe85bb08ae 0x246c58484df1032) (w 0x239c26887e107ca 0x12445c589e903c2 0x239c0088b0908ae 0x1de21f2c1e10fc2)) (q (w 0x18d429586191116 0x19cc41684630286 0x44565850d184a 0x20c422e8433183e) (w 0x246c473846116b6 0xf9460a845c8e47 0xf960f083f50fc2 0x16ec2fe87310eb1))) (q (q (w 0x20b426f881909a2 0x115c5c589e9103e 0x18a441880110fc2 0x78458484910932) (w 0x2c244e1891b11ce 0x14ca2fec8e703c2 0x115c5c585fd130e 0x239c1f289830bfb)) (q (w 0x17f40f043e583c2 0x34840d545fd91ce 0x239c48d829b0542 0x1cc4359860a8e63) (w 0x17742fe845d0866 0x1f841fa83e50fc6 0x78648d88e703c2 0x1fa21f2c8d104bd)))) (q (q (q (w 0x1ed21fac7bd01e6 0x2f5473a44338fca 0x1ace1e584448bfb 0x14ca1a5c2cf0695) (w 0x3c446947318a92 0x1d666a686648e9b 0x17144f44771947e 0x14ac3b948078b9e)) (q (w 0x2acc332882b0c6a 0x20b42dd83c5090e 0x78448885371062 0x106400484031236) (w 0x199220cc5c50b9e 0x19e23b9c91b03c2 0x34a4241481b8a36 0x298454c44838c96))) (q (q (w 0x2992467c5d90b62 0x297a468c4411226 0x143460784030286 0x4404a89e091a7) (w 0x2dcc30848db91ce 0xab415988e092cf 0x14641e4857d12ce 0x784473891b0a36)) (q (w 0x15f4756896691c3 0x246c28d85190792 0x261e47081e111ce 0x179c59189150ff9) (w 0x245648d865511ce 0x26943e88f370f6d 0x5244af87870d42 0x1b7c37086e501d2)))))) (q (q (q (q (q (w 0x824454870d1a36 0x14ac46d81e10022 0xe344cc83908f6f 0x24541b087b70ffa) (w 0x2d5c31a866d066e 0x14ac4c381a9047e 0x443f18a711056 0x20b4418851d11b6)) (q (w 0x259c13c89111186 0x146c28c83c90afa 0x1eac0f088e71236 0x2dcc63847b791c2) (w 0xf242be87b70bba 0x784473851b0a32 0x22c440c47b79236 0x6d446e80e901fe))) (q (q (w 0x246c6f983370022 0x1d361e8874c8fa3 0x3a423184b508bd 0x1d3440c84cd098a) (w 0x1f443f783610f86 0x177441587e30a56 0x3e3c3058d19105a 0xfb448888310022)) (q (w 0x1eac33286351be6 0x239c2be844708b2 0x1a0a25ac1e11236 0x199433884b50c02) (w 0x14641e4857d0f6e 0x239c0f080110a36 0x294c57e44b59236 0x441e183c506ea)))) (q (q (q (w 0x239c0f0891b096a 0x174440d83c886eb 0x2c6433281ab0c96 0x239c0f0891b1666) (w 0x14d42e987228c03 0x18042b886031056 0x239c1ba88d316ba 0x12d400888db1236)) (q (w 0x19044c645d3888e 0x20ac5f7850d147e 0x1c9c2208c790806 0x174c3f78b7b0d7e) (w 0x239c0f08011088e 0x128c25a88db1236 0x230c2e78a068ba7 0x28fc2bd857114c6))) (q (q (w 0x12c454e84448c07 0x1af435f872f0e4e 0x29ba391cb7b01fe 0x143460784030286) (w 0x1ede2e28ef28e9b 0x22243e8c1430311 0x1504201874f0a22 0x1edc416852b0716)) (q (w 0x1d345ae88310a6a 0x1fbc1ba86010ac6 0x180c41583d10e46 0x239c0f084a30ba6) (w 0x12d400888db1236 0xf2c201844486eb 0x3a40a184cd0a22 0x2224393818b0312))))) (q (q (q (q (w 0x20b21c5c7790eea 0x29c4415852b1836 0x239c00886190a52 0x118c623882c8ba7) (w 0x353441585350f6e 0x239c33683170afa 0x440f088db0716 0x19dc32088310c6a)) (q (w 0x246c25a83751032 0x118c20c85d28c03 0x19e42e788070792 0x190441886010cc2) (w 0xe2c33b86350c96 0x239c0f083751032 0x12d400888db1236 0x4fc0158ea286eb))) (q (q (w 0xfc46281fd0282 0x15fc59982b306de 0x6ac72a8676807f 0x236c5bd87ee827f) (w 0x246c47381e11666 0x207c204882c8283 0x31e422284471186 0xf440a086bf0e4e)) (q (w 0x239c2bf837511b6 0x2cdc29b41419236 0x15fc48885db146e 0x20640a0882a8717) (w 0x784473891b0716 0x62c48984448283 0x1fbc41680ef0812 0x2ac43e183cb103e)))) (q (q (q (w 0x273c336864b06de 0x236c0088141166e 0x15fc4888b3306ea 0x50648d81e111ce) (w 0x5044738db7027d 0x11b45588818827f 0x1d6c5ac882c8833 0x1dcc2be8aad1262)) (q (w 0x207c46d891b11ce 0x12d609f851706ea 0x24c45e4875b1059 0x236c4738aad0792) (w 0x192c28b8375103e 0x12d432681ab027e 0x28022e9c1411236 0x3b9c29484030832))) (q (q (w 0x176466588cf1572 0xdd440f81e10022 0x19c432586350a2e 0x50432681ab027e) (w 0x15f425a86411062 0x1066473891b0ba6 0x206457b8cdf12cd 0x20ac2958a0108da)) (q (w 0x18d40f0801114e2 0x20c40a0864d0356 0x190447385d30afa 0x50c204891b096a) (w 0x20b43ad81570ffa 0x236c09f85170832 0x24ec008c375103e 0x1ff43a287d4827f))))))) (q (q (q (q (q (q (w 0x1fea0a0c0111016 0x7863618d270852 0x29721bac5c516a1 0x323a20cc5b10856) (w 0x19e2214c5dd0536 0x1e5a215c5d11792 0x33fa25ac61b1296 0x18061af85d3837e)) (q (w 0x180e51e83ed0aad 0x163403a8d570ab1 0x23dc13a47238d02 0x216c4eb474d8d02) (w 0x1ccc25847739112 0x63425484448f6f 0xa1c53c44a98e52 0x206e6258794900f))) (q (q (w 0x353c4ef865b076d 0xccc59e866c8cb7 0x636450818c9163 0x2272450c9af0cfd) (w 0x234e35088cf8022 0x183a46dc36913ed 0x199246ec5750bb6 0xa5c64648e18a96)) (q (w 0xa41f048e7842a 0x245602c84ee9227 0x161e33285870cd9 0x190447d8b0f1e65) (w 0xa1c3a1889a8ccb 0x9cc01382708e87 0x246e04a86f0804f 0x14644cb496783fe)))) (q (q (q (w 0x265e06b82f0930f 0x2492403c689100d 0x294449249999956 0x1a524d2c23f048e) (w 0x178453d469585f2 0x103c48349af8446 0x6546b849078b96 0x32ec0b285269387)) (q (w 0x28064fd867493eb 0x244a502ceef1929 0x237413a855b07da 0x244e2ee85750386) (w 0x2272503c3131d89 0x17143b64a1b8e52 0x1db67778cbd12a6 0x19dc316811719e1))) (q (q (w 0x28963248117871e 0x10244504a3785c6 0x28e6584860e9143 0xe3c31980d31bd1) (w 0x292e5848610947b 0x124c28280d50909 0x29862018440890b 0x13ea533c3631211)) (q (w 0x8144ad4a6d8812 0x6241c280510026 0x1bfc44e86a11412 0x21446842058f2a) (w 0x1c6e50d871a91a3 0x29be22684490e3d 0xee453ec1f11c55 0xf443cd4a838776))))) (q (q (q (q (w 0x8e4180895a950b 0x2ec09081e5001e 0x3e0c581230762 0x143a05dc3b90021) (w 0xeda090c50d02ce 0x17c1374123859a 0x59e084832b1846 0x2f1c40e8cc91919)) (q (w 0x187c31a846308da 0x1e5c295894b0c36 0x37e441280111076 0x14d40b280671a9e) (w 0xb041928dc11082 0x301c1c688990016 0x29dc0e68837037e 0x85449a41e58396))) (q (q (w 0x21ba180c1bf03ca 0x6c41a6881d09ae 0xc3400888111086 0x35dc77e800b0c6a) (w 0x6ac11087c919c6 0xc04111821504c2 0x7960e581bf03ca 0xcca180cdc31bed)) (q (w 0x1cf40bb450d83ca 0x314444e8409103a 0x20ec0a18165104a 0x21042f185e114ee) (w 0x1b3c0048005137a 0x32943dc4a8b83ca 0x8842868a8b04ee 0x36fc1c847b983ca)))) (q (q (q (w 0xb6c3dc801111ee 0x143411081e5066a 0x33fc4738d028f73 0x24f40004a8b8d02) (w 0x79416d88f71516 0x2992520c1e51482 0xec43858849112e 0xcdc008827104f2)) (q (w 0x79438880990f62 0xb94005850d05b6 0x2a3e52088110f72 0x186c18184210c79) (w 0x14ac1d685970b36 0x252c38989850516 0x1b2433f8a79106e 0x370462b81db0f2e))) (q (q (w 0x88c10a883b0a6e 0x2643d88a8f03fe 0xb6c16088410e22 0x443dc82e50016) (w 0x143419b8a411022 0x381a145c1e5137a 0x7944de828b0bc2 0x2a5e03f8188951f)) (q (w 0xe446fe814304de 0x22743508a8f042a 0x7944de828b0bc2 0xa2e520801105b6) (w 0x2641c88f110f61 0x1a8453c827904de 0x29044088011113a 0xd7c0d58215066e)))))) (q (q (q (q (q (w 0x2c16d850d0516 0xa2e0f287b905ca 0xcd2286ccef1bd5 0xeb20f2c1e50516) (w 0x1a84385800f801e 0x21ac504804f0d6a 0x2044008893b113a 0x9bc110811e8517)) (q (w 0x24ec26b807f103a 0xca419b80e90516 0x440f881e5064e 0x6ac3e4884306ae) (w 0x88465e47b99e9e 0x207426b828a9483 0x1ee41a88a41023e 0xca419b80e91086))) (q (q (w 0x3d3c3e481e5064e 0x8541c643299c26 0xca60f283270652 0x5ca3dcc0111411) (w 0x5ce195827700be 0x17c13788f70f71 0x9ba520c3910286 0x290461180251bfa)) (q (w 0xb6c19581730bc2 0x3a41c688990722 0x14cc4ec417383ca 0x88c57f81cd01a2) (w 0x4142b54a8f8442 0x94611800b023e 0x47e0f2822104d2 0x135c408834d0515)))) (q (q (q (w 0x444134c7c9103a 0xb6c61188f70212 0x210c0748275065e 0x47c0f283290442) (w 0x6c4134411f82e6 0x72c00581050602 0x88442180e9023e 0x47e0b981e50652)) (q (w 0x47c1358e07065d 0x5cc1118215151e 0x150208fc32903ca 0x2a143c384d11352) (w 0x5ce1e8852b0f2e 0xb9c57f80d10c65 0x256441b81731082 0xca40f280e90bc6))) (q (q (w 0x1e0400540d1823e 0xca40f28ddd151e 0x73462d8c9c84d3 0x7940748173106e) (w 0x14dc251811f0652 0x20ec06882691082 0x3460f28b3f103a 0x88c3c082650015)) (q (w 0x342134c1e50bc2 0xcba068c2690022 0x794611800b0602 0x37246e042698652) (w 0x353c134802b065e 0x34408f832903ca 0x47e008879481a3 0x79407482211481))))) (q (q (q (q (w 0xca419782db01a2 0x344110838c84d3 0x34613481e50656 0x79641281571005) (w 0x9a60088da31279 0x288a135c6131655 0x14740cb428b859e 0xca62d08cac8603)) (q (w 0x35ec0d381bf1515 0x196a26bc68111ce 0x85472b465b86a2 0x1e063408d4f052e) (w 0x1e040d5829d09ad 0x25c400544d78cb6 0x1b3a32dc6811aa2 0x2d943da481d837e))) (q (q (w 0x29e44af834d0c36 0x1ebc3d6852b023e 0xb424d879f124e 0x7d440e800b0dba) (w 0xb943d9865b04f2 0xcbc57f83330582 0x126e0df87a70022 0x103434b823d1dc1)) (q (w 0x3ac2cb861b075a 0x26244af870b1e06 0x47c435852b1276 0x190c16087b30f5a) (w 0x3467d8335137a 0x1ed43cf87a70022 0x2ca2006c7af00fe 0x340058aa30ad6)))) (q (q (q (w 0x1c440ff82210446 0xd74652835f03e2 0x1a0426b849b066e 0x360df81db034e) (w 0x68a24dc2091899 0x26dc34b8383072e 0x62407a80fb0116 0x1b2435188891412)) (q (w 0x62226bc3a50022 0xce419e83991d96 0x29e43c8888901f6 0xe9400886c91276) (w 0xe0c1cb86928ad7 0x3c8a321c1831d32 0x190c504889f1d06 0x4436486a3136e))) (q (q (w 0x22c0488643874a 0xec42b58399067a 0x44435870b075e 0x8e4102456b874a) (w 0x3d42b584d70342 0x443648889030e 0xde41d641a1874a 0x440ee81e3063a)) (q (w 0x1e344a741dd874a 0xbc2102c00902c6 0xe441c78e670db2 0x196e28e8dd489af) (w 0x1e3676f81f51185 0x21623cfc1ff1c71 0x224240ec33f01de 0x88c2f0827303d2)))))))) (q (q (q (q (q (q (w 0x19dc4fd8b229083 0x27ee0778e6a9353 0x2ecc32685cb0cdd 0xeac5bd466f86ce) (w 0x1f8476343ab81fe 0x2a2e2f08ce89483 0x282a25ac52b0969 0x38ac79c800d0022)) (q (w 0xb6c4b8874d04ca 0x1e746c5832b01d2 0x5ea006c3270d02 0x2c46ff851d02c2) (w 0x2b428e8d4482f7 0x2b6157817b0332 0x20ac40c89190f85 0x2824115889682f7))) (q (q (w 0x99600882bd15c6 0x2ea215ec9831275 0x1af40ff872f17ca 0x1f8c04a818b0de2) (w 0x13441328b81032e 0x2b4293426584f2 0x362c0d281fd04ca 0x2b61fd8df30786)) (q (w 0x19e405881710331 0x38ac12382450722 0x1de16d8b9300ee 0xee44e287a5032d) (w 0x2c61178f2d076e 0x1ee2132c5010a4d 0x4479347a58286 0x1de0d580770162)))) (q (q (q (w 0xcac07482e7015a 0x3400f81111b16 0xf1407283271be6 0xb6c172879d0212) (w 0x19b42c18076815b 0x7c6c580e9015a 0x4241938df3001a 0x31f203bc2db0f3a)) (q (w 0x376c4a640ad8022 0xb9c1db84d71702 0x2b426bc2db05ca 0x34193810901d2) (w 0x1f8c3ce81110a4e 0x7d40d54897801a 0x32cc1db8d5b1233 0x4435e872f095e))) (q (q (w 0xb6c1e88c7d1cc2 0x14d4193810901d2 0x20ac40c82e70222 0x1f8c34088970222) (w 0x20aa006c79d001a 0x2ab40b44897925a 0x24b65888af511de 0x20c440c8b9d103d)) (q (w 0x14dc49681aa929b 0x342b08cb90af2 0xb94173868100ee 0x1e74016832b05b6) (w 0x8bc3d28afa801b 0x9342f2407794a6 0x26342cf86728f4b 0x1452287c50f0a22))))) (q (q (q (q (w 0x37c424383910b5a 0x141c59244878a1e 0x19da287cf330ce2 0xe2428786791e26) (w 0x10bc33c4487890e 0x15742bb88ef16e2 0x1dc24387a50a6e 0x3a417282e70d06)) (q (w 0x44408483270656 0x1de3ce800d005a 0xb94173848709ad 0x1ea4137442f8d06) (w 0xb6c173889111ee 0xc9c6c5832b085e 0x343ce81110212 0xb9c5358afa885f))) (q (q (w 0x3408880e905ca 0x10bc3f188910022 0x1e746c5832b00ee 0x441a74077864e) (w 0x20640b9882c869f 0x1a0c2f1882b1062 0x441a787e31122 0xc9c6c5832b01d2)) (q (w 0xb9c006879d0222 0x13444af8b9e801b 0x20c0c58a0f0d76 0x1f0c40f87ab08da) (w 0xedc6ed88311032 0x1dc07482c10fc6 0x114c084811105ce 0xb6c193879d001a)))) (q (q (q (w 0x50c11787b8801b 0x1eb203bc1a514aa 0x20c3d787b3096a 0x8bc00882b3027e) (w 0x173c22b8610827f 0xff409789a3008a 0x4fc3f1404583fa 0x199c31a80450542)) (q (w 0x1dc0d5857f1666 0x3a416d82e70582 0xc9c00680050656 0x1de2ed8c66808b) (w 0xcac1738537008a 0x104c5c58316808b 0x262c2e28b250a6a 0x341738045044e))) (q (q (w 0x2c3c08a4045864e 0x31b4411412f9616 0x31b43ec413f904e 0x4fc0a587dd02e7) (w 0x1f5c0a58820827f 0x47c504895f027e 0x59453b413f8022 0x12a0a5c00d000a)) (q (w 0xa64025434f853e 0x9bc575834f0356 0x34110832b05b6 0x29da0a5c0450296) (w 0x34002814b00be 0x130c4c785348297 0xb9c65d80631bf6 0x4540a5800d0656)))))) (q (q (w 0x18e172800d000a 0x1f8a0a5c4950911 0x114c3f1406380c6 0x4fa1a7c32705b6) (w 0x59c2f18bc70c6a 0xb0453b868302ca 0x18c00280e905ce 0xcac3678cbb0442)) (q (w 0x1141a787e3001a 0x18e3f1800d15d6 0x1a0c0bf805901c9 0x2cd42c185e5155a) (w 0x13f8cda 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117014766332076160),(1,220453289410566),(6,9187320822455002652810),(7,53174921293828390166853875138845392906),(8,1572993),(12,15975456864322124636174),(16,133605495619799),(19,71939572589096243238879400),(27,46528334626506628647457288874960748550),(30,106113409359929),(31,616566985314505794458559389841),(32,9187573055373639557289),(33,4888595568657767060404891605606545),(34,9187564019034172579991),(37,1080992568060379280),(44,14966702233),(45,8228090131721684828175),(48,133606770819253),(49,9187320822455002652718),(58,8523413698179507732623),(59,1121528813870399654),(61,1116995524207419546),(64,10035389090457605701639),(78,11678122127),(79,117659959230615),(86,12885286934),(87,69521425977625283500105928),(88,5050797892688501344873469858480272),(90,3894658449575589667846926940340358),(91,1121528813870252205),(93,12349341825),(101,39549238965611698111415454535896195094),(104,1080966727188471920),(105,133605830647955),(110,55616380669045303061651592),(111,65288783476248604570755222),(112,8670987650769452613770),(129,25993897478173524536410118),(139,1099011914104004786),(140,11806425149669825175577),(143,3408064),(144,67103500542408130997485714),(145,8855306451275885166736),(146,981887535050621074),(147,67404514350054094482522262),(148,601709892007997355495731306630),(151,9187455941986816770182),(152,990911227583766667),(157,70374851567663),(159,186345845874083342201101330425740627284734338516795532),(160,1441257446358351928),(162,224852074258438),(165,1103514964244193426),(172,684577933377265702),(181,119859250946183),(183,6899906535768945041547),(185,916146356987535491015058538524),(187,12765664862997775466522),(188,16175030477),(189,1035945572240654350),(190,15973335193),(194,3800425643781877055505),(198,166577756618766),(207,72844311567401956903420048),(208,3947895998188907462682),(209,222104838832168),(216,968376736571383955),(234,1121530461996646552),(238,792375319292005981896594251817),(239,1121528813870252208),(240,981886983818182678),(242,1080983769819512859),(258,1053964373293752467),(262,277331515976455218006417620998),(263,17531121683048928624328710),(264,32038452888361113923944458),(276,9187519004481060266153),(279,16712081601),(299,136904768684089),(306,122610379309211),(308,136355683606657),(309,136355616497779),(320,1121523313292009641),(325,4722884429266077171738),(327,11806492734451232350225),(347,7084382987553988771984),(348,1121528812058017945),(350,79173427519510),(351,8634112159971199967296),(358,1080963428250927248),(364,34456525915544701768908806),(366,828762948898177171),(368,102816485163155),(374,133603213631627),(382,121510666248348),(383,1071953479747092526),(384,995415924977893520),(386,126034796609696959604080660),(395,1121528813870317752),(404,1099009716624121994),(406,1932092624492609558),(421,284752808613771781502900035606),(442,132506923442376),(446,91276150149420264703877134),(453,1121528813870317737),(462,69520318997290987234385962),(463,183623811121199),(465,2250764014361208225820),(468,1121529912375287977),(469,391858252256043022),(479,1058468522676854957),(480,216059672625224),(498,1508731716511252494),(501,134705141162158),(504,616566683599766903093516771478),(505,7416487435122425118868),(506,7084369463005371957271),(508,69521130654015936266649614),(511,120958292951208),(512,55011732994507992415272974),(514,3357685765020355543046),(517,596759038619039029267589882026),(520,1040455773703315625),(522,1058470171944280203),(523,121510666264714),(524,8781713157805590659281),(527,1630361895557636173),(530,183624683593798),(532,132503701938349),(533,132506923409581),(537,9150233614644098236432),(539,8154384215269987958920),(543,75264561364439886183399594),(549,544997681681326127),(553,106115221586095),(554,13577902583087346016304),(557,75264561364439886183399599),(559,19193315345),(560,14295900304),(562,27506272503542194532073478),(567,1085498363892015185),(571,133605092925618),(574,8486488680434569994374),(576,1094498968963309715),(577,5050926655077014360775516145475784),(578,121510397894811),(582,1094477525533565062),(583,931043344366741608341088698420),(587,2353044271366085089298874074783786),(589,4722848400468588486694),(592,134702188167317),(595,106114617417881),(596,129667846083137943130816526),(602,4722888963655520280626),(605,14564253847),(608,8670987648018593210524),(622,1085496718316282025),(624,119311441690777),(628,8855274904080005603375),(630,136354006221005),(635,96723215973969597569703984),(646,9150675063626861584556),(662,7504788693721075031186426613301288),(670,13577853039093062697008),(671,9150638968851158327395),(678,104576326562183575138156550),(679,100953497265085985509793806),(693,35738087776304),(694,111829918476942290041921591),(701,1121528813870317781),(707,75264192533143952200892568),(708,72544146395566073649102998),(709,74962293209714411527602344),(710,74962256325246109491724454),(712,1080990361923018823),(723,15906463915),(724,12323073621713641725966),(725,8523224524998146662417),(732,1085490120441069741),(735,6899911046516069245103),(740,9150670557278186627245),(745,8228076619823022727337),(758,106114483200145),(762,10552618593926716547119),(766,1116998272919207993),(768,9187482952041386860713),(769,8781695141208057888977),(771,3209999211993493815325),(789,1121515066753458342),(791,1094498969097773234),(798,4132561606655254822952),(799,112443752355270242096021554),(801,160950038792278780000107315206),(807,157234122432526),(811,8892402627794412347534),(813,999919527357014173),(814,1085494517279621265),(818,9187573044927205572792),(821,1121523865061097589),(823,1121525515402256537),(831,3473536),(837,213856219643910),(838,38690090808156164995727385),(839,216055242899462),(840,147885521977350),(841,213308745809960),(842,34456636623030742931537938),(843,222652312666118),(844,224851335921670),(845,224853617901608),(846,3449143),(847,38689795660247138023440432),(848,3514655),(849,3547451),(850,1878130793093087291),(852,216057524879400),(853,4722848400468722704410),(854,4243142982560129671197),(855,3514641),(857,183631797108750),(858,3514649),(859,8929061901823307538601),(860,1117012566838542363),(864,8590147598),(865,2351232),(866,218256548134952),(867,220455571390504),(868,3539072),(869,1121529913650503862),(870,8670811988390934077609),(871,1004405532986228875),(872,32038674276311596202786826),(875,218258695880776),(876,136902151168176),(878,828762948495417479),(881,4722830383870988599310),(883,3547439),(885,8892402600856377434251),(888,216198623455789070),(889,33853944681715447718035462),(891,16624574910307145563291670),(894,3547447),(895,3416379),(897,1059731987519132603201716969498),(898,13208332681418425950255),(899,13208332681419566800943),(900,136355885244595),(902,216198623455789073),(903,1072111387911986405949902807054),(904,71937986182618902122774670),(905,3547457),(906,999917878962176135),(907,3099395317538511470598),(908,4722776358269995270214),(909,4722848424660730306640),(910,157240564826126),(911,224306009833544),(912,3023183),(913,614090803558139192279955792038),(915,3481935),(916,3514703),(918,186368428949510),(919,3449175),(920,131407344902371),(921,3514711),(923,86747548829283254440157198),(924,1360182748199043086),(925,1085495067505336493),(926,3514715),(927,1094507216441450673),(928,8781690607368437637255),(929,508942495779250218),(930,11806492703664504242205),(931,70370489188366),(933,29058318350),(934,8228117150570334437518),(937,2434173912501107104681488659439663),(939,2973999),(940,75264635318068610969821394),(941,481935743770640398),(946,62126769537071),(947,73148720008355276995772572),(949,10552406893410900205585),(950,8892172918375295860908),(952,75264635367608206870896850),(953,1950161454934712345),(960,8228117154419162079405),(962,3449209),(963,3449191),(964,71939720181063231424790694),(965,1878051077896093722),(966,132506923434153),(967,576496490189807633),(968,70373106745392),(969,1445686270402904086),(970,3408000),(971,3440768),(972,7626800101776549144912080545464376),(973,576509136654090262),(974,842273747645841542),(975,6309146801864008130574),(976,1085494518957400233),(978,1080995317913796655),(987,1932092074401251350),(991,117659959230487),(999,981886983817609243),(1000,19194404878),(1001,896339318646545811890508259356),(1005,1080966175620202523),(1008,14832836817),(1010,66524816007216),(1013,8486186851289478258711),(1026,544755279586692096805764759696),(1027,62126769504303),(1035,981902378725490711),(1037,576524531696025650),(1038,4722659247085215490062),(1054,39549279527957141547062042993867686055),(1056,1058448728514699406),(1058,1094495120404390089),(1059,95667176218673),(1060,3383583),(1061,2629919),(1062,132504104575136),(1063,2941231),(1064,136354877808745),(1065,8781492448434473517195),(1066,157236270161942),(1067,12550594707),(1068,4722659247634971279374),(1069,12550815771),(1070,12482994203),(1071,9187573047676051587223),(1072,3481903),(1073,3383599),(1074,1288077326143430681),(1075,13872496542763753201752),(1076,1035947773545725979),(1077,3383424),(1078,71939720181062681064751242),(1079,576527280542253112),(1080,1058442681200550027),(1081,3481959),(1082,4722884455657577693222),(1083,824256599686439062),(1084,3088512),(1085,544999334170386520),(1086,4722884447410435317786),(1087,38688024574640084908064782),(1088,824258249557745814),(1089,74962367014719950362837190),(1090,136903694672053),(1091,576522881690370096),(1092,3547423),(1093,29058351118),(1094,70374851567630),(1095,4021867631414115401768),(1096,1058448728514674830),(1097,11142297321521979711530),(1098,1004420377198420115),(1099,128658296430691),(1100,133603213631658),(1101,1441214007528063023),(1102,3506304),(1103,576491542320398358),(1104,576520133112717354),(1105,108205613165563492789141574),(1106,8191322754810601742471),(1107,8228225254555255160983),(1108,11142315338119512449038),(1109,1094477525801844870),(1110,11437526296992653131814),(1111,13577348635934796931113),(1112,75264192524140601371189414),(1113,606664070385780553419255578780),(1114,72846562326922064265871494),(1115,1062978716488294539),(1116,8523395679932774670486),(1117,20334198798),(1118,837771247731761298),(1119,16375980203),(1120,88521223381056),(1121,132506923630800),(1122,1121523864993988761),(1123,136905506832562),(1124,1085498367852429514),(1125,106115288629401),(1126,8892389088408227872910),(1127,3506368),(1128,43985431379985),(1129,2351296),(1130,75264598406561664846864536),(1131,120959232483488),(1132,4169256925423617753102),(1133,106114214764697),(1134,1085494517749383337),(1135,8633724794874150387759),(1136,9187577554025263595719),(1137,2547999),(1138,4722830383871055749134),(1139,1071962826737049773),(1140,8781442908839042203787),(1141,106114617548960),(1142,1040432131183337622),(1143,14832853192),(1144,1121530462063755417),(1145,136352327213111),(1146,136352328237113),(1147,106114953126063),(1148,213310893555784),(1149,136905506881720),(1150,12322934004626560786446),(1151,12550815883),(1152,842269349062525062),(1153,842267148361449518),(1154,8781708627814328426662),(1155,1058466322714157231),(1156,132504104665263),(1157,136905506963634),(1158,1094504467595583658),(1159,3416411),(1160,136905507012824),(1161,72846304045474636931391657),(1162,8228225255655572308142),(1163,16644055153),(1164,128105185681580),(1165,26391433527318),(1166,1085494517078286505),(1167,136901614207129),(1168,43985162911758),(1169,396364600662237198),(1170,1089973926577488042),(1171,1044962120432017583),(1172,1040432130981970062),(1173,13208413754460270542886),(1175,1121528812863299737),(1176,14631010331),(1177,216198623187353614),(1178,6899906536868456636566),(1179,74962293218737005958398120),(1180,1035930179346415643),(1181,8590114830),(1182,16644964481),(1183,8486331036855090684078),(1184,842274297670213779),(1185,1085498366644265136),(1186,3481969),(1187,1116994424628682904),(1188,11806492703664302841873),(1189,3449203),(1190,73148055830925404667265046),(1191,8634076146023963771018),(1192,8486484158686758821927),(1193,102816753819802),(1194,101716906614956),(1195,45943424306368812276899857),(1196,16040878255),(1197,1918659564040838266886),(1198,32340684347767820887670790),(1199,3416435),(1200,11142315338119445266446),(1201,1612380482732572742),(1202,828762947891413043),(1203,94011465785366),(1204,1116976274834137143),(1205,11585073225236054728730),(1206,1071985919098314891),(1207,1071985919098216587),(1209,15828396406213748391958),(1210,102262299353139),(1211,1802357),(1212,999919527894008008),(1213,8191340775256492564627),(1214,8855274888140710928435),(1215,14765433011),(1216,1121529913650462902),(1217,9664061455),(1218,3481963),(1219,16711901397),(1220,3416427),(1221,132506923581610),(1223,1121523314097250473),(1224,8781438401940410212494),(1225,1085497268072218825),(1226,8892389113697733558444),(1227,1089987120515678387),(1228,74962329882513531613905069),(1229,1094495120404332698),(1230,999917328870465671),(1231,121510599164104),(1232,1040455773166362759),(1234,9187320823554715820205),(1235,1116998273120706712),(1236,1089992068653564074),(1237,1121530462198112440),(1238,9187577558973267247304),(1239,96722736381154323641933880),(1240,1914056233065988110),(1241,69520134534379144305860742),(1242,74962330125735402235445422),(1243,17833685210871661313736710),(1244,9150454355355659141272),(1245,8539496120686536751460355525763110),(1246,1094477526070509718),(1247,136905573728361),(1248,1094477526070542490),(1249,106114617385105),(1250,8855504605810728960144),(1251,133603213631642),(1252,8966117539351138853014),(1253,133605831188693),(1254,1121530462063894697),(1255,136905573990569),(1256,999917328870744214),(1257,819750799357165583),(1258,73450729886136376067539078),(1259,157236001456153),(1260,1094498968359362743),(1261,828762948898070675),(1262,414381198463688726),(1263,106115154436265),(1264,16175054894),(1265,576519582350270546),(1266,1071983718934585510),(1267,1099011915513651410),(1268,8634076146574324023500),(1269,252231819058135054),(1270,133605831123122),(1271,7505387856700126030729720984199195),(1272,1085497268072095913),(1273,109413823348873),(1274,8670933587779829063819),(1275,106115221397657),(1276,1558304301117038621),(1277,4169256924874063339545),(1278,157234122432534),(1279,8590319642),(1280,129754922918058),(1281,1071985919098839245),(1282,136355684122809),(1283,59822521210098784730594229708680224808),(1284,8590147606),(1285,8590114833),(1286,391843957598208026),(1288,842272097640358027),(1289,70374851567638),(1290,1067482319538315442),(1291,1040432130579177622),(1292,100616656593031),(1293,2744448),(1294,576509136654090295),(1295,8966176068551625236614),(1296,576493741612089370),(1297,576493191252230170),(1298,1094492369746043058),(1299,8486502191785355919560),(1300,8929174493463661822102),(1301,130307900211400),(1302,157236001693722),(1303,13208413754460270772294),(1304,824256049930616982),(1305,1094477526070583435),(1306,116010826260627),(1307,133605025603765),(1308,8892402627796895400081),(1309,1121529913046130869),(1310,73450582465323218702393522),(1311,1121530463808970968),(1312,1085498366912831664),(1313,136905506963666),(1314,136905507045596),(1315,11585037213481465954351),(1316,1121529912375025817),(1317,8892393620597640659089),(1318,1121529911972389045),(1319,1558296054712582203),(1320,16712098028),(1321,16175161566),(1322,842273746907775115),(1323,8670969634171383144587),(1324,1396163716999209010),(1325,614076596982460083579682824349),(1326,8781713157805590659276),(1327,43985431379982),(1328,183632065593358),(1329,1121528814205984976),(1330,19193348113),(1331,1085473625216508057),(1332,101167352135815),(1333,10402922518),(1334,1558304301049856026),(1335,224307956056145),(1336,16175128798),(1337,2842752),(1338,133055739748507),(1340,70373106712624),(1341,792353563128780953340575490104),(1342,101716906614955),(1343,69521425950599285541626006),(1344,12953452601),(1345,106114953076896),(1346,576517383058546710),(1347,4243161010154053894150),(1348,136902151184556),(1349,1058470170803527855),(1350,74961592138866218083991577),(1352,8781442908838840983698),(1353,1666466560019808338),(1354,198463056855046),(1355,19194306586),(1356,8892402629447102709964),(1357,1121526064285843656),(1359,12550619187),(1360,12549775387),(1362,8781713157805590683853),(1363,1933405),(1364,1121528812796190873),(1365,16309256405),(1366,14832697501),(1367,13208337187767973240879),(1369,1085494518957662409),(1370,9187451429043555442842),(1371,58337496888945382551404692),(1372,1085498367919333575),(1373,1085498367919333552),(1375,16175161520),(1377,133605831139541),(1378,133605830860978),(1379,133605830877365),(1380,15839486109),(1381,1085496717980950733),(1382,16175161564),(1383,999917324843294791),(1384,15772475614),(1385,106114416091289),(1386,8781690634857973473415),(1387,1071983720075436198),(1388,1094495669891588250),(1389,120409074057373),(1391,968390481809039495),(1392,1932094823784398907),(1393,132506923507913),(1394,1396214294534086678),(1395,133605830910133),(1397,102816082534539),(1398,129205166907531),(1399,166029477404714),(1400,1540287703315832914),(1401,8633918497494803005611),(1402,129205167038618),(1404,1666466566462398514),(1407,1094477526137757862),(1408,71939646596776408078729384),(1409,71031291808897980798419078),(1410,111829881506892948957519927),(1411,1540294300318351379),(1412,132505379938449),(1413,136903762043084),(1414,75264524673637914204905686),(1415,136903761952921),(1416,15772385453),(1417,1121523865061171353),(1418,75264155666690047064072345),(1419,14765629613),(1420,136904768413877),(1421,16711909557),(1422,15772385485),(1423,15973703895),(1424,134156526633141),(1425,1089973926376145066),(1426,1090000867967975594),(1427,18438258805648117498970122),(1428,842273746773524627),(1429,136355684163757),(1430,1121529912375042229),(1432,102816619602074),(1434,1121523315305275561),(1439,118209782145162),(1441,8929264569304701395113),(1442,1121529913717514440),(1443,8892393620597372199057),(1444,1998957),(1446,1067475172176052429),(1447,1121529912576647383),(1448,15839404232),(1449,1121529911972421813),(1450,53199119357155448965939336),(1451,16376537261),(1452,16376537323),(1454,9187573055922657452232),(1455,73450729886136926427529384),(1456,819738705199775883),(1457,9187573055373639614641),(1459,1121528264047395029),(1460,9003105606937009897652),(1461,136905641001160),(1462,16376488109),(1463,1053945129424298158),(1466,1117022464725639347),(1468,1842034374364004401),(1469,157236001693710),(1470,911199133549191296853885198444),(1471,106115221397649),(1472,136902151168160),(1473,121510599155912),(1474,1071983718196101225),(1475,106113610752145),(1476,999919527893639322),(1477,132506923507916),(1478,1288079527045980215),(1480,576527279736946744),(1482,128654537875499),(1483,13355924648406880313355),(1484,14765629643),(1485,74962256325246109492125894),(1488,1121523315305160857),(1489,1121530463137489065),(1490,1080994218402029740),(1491,16712098012),(1492,12618662937388286410774),(1494,1058470172212813997),(1495,136903694680245),(1496,8855473083357954695207),(1497,16712040629),(1500,252231819058159630),(1501,16309256373),(1502,16309387445),(1503,2974031),(1504,576493741612023834),(1506,1085496717980688523),(1507,134156526633137),(1511,931005870027791523546487750760),(1512,102816082509963),(1515,1058448728716075162),(1517,224854087524358),(1518,1747432393037717551),(1519,222657211752454),(1520,11806492703664504217625),(1521,1819489987075645487),(1522,120409073991837),(1523,133605831155925),(1524,4722875425365424259089),(1525,129205167055002),(1528,8892402596457726746766),(1529,8781695141208057569449),(1530,133603213615274),(1531,11437823592292419944470),(1535,14765400237),(1537,1121529913046163637),(1538,1040428282691272873),(1539,12550750355),(1541,136903762042904),(1542,977399328853729337),(1544,31133049948863736691679246),(1545,1103514961828012178),(1547,8191327264457341853834),(1548,1040432681274695830),(1550,120960507846856),(1552,1094495120403939478),(1553,98416425255046),(1555,8966135548799832473746),(1557,8486502191235264069766),(1558,1094498968963571890),(1559,73450582456316567458594962),(1562,71939609680754869359984774),(1565,128655343083563),(1566,14832853020),(1567,601710798849949524908637053062),(1568,13873068499916429254744),(1569,31131758528153741401669642),(1570,134155050057884),(1572,16376357021),(1574,576487143736950822),(1575,11437499272096421175334),(1576,599232500440088165882096926854),(1577,132504104665261),(1583,74961592138866218084008086),(1584,599233709660938544266187636774),(1585,8929296117045101379750),(1586,126447528566823),(1588,8634058074443668545626),(1589,4722911480553876947000),(1594,134155385659603),(1595,1071985919098724522),(1596,1504258906229702670),(1597,13577380161131920097297),(1598,8590319638),(1599,126456051392551),(1601,10469466139),(1603,1085496717980688557),(1604,391843957598208014),(1605,8818534579561804955823),(1606,1071959527463968938),(1607,1071959527463968941),(1608,106115020071065),(1609,136355684114605),(1610,136355684122804),(1612,824256600088977543),(1613,1085464278964977830),(1614,8781690634858845749382),(1615,8966189605742276296870),(1616,8966189605742343676070),(1617,9150454355355390812312),(1619,1071983720075149383),(1620,995415378779332754),(1623,71937949244090909535092874),(1624,1117025214175502509),(1625,1071985919098577069),(1626,129207784300717),(1627,102816082665626),(1628,1089998668676251814),(1629,15772401839),(1630,102816753819818),(1631,1099011915781652655),(1632,7121285486749557293206),(1633,15503966383),(1635,833266548525547670),(1637,132506923630768),(1638,73450730043779953600913542),(1639,968374537145409671),(1640,8670987648018593210506),(1641,1058473471284658342),(1642,8929066406522781909138),(1643,1657386792259166225),(1644,134156593782961),(1645,16175194339),(1646,8486321992267675230262),(1647,102816216883354),(1648,106115288604832),(1649,134156526633132),(1650,9003092074696912765099),(1651,8855306452925152616608),(1653,8781708627814932406441),(1654,1121502421899878560),(1658,8781442908838773792903),(1659,6494042137350181625991),(1660,15906709713),(1661,1071953480082710663),(1662,1004399485672153223),(1663,8228076619823022727334),(1667,1085496717980590253),(1668,75264635363083714307678375),(1669,1103484724587069579),(1670,1067475718978773158),(1672,8781704123665549222057),(1673,13577348635934797389872),(1674,8781447412438468468878),(1675,599232499111769452597506064552),(1676,1121528814205984944),(1677,216198623455821838),(1678,136902151110825),(1681,1558304301117038618),(1682,9187564047073665196177),(1685,13355929156955920621615),(1686,1094503917571219657),(1687,13355960682153648021546),(1689,497712046973484638866670493838),(1690,1121502422369714342),(1691,9150404799260976144438),(1692,34759827421229969580310534),(1693,117657945710681),(1694,136349643120727),(1696,1085473625350766764),(1697,134704335896755),(1699,136353804386393),(1701,842270998598467723),(1702,8597218688323234226386),(1703,106115221545133),(1704,1071953480082833547),(1705,8929061902373466046630),(1706,8117342099539577962640),(1707,1071984816164249742),(1708,9187478466036227449016),(1709,1044952773643403353),(1710,8634098642579275219111),(1711,1094498968694833299),(1712,8228234248009272410280),(1714,132504104632497),(1715,106114953126033),(1716,837769592356388891),(1717,119311374590104),(1718,106114214731921),(1719,73146875099735434166681735),(1721,16175055023),(1722,13208386729564038815782),(1723,106115154485424),(1724,71939831077705953421156518),(1725,869295345209016488),(1726,129757339148491),(1727,1071953480082636839),(1728,119860794843274),(1729,8486502191231237406803),(1730,8228072111824878878862),(1731,1094498968694874259),(1732,74962293209700666021634215),(1735,136905507012792),(1736,9187573055373639614631),(1737,75264635363083714307678358),(1738,71939794188743396533059756),(1739,1094504467058622643),(1740,97318524297280),(1741,9664602193),(1742,1121523862846480534),(1744,1630361895557619754),(1745,133057081778349),(1746,981870491076845706),(1747,819740354534367366),(1748,995384038738034832),(1750,1053945129088696492),(1751,1040432681274704047),(1752,132504104657065),(1754,75264524642108318028071063),(1755,16175038637),(1756,1121515066954801321),(1757,130304678707373),(1758,74960485190085164005523606),(1760,842273747646120104),(1762,1071953480082612263),(1763,106115221545129),(1764,136902151102633),(1766,113643749955257346237980728),(1767,129205167063215),(1768,1099011914909573335),(1769,995407130629849244),(1771,8670811983992216232071),(1772,1090000867967713355),(1773,7121285486199533084817),(1774,1094477526137757831),(1775,6899911046515666509959),(1776,1117025762656280731),(1777,8191349782456284315798),(1778,1117021912755003565),(1779,134156593733809),(1781,9150675063626861543596),(1782,70730720759141332610760839),(1784,136904030462136),(1785,136903225057464),(1792,954879131560116373),(1793,1040432681274720431),(1794,8523238036351483216022),(1796,71939609680763665520074886),(1797,130304208887976),(1798,71335109688299976599650472),(1799,11437499272096421175318),(1801,136901614297260),(1802,1004423126850265222),(1803,70373710807054),(1804,1094495120404078731),(1806,824254950418882710),(1807,70374851567633),(1808,102816082665619),(1809,1085498367919325360),(1810,119857236893723),(1811,1288149350664855566),(1812,14630608971),(1813,98967926169768),(1814,128105185681579),(1816,72846340961487379959759016),(1817,131957100216437),(1818,75264524642109965081100456),(1819,69520318997255801788555286),(1821,1630433370859986986),(1824,1094502817254269129),(1825,1396163716999208998),(1826,6125438744705404038538038238920710),(1827,1288061932712206361),(1828,1094503914618151085),(1829,11806492730053185994799),(1830,11806492703664571342873),(1832,11437247068317056942099),(1833,118207768879242),(1836,842270996987723910),(1837,134702725259445),(1838,26391433494550),(1839,122610243788823),(1840,19193520150),(1841,10200997911),(1842,8855306450726129352848),(1843,1053939631262097546),(1844,1099011913835569335),(1847,8744797145060078903469),(1848,8781442908838773768327),(1849,601710797078850408706309669009),(1851,98967926202513),(1852,1040432681274515591),(1853,6863017558368784269427),(1855,1914089222441812010),(1856,108203104088588605979025455),(1857,213858971246598),(1858,1121530463808970936),(1859,106115154485408),(1860,8966135553199758000274),(1861,1035927981732978822),(1862,132504104591520),(1863,1071953480082833423),(1864,73148203436467520950984854),(1865,4827792911429812183138106617438374),(1867,1121529912375124149),(1868,213858702778378),(1869,1085473625216540847),(1870,1085496718316142761),(1871,1085498363892572317),(1872,8486484144393913065499),(1876,4722848401019082498074),(1879,14765367467),(1880,8117288054694580789395),(1881,70373106745400),(1882,97315369525304),(1883,4722884429816101527578),(1884,414381199000559638),(1885,14765465781),(1886,1085469777194246313),(1887,13872496542763753201720),(1888,132507124990128),(1889,8590147601),(1890,891425031574052344718489354278),(1892,767614100285683728870908674075),(1893,2176950012070290743302),(1895,136902151151776),(1897,1085497268072161446),(1898,109416974248172158869528623),(1899,16376357064),(1900,222654258888719),(1901,11142099159290017587238),(1902,950361788171845811),(1906,73451025250240728497700998),(1907,1071985917487882413),(1908,11585037196439035723823),(1911,15839207605),(1914,71939831077705953421156391),(1915,136905507037357),(1917,75264487744095128357609640),(1918,136905305702581),(1919,1094503917570941109),(1921,576519582752784426),(1922,1010267275345448851108805279782),(1923,7261399777570449922909246547361830),(1925,157236270161967),(1926,1062978719843737770),(1927,8929061902373466005673),(1928,19194404881),(1931,211692274780913678),(1933,130845172359183),(1934,8929093428670369226921),(1935,576510784042360857),(1936,11806492703664235683857),(1938,9187451442788792991913),(1939,11677990934),(1940,69521204589670402100478086),(1944,995398333932773533),(1945,9187577548526832779416),(1946,8781492448434943303822),(1947,157236001628185),(1948,8781474434036165386382),(1949,73448995856160250357997706),(1950,136903694655641),(1951,981835301805056022),(1952,1121524414548639913),(1953,74962293205222907937661128),(1954,132505916833992),(1955,132505379864733),(1957,589329584920792334981152489639),(1958,1666452816124330034),(1962,69521204589670402100715667),(1964,599233708074473546525510582444),(1965,102266997989527),(1966,1062972122304307378),(1967,1121514516997619865),(1969,9150404794861318774800),(1971,9187564038827797864621),(1972,1121517817948741785),(1973,9664725018),(1974,792356585258722914493996171311),(1975,1117013116661907613),(1976,8892402614602017669289),(1978,119857237680263),(1980,134702188298408),(1981,157244792987695),(1983,8966135548799832473751),(1988,252231818252861462),(1989,1085494517279613073),(1991,132506923376816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568226 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fc09785210261 0x69402e8ce30c96 0x2bb40ae8a550722 0x89c592405d800a) (w 0x311432f8cb90bca 0xf1c28d842d086a 0x172c65c85e48263 0x4c433b86790cbe)) (q (w 0xf0c1e388a70d06 0x4be002812f0976 0x66429280b90095 0xedc3418059022a) (w 0x2cd40fa81fb0bca 0xb942ea84390356 0x934006800505b6 0x19b467c804500c6))) (q (q (w 0x1b6405640b9864e 0x3a405c85d7048e 0x93416d805d025e 0xcac006804500c6) (w 0x2e619382e705ca 0x2c442e58f410355 0x192c33686790172 0xb6c02e812f0cd2)) (q (w 0x340228063049a 0xc9c17382e50656 0x4c611387668173 0x4fe0fa83b70159) (w 0x254416875b103d 0xe440a1816502bb 0x19a433881310a2e 0x17405c832b025e)))) (q (q (q (w 0xc9c0228063049a 0xb9c00682e505b6 0xe2409f8a548173 0x174097866d0172) (w 0x3a416d82e505ce 0x934193800d0656 0x1582006c04500c6 0x366c41740458986)) (q (w 0x207c43e881880bb 0x18e44ae40639062 0x3ac45786590b2e 0x1da43c1898501da) (w 0x2144435867f1412 0x1f0c417882d112e 0x16343f188331062 0x9a42dd85370286))) (q (q (w 0xd6c5028c9300f6 0x6943408337064a 0xb9c6d1878100b2 0x376c0588c9480f7) (w 0xb9c03d83b7048e 0x1e0402c81a505b6 0x24f415e87e280f7 0x33046ed80e9001a)) (q (w 0x277c1ab8db1076e 0x1ee03d82db0356 0x2a058c0f11031 0x29a447f80b990ae) (w 0x1ec1ad812f8662 0x4be03d812e827f 0xd5c1a887810355 0xd5c1a881aa82cf))))) (q (q (q (q (w 0x132c0588f168333 0x10dc0d6855300fe 0x35406989bd1366 0x65c7ba84f10092) (w 0xbf429181251b4a 0x325433c86471e62 0x7fc47f8d610cea 0xd643e1823f0486)) (q (w 0xd5c1a8838f1506 0x1ec0b38199071a 0x59c3f1813f025e 0x2c7c010407b825e) (w 0xd5c67f40b18d02 0x2202097c29d037e 0xd6c6a7413f85be 0x9cc1218d8882cf))) (q (q (w 0x136c47c42e58e9a 0x16f45c8868b09b2 0x207c416808b1142 0x9cc29281ff0432) (w 0x1fc40c80eb0026 0x1a04327886513fa 0x387c40f434f8ffa 0x1eac5c88d3b0a4a)) (q (w 0x1b0c1a787d50bda 0x1f0c41987fd10a2 0x3c449d434f852e 0x207c1abc5251032) (w 0x7343a6807f111a 0xcdc1ac87c3069e 0x6a449e882f1a9e 0xd3e0b3807b0ffa)))) (q (q (q (w 0xa5c0d4868105c9 0xd3c14b85b885cb 0x17444598b56878f 0x104e34082691d3e) (w 0x10be416840914bd 0x1ec21bc88d0ff9 0x104c40f82e500fe 0xa5c0b3834f078e)) (q (w 0xcc40748a0a82cf 0x19d4326830b122e 0x35dc15187ab105e 0x4bc0d583511212) (w 0x1bac6bd42e582ce 0xd3e0b38681054a 0x24f46dc88850355 0x444005834f1ed6))) (q (q (w 0x59c293810f0972 0x1ec3fe881f02ae 0xf1e1528d76869f 0xf2c2d5853d124d) (w 0x366c47e84431056 0x206404283c7105e 0x2514393834f0a4a 0x16ec3d5845f0d7e)) (q (w 0x4bc0d5835105ca 0x35da1a7c0e902ce 0x4bc0d5834f0546 0x1da4689434f82ce) (w 0x20cc48b827910d6 0x20ac4178d931aee 0xcc460c8e9b0616 0x4bc0d58351069e)))))) (q (q (q (q (q (w 0x4be0b382e50b76 0x59e0f480411aa5 0x6ac11783b70502 0x2982172c35b00f6) (w 0x1b6435f8ee70e4e 0x1a043d58d9b08be 0x3c43f18095105e 0x1643e185251032)) (q (w 0x100c352434f825e 0x237c7858ee70d76 0x1ff412382790d02 0xaa403d812f0fc6) (w 0x3cda1e3c2e50db2 0xd3c40c882d0e6e 0x20c1e3881f0a4a 0x1f8c36c82a90f56))) (q (q (w 0x1ec3fe82e506b6 0x314c09780590f86 0x3dea172c2e506b6 0x1ff404a83570d86) (w 0xd3e3f180590f86 0x3a419882c11441 0xb9449e834e86af 0x1e821a7c07b025e)) (q (w 0x6aa1e3cb430a62 0x1cdc41683c718a6 0x3cdc04a87fd069e 0x1643e1807b0fc6) (w 0xf1e2928819025e 0xf1c0cc82ab0b71 0x1646a3834f02f6 0x1f8c17280950a4a)))) (q (q (q (w 0x104c44e4199825e 0x104e0f78cca878f 0xf1a22bcd41069d 0x3c2c35084570556) (w 0x1f8c1728199103e 0x4bc03d87fd069e 0x1ff446f881e8333 0x1f8c6bb8279056a)) (q (w 0xd3e03d8199025e 0xcc40d680e91cb9 0x2d6413c830b065e 0x6641a887e31aee) (w 0xd3e1a783c7825e 0x25439b83c71059 0x1ff43e188191e6e 0x14941a8807b0fc6))) (q (q (w 0x4bc02c8199069e 0xf1e5ca87fc869f 0x3ccc6f885250a45 0x19d433b8b7f0b96) (w 0x24f43268efd1cca 0x6641a8812f00b2 0x11442214457869e 0x7ac4a981aa88a3)) (q (w 0xd543228e84890f 0x12644a184ee8913 0x135e2ed8e85062e 0xe444bf81711ba5) (w 0x6fc3c444d9871a 0x211c49944db8356 0x19045e3450f905e 0x126e0d6849a8a7b))))) (q (q (q (q (w 0xeda2bfc2a90db1 0xd5c5044583855e 0x3a1c0c9812286af 0x2b4449f459f86a2) (w 0xb6c1a8807b16de 0x3419945ab9aee 0x16e61ad8d350b5b 0x271c51e85050041)) (q (w 0x27b44ec85d10cf2 0x15444ea45bd85ce 0xcd44e380d312b2 0x1546173800710ae) (w 0x203c40684b51025 0x6a459144b58022 0x16b62d6832e8ce3 0xa1441d8a4b0f5d))) (q (q (w 0x146c74846a5850e 0x7141af85ac8dd7 0x2e617680b8838b 0xbb632384790c59) (w 0x4239bce0300b1 0x177c650445788ae 0x1e061a989da8ecf 0x392a23ec00708f9)) (q (w 0x178c3a047a18d12 0x1ea62f18bf28e83 0xa3a3d9c3c31149 0xf0c7a1428f8d0e) (w 0x1f663448be88f73 0x3d52205c5dd0815 0x6a43b647dd81ae 0x1a26344869e8edb)))) (q (q (q (w 0xfa021c3c50085 0xa84489403f831e 0x18be3178a3c878b 0x4c234fc5010dd5) (w 0x9e4352413195da 0x120e32f84828d4b 0xeba343c6871375 0x9ca1d7c3a50022)) (q (w 0x31aa375c2230bc2 0x4463046858d0a 0x209e2ec8a989027 0x10a440c3551df5) (w 0x441ce404388b2 0xfc608683f0873b 0x120a452c1a91331 0x2543f144838c82))) (q (q (w 0xf4404283aa914f 0x22be1e185848757 0x352a459c07f1321 0x27401848df82ca) (w 0x13c00a82d89227 0x28b47218a590742 0x222437e83ad16f6 0x9e474740158e26)) (q (w 0x32440c88a82922f 0x16643ab825e924f 0x19e42e88d40925b 0xd3c3418cdb158e) (w 0x25fc484893e92e3 0x36c40d583511aee 0xd3c53889711b46 0x4bc1f58676927f))))))) (q (q (q (q (q (q (w 0x24f24b8c0010332 0x35ca49fc971127e 0x1ba414a4971869e 0x14cc2de42958d8a) (w 0x4522decb2b1bca 0xb74199802d0986 0x158c42881ad0abe 0x251443085f304ba)) (q (w 0x16ec04a864f0d7e 0x1a046bb867504f2 0x167c3ea805906a2 0x1ff40cc83eb105e) (w 0x403d812f0fc6 0x16ec706402d927a 0x1b7c29589891a56 0x20b4563825b1062))) (q (q (w 0xddc5298533078e 0xd440d38a711056 0xad43d5808704f2 0xd3c4b887e31aee) (w 0x141c4134199805a 0x17143dc85350b62 0x2dbc1c78b5f0bb2 0xd440cc87fd05b6)) (q (w 0x25c4538893f034e 0x35020ccc02d069e 0xb41a78a710b7a 0x222443242db8332) (w 0x351c1e884ab0e6a 0x18cc61684631032 0x2540bd42dd8f86 0xc9c62f817b9a8e)))) (q (q (q (w 0x14743ea82dd0e12 0x2d5c3fe87e31056 0x29c429982691396 0x25c416d8a53127e) (w 0x40d58c5306b2 0xb6e016834f0332 0xd6416d802102f5 0x24fc0d5826918a6)) (q (w 0x44b881990fc6 0x36c4016834f14e2 0x185c6d04001805a 0x6b42d6402d89f6) (w 0x9e45b1825d1a2e 0xd6c6a783b70fc6 0x5ee0d281a90002 0x5ec37287290b51))) (q (q (w 0x66629c80010afe 0x69c000835b02cd 0x23ec26884ae82cf 0xd6c1998d5301d2) (w 0x99c15d42698002 0x16b41db868303d2 0x6aa16dc00106b6 0x211c12e42dd9102)) (q (w 0x9a40d681bf0fc6 0x1c94373872f05b6 0xf446cd8c790e56 0x14e416e81a708ae) (w 0xd6c16e85830002 0x6660cc85390002 0x2d0a134c1bf0fc5 0x41ad85791b1e))))) (q (q (q (q (w 0x115c41582db064f 0xd6c0d585830356 0x2e9433e42db8002 0x115c79984ef15a2) (w 0xd3e000835b032a 0x158476b85291299 0x3a425d82c105be 0x364c68485e31c06)) (q (w 0x15dc268834f1cca 0x193458c8baf1102 0x41ad82db034e 0xc9c0b342db8946) (w 0xef474381ab069f 0x416d8b8086a3 0x22ec12e41998332 0xe440d6814305b7))) (q (q (w 0xd66000835b0b5a 0x1eac3fe876b032d 0x6b412e86e50d42 0x8fc52883591aa6) (w 0xedc3f189c504f2 0x6a40b6857f1a9e 0xd6c0cc80bb034a 0x28c0cb41998002)) (q (w 0xa8c2d581aa86b3 0x1eac1db857f055e 0xd66000835b06b2 0x139c0f488b90b11) (w 0x20641db810d118a 0x41ad85ad08ae 0x1b64000435986b2 0x40b382dc877b)))) (q (q (q (w 0x1f8c151819682cf 0x20b432688a911e2 0x59c1938ad10356 0x9e43fe800106b6) (w 0x2b44454882c82cf 0x59c6a7817b0fc6 0x1afc43083bd04f2 0x115c3fe88190c9e)) (q (w 0x6641ac800106b6 0x41ad80bb02da 0x15fc4c187e282cf 0x5ee000835b1a9e) (w 0x6fc4ac885f0665 0x1f8c3d58f391e3a 0xd6c40c8095010a 0x229a0ccc07f0002))) (q (q (w 0x2b4476b804b0546 0x22046bb864d08ae 0x6ac5d78b1907f6 0x41ad817b0332) (w 0x14cc46a8f1c8333 0xa8c6bb8daf0356 0x1f8c3d58cbb032a 0x41ad8095010a)) (q (w 0xd4216ec17b08ae 0x2ea1a8c00106b6 0xd6c0cc84a305ba 0x16fc2d541998002) (w 0x5ec0f48dc10356 0x59c0cc85ad076e 0x59e0b6800106b6 0x4b41fd885f09dd)))))) (q (q (q (q (q (w 0x23ec6c78be70666 0xc9c78e81bf0a66 0xd6c6a78cbb0356 0x217c46a417b8002) (w 0x2d140108f328333 0x17940cc859d148a 0x23ec6c7868307f6 0xd6c1998d530c82)) (q (w 0x20ba0ccc3270002 0xa5c39c416782ce 0xd6c05d42dd84f2 0x342473240bb8002) (w 0xc9e000835b0c9a 0x108c026869100dd 0x1abc39480a50882 0x143c37280ed01d6))) (q (q (w 0x8c46a782dd0fc6 0x21413c81e90356 0x1eac6cd87c3076e 0x1f545bf83270322) (w 0x6b40b3800106b6 0x2942026c82f0176 0x15fc6a983b7138a 0xd6c0d481a51a9e)) (q (w 0x662037c0010b72 0x354c0d588fb025a 0x1bc1a8835b0666 0x1f5205dc0010b72) (w 0x115c0b380bb0b3e 0x178c63140eb809a 0x2ebc44082df0976 0xd6c1998d35034e)))) (q (q (q (w 0x32ec0bd812d8002 0x115c037835101d6 0x136000804d0b72 0x22040d58d4f1a2d) (w 0x41ad8b63069e 0x32ec09681aa80df 0xd6c6a781cd025e 0xef4037834f0002)) (q (w 0x25145a48b7c81d7 0x15dc76b8f7b0d7e 0x41ad864d1632 0x1ff441783bd00de) (w 0x4b602680eb0fc6 0x2b4405d849b1059 0x1f8c3fe812d05ca 0x134000806f01d6))) (q (q (w 0x18a037c3bd04f2 0x145c0a18899009a 0x5940d582470cf2 0x99c2d58e2b0722) (w 0x16b40f4807b0d06 0x1bc1de800106b6 0x19e453a8555099e 0x22641c881ab048e)) (q (w 0x16ac715838d001a 0x7a403d868304ce 0x41de835b0b5a 0x301c0e8800b00de) (w 0x1a0c13385ab1c56 0xd6c2d681e900f6 0x3603783bd0002 0x4c4026c507082d))))) (q (q (q (q (w 0x19e400685e5164a 0x6ac1c88899048e 0x1a0c13385ab1c56 0x1bc2d6807b03d2) (w 0x36000835b077a 0x207c714815711a1 0x4117800c80c7 0x3603187aa8003)) (q (w 0x23ec41f834d0f8d 0xeb425c8209066e 0x202c22b8703070a 0x16ec3e940638002) (w 0x1c2c031839b0cf2 0x212435086ff1312 0x1ff47128e270d76 0x2c429287e31016))) (q (q (w 0x25bc42040638002 0x11dc1e4406f99a2 0x35e46a885cf1156 0x70c30583d707ba) (w 0x1a042ba82a1123a 0x1834716860880f7 0x2ee63b85c70832 0x3bc3f640eb904e)) (q (w 0x25b41c8412d8f82 0x227a070c68101c2 0x1f0c419834301de 0x1b3c7458c8c825f) (w 0x30fa098c2210d02 0x2e6c26541678d02 0x19dc1e4862507ae 0x21ba0bdc0b10d02)))) (q (q (q (w 0x91c64741918686 0x16405886810cf2 0x7d460241998356 0x8840cc82678f52) (w 0x666175800b00b2 0x44405833f14f5 0x59c41642dd91ce 0xf5c22283c91c52)) (q (w 0x1f8c61a80950796 0x2124393870b05ba 0x86c49881870d7e 0x149434081ab1422) (w 0x3bc175800b1586 0xb9c3f781990f86 0xb7673087e282cf 0x1a8416e822104cd))) (q (q (w 0x20cc1a1831f0df6 0x1f0c07781670452 0xb043f7800b0332 0x39820b3c2eb05ce) (w 0x8a63e1819981de 0xcfc13c83b71015 0x218418d825d066e 0x8a435e86bf0d3a)) (q (w 0x1fbc3e1809501de 0x1a041ee8561035a 0x59c4d080590fc6 0x19e20b3c2c105ce) (w 0xb760d582679b76 0x12f42ab856103de 0x2c434081670c66 0x15cc49e879482cf)))))))) (q (q (q (q (q (q (q (w 0x2c5c27d83c9121e 0x1ff441681571c52 0xb963408557103e 0x6aa18dc15714d9) (w 0x15842ab81ef05ca 0x149423184bd0d02 0x7bc0d5890b1622 0x18cc25e85570ac2)) (q (w 0x59c56180b10d02 0x2c46a1867685cb 0x5ea193c2e502ce 0x17442ea858d0656) (w 0x190433c81a50d02 0x114199434f8162 0xd3c0d58411038e 0x18a41728ac30d02))) (q (q (w 0x4bc3f74045864e 0x4f41a7c93d025f 0xb040d5857503f6 0xf2458b85590c82) (w 0x2c5c0d541fb95ae 0xf2425b81fb03f2 0x1a0456b85590ac2 0x33c0648ac30162)) (q (w 0xb940b38045184e 0x3d120fdc3270c52 0x1641a743519566 0x2c5c0bd434f8386) (w 0x7ec1a8834f0356 0xb0456180b10c82 0x11461380cf0c52 0x1161728167064e)))) (q (q (q (w 0x1f0c0b3cf1f0ff9 0x9a0bdc81f0fde 0x1a040d581fb8432 0x12846af80e685cb) (w 0x389c3e7818881cf 0x11fc1758632864f 0xd460f48a30869f 0x67404a818100c5)) (q (w 0xa6c12282ad0fc6 0x16407280010162 0x85c13b41818536 0x12fc319421790da) (w 0x1a0432b432b8656 0x20b400687fc86b3 0x85e3408216801b 0xd6e00380090135))) (q (q (w 0x32607280c91abd 0x1fbc3e180ef1411 0xb6617b82d8870b 0x9cc2058a3906b5) (w 0x8b6004822d0542 0x13ec4878909023d 0x34441168c2708c6 0x3bc0c6825e845b)) (q (w 0x1f0c63f8209012a 0x102411680590fc6 0x20b43f787fd02ae 0x2b0c34081ab103e) (w 0x2c46db80450a4a 0x6045228936831b 0x2c434081a50ba2 0x6066c380451586))))) (q (q (q (q (w 0x18342238b090019 0x2c247b8400d8d02 0x18a116c6810792 0x40588095100a) (w 0x173c0d5822d00b2 0x1643f180c9001a 0x1494561868109b6 0x18a006c18d0302)) (q (w 0x67404a80c91aaa 0xa84159810d0fc6 0x456180b106a2 0x60400681ab0302) (w 0x2c433b400d831a 0x202c3b2882e8303 0x2154404418d8002 0x22743c886a10ff2))) (q (q (w 0x136c13c835101d2 0x115c340818d0fc6 0x38720c6c1a50002 0x1c3a116c059021a) (w 0x1e6217bc6c9012a 0xbdc1d382870bea 0x233c3cb86a10f0a 0xd4426d87e31016)) (q (w 0x69400084570d02 0xef600080ac85ef 0xa7c0ce8d5503c1 0x3a41de87e309b6) (w 0x60431a818d05ee 0x149402280b10d02 0x6940008457001a 0x636561822d0192)))) (q (q (q (w 0x63452184b31b71 0x5fc04a8062831b 0x1f8c0eb80c902d6 0x2b0c340827300b2) (w 0x91c1248e0b008a 0x63405881ab0cf2 0x223440f40638a4a 0x676292845702d7)) (q (w 0x1ff20ebc6c3064d 0x36f20cec07f033a 0x674139806300b2 0x91c70580010d02) (w 0x2c45d381ab0cf2 0xef43f14063831a 0x18c074832b1af2 0x6340d58679048e))) (q (q (w 0x3dfa031c0b10d02 0x24f40bd418d897e 0x20cc4288bce833b 0x210a0f0c93d105e) (w 0x9263fa88110682 0x7820d0c1570341 0x1143cb87850c6a 0x18c5b48641127a)) (q (w 0x373441942f7801a 0x20bc3cb87851056 0xfcc3ee4327927a 0x309c26589f70942) (w 0x118c26887c30c66 0x1ff418d887b0686 0x207c415882d0fde 0xc9c19b882f031a)))))) (q (q (q (q (q (w 0x190449e8795121e 0xbdc41985250c6a 0x18c5b48641008a 0x35b43d5400d801a) (w 0x16465a81ab1d86 0x37340f083430f86 0x20cc0ab87970f0a 0x20ac3f787fd105e)) (q (w 0x34292893d103e 0x18e5b48635008a 0x1f8c03f80e91b09 0x1ff409d888d1426) (w 0x29742e681ab103e 0x1a0429280eb127a 0x3ac0588063163a 0x2e9c3408525001a))) (q (q (w 0x2c45d3400d8162 0x20544fd87ca80c7 0x2a4209dc7f71086 0xe540b4805f1a2a) (w 0x4e404c819a831b 0x2c0e0803b0062 0x1a04073818d0442 0x341a78ac30a4a)) (q (w 0x60431284bd097e 0x2a5c018413980b2 0xe3c0e0803b0286 0x22743508139091a) (w 0x16425e84bf0022 0x4e60c08625001a 0x149409c88db0249 0x604312800d069e)))) (q (q (q (w 0xd3c29281248273 0x441c2418d801a 0xf24021880485ef 0xbda021c1a50b9e) (w 0x244a17bc38f0286 0xc9e14e81e903e6 0x207a195c93d0709 0x332c2238395885e)) (q (w 0xc403f832b0c1e 0xedc0f581f903ee 0xbdc4dc8193064e 0xe3c47f81430016) (w 0x14943408139031a 0x12fc031800d069e 0x4e60c08625097a 0x189409c88771379))) (q (q (w 0x4e600684bf0302 0x173c58483ed08b9 0x30720c0c60b0c1e 0x1a04739418d87da) (w 0x175c11380e085ef 0xc9e00283e30786 0x50c4178d9b0729 0x63405980950722)) (q (w 0x1c443f18ac30162 0x8ac00685250d02 0xf2438884390b96 0xc9c45583d90052) (w 0x11456186810302 0x63600686330a4a 0x1fbc3e1805b1771 0x42c006805b866e))))) (q (q (q (q (w 0x344ec86330582 0xd3c005818d0996 0x164089432b801a 0x132c19580050d9e) (w 0x7e40fb8679031a 0xd3c05881f103d6 0x3409c89d9034a 0x18cc455800c831b)) (q (w 0x16408581310657 0x3409c89d9008a 0x10c45785d6877b 0x69411583911b4a) (w 0xf663a1882e8087 0x3ac07081ff1016 0x17f43f186790086 0x1a041db827503fa))) (q (q (w 0x11403185250162 0x2b0c06484c3031a 0x7c012802b000a 0x4e44ec83bd0226) (w 0x202a00fc00d069e 0x442fe804394f2 0x3ae13c80630193 0x3ac158893d18f9)) (q (w 0x27641de80e900c6 0x4e43f1801f001a 0x3ac3a680c881d7 0xac012801f04f2) (w 0x27641a783bd0226 0x7e031800d0272 0xa473882790085 0x1a040d283271156)))) (q (q (q (w 0x962fe80110cf2 0xa841e485810301 0x114c01240298b9e 0x2c434086790052) (w 0x344ec86330a4a 0x132c0c6804500c6 0x965618139003e 0x287a015c011025d)) (q (w 0x2b0c07085cb15be 0x2c433c800d0a4a 0xe440a186c08087 0xc9c04a8e670193) (w 0xac1db82b1127a 0x943f186790086 0xb040d280b10a4a 0x18c00689d90c66))) (q (q (w 0x7c265818d008a 0x1e140f040258272 0x2c433c80290f2e 0x1a0402289d90c6a) (w 0x9402c84530022 0x18a40c6801f0996 0x2b0c00680630272 0x5a47ba8130803f)) (q (w 0xa6259832a804b 0x4dc19b886f1065 0x70401880990336 0x134400880290076) (w 0x18c31a84b70972 0x884561862901ce 0x12cc4ec80250722 0x1494022834f003e))))))) (q (q (q (q (q (q (w 0x232c6e34025801a 0x98c0644043834a 0x5fa064c07f0022 0x32340fe83890266) (w 0x173c21c85850192 0xec0e0803109c2 0x10c0128aeb0052 0x12e4031804509ca)) (q (w 0x7c2598633096e 0x1a0400680b10cf2 0x175c1508942804b 0x1bc01284f10786) (w 0x3456185250d02 0x19e400f81a500c6 0x21bc09d40258162 0x1f8c02c85fd127a))) (q (q (w 0xedc0f5805a8053 0x134434089430052 0x276431486350582 0x13c42598633001a) (w 0x18c561802500b2 0x13dc4054029803e 0x96c15788630e16 0x287c018807f013a)) (q (w 0x24f42eb80e103fe 0x9e43f18059034a 0xac4015403b83d2 0xf0c1fe80290076) (w 0x19e4012805909e2 0x12dc31989d90582 0x2c400f84b30972 0x18c00685251586)))) (q (q (q (w 0x965ff81aa803f 0xb9c1b983b70055 0x16401282dd0582 0x19e41238026804b) (w 0x6ac133821505ce 0x34031801f004a 0x360588681008a 0x2c400fc6230ced)) (q (w 0x6ac0588267001a 0xa629882e4804b 0x82435d89891b41 0x207c3fe882d1ef6) (w 0xf5c09584ca8057 0xedc1e48373026a 0x91c31086470a66 0x19dc5d385cd0baa))) (q (q (w 0x2c400088d70cf2 0x24ea01dc00d0356 0x154c265807f01d2 0x343431084e104e6) (w 0x19e433b85d51c16 0x16401d80110d02 0x2c400681ab0a66 0x1160d580b117fe)) (q (w 0xa2031cd9b0881 0x2c402c804517fe 0x1f0a014c00d0356 0x2efc2204045903a) (w 0x14ca04ec59500df 0xa40bd40c99622 0xec00880250a4a 0x14cc6d78f26804b))))) (q (q (q (q (w 0x19e400885cd048e 0x19dc311833101d2 0xa60588ba7134e 0x2c47378d9711d9) (w 0xa4064810d00b2 0x2c40d5803b004a 0x3cec19a4025801a 0x1a040df8f39167e)) (q (w 0x1a0467a4029804a 0x169433c403b853e 0x34058868104e2 0x372064c025053e) (w 0x37600881d7020e 0x1fc33c85a504e5 0x1494340819d01ba 0x7b401d800b0162))) (q (q (w 0x7bc0f58d8f1996 0x21c4014800d0192 0xa7c6e78025053e 0x137c1d44029804a) (w 0x3762b286888193 0x291406489cd1455 0x32601280b10c82 0x20243d38e1f0ff1)) (q (w 0xd0406e40e18022 0x208441288290526 0x443fe8e1f0fda 0x21e46e640dd81c2) (w 0x1ed43d687b11ec6 0x16941c680e101ba 0x188c31a85310022 0x149406486770cf2)))) (q (q (q (w 0x376014800d0162 0x6fc36681f115fd 0x1eac70f87fc81cf 0x3740738011103e) (w 0xa4012852500ba 0x1fc21b881e8053 0x1a0464d82750446 0xa8420980110a4a)) (q (w 0x2b32014c0250052 0x1143f740dd8162 0x116405882f050e 0x1f0c143834d14f1) (w 0x164008882f1066 0xa43f1880b01ba 0x7c19a40298192 0xa429981c70162))) (q (q (w 0xcba06ec025001a 0x130c2af81f9003e 0x2c434081c701ba 0x340148533004a) (w 0x1ef478f87f8803f 0x37600887e91012 0x15e44c784b70cd9 0x1f040d087c681cf)) (q (w 0x59c40f40eb8f76 0x3743f7801101d6 0xa4012852503b6 0x10cc3d140dd803e) (w 0x21413a8279053e 0x440b540eb80fe 0x382075c0eb0ffa 0x20243fc888d1166)))))) (q (q (q (q (q (w 0x70c073801101d6 0x1a0406e80591a22 0xa429980250a4a 0x1eaa06ec01f001a) (w 0x1da4405882f19ae 0x12a070c01110d6 0x14940fa8ded091a 0xa429981c301ba)) (q (w 0x19da073c00d004a 0xf7467e84cb0c42 0x39c6a882750136 0x14cc0e180b10d02) (w 0x39e00680250052 0x227435087d1071d 0x20b47148f0281d7 0x9d403f80ea820f))) (q (q (w 0x44340829f05ee 0xa429981c301ba 0x38206ec00d004a 0x37407384b7170a) (w 0x14cc01281c30d02 0x11206ec00d0052 0x37402c87e30022 0x3743f18095003e)) (q (w 0x19dc3118dac803f 0x1ec0d280b1008b 0xa40068533003e 0x14a401540dd804a) (w 0x7c03d87e301ba 0xa40068533004a 0x38a404e401f8a4a 0x1f8c2dd8095105a)))) (q (q (q (w 0x27c403d88dd088e 0xac429485250a66 0xa600f800d004a 0xac43c68f8f06e9) (w 0xa6014801f004a 0x1a042998d5d1d25 0x10c02c407b834a 0x5ea04ec01f004a)) (q (w 0xa449e809d0a4a 0x27600f80010192 0x19dc33c86231429 0x27600680b1013a) (w 0x30140ff893d020d 0x19dc0228641053a 0x69429480b10a4a 0x14cc014801f004a))) (q (q (w 0x1ea014c00d013a 0xac3f14045853a 0x149404e8029008a 0x7c012800d0a52) (w 0x7e22f87aa801b 0x3600680b11775 0xf2c19640258d06 0x1b7400540298df6)) (q (w 0x1fc2015c3530f02 0x2c3c589404581fe 0x2c61608606813b 0x12b425583d10089) (w 0x1541198210808b 0x174a064c3830702 0x9b41c840dd8542 0x26401c8b5481c3))))) (q (q (q (q (w 0x39e0ff8dd88073 0x3ae04382891821 0x1102083ca731a45 0x14ac517412b8812) (w 0x215c092413187a2 0x4ce32089ce824b 0xbfa09ac6a10951 0x4de340807f012a)) (q (w 0x3fc3508a650f45 0x383a09cca09113a 0x4ee35e869d1502 0x15b20b3c09108c9) (w 0x1fb20b4c95f12ee 0x355c3f1416b9ad2 0x66e09981aa831b 0x24ec730807f0319))) (q (q (w 0x63644e86a10d02 0x3a720cec1c70b59 0x3dd41c841a18542 0x233c09a878a8383) (w 0x4d604a8409023e 0x11b443e8aa11035 0x1c0068ccc83af 0x7be70e893483db)) (q (w 0xe3c1c882e31505 0x2f7476d869283fb 0x1b8a131c339067a 0x3942103c207011a) (w 0x109c2ca40f981f2 0x305c56b42dd883a 0x14c400683d71a5a 0x147c55542e58bbe)))) (q (q (q (w 0xbfe0068a7085ef 0x1ffa05dcacb0175 0x1fca193c8010a56 0x1414291432b99ba) (w 0xcb633b86290926 0x50c19aca0d0fdd 0xcdc16088bd0722 0x82444943539032)) (q (w 0xef63aa856e8753 0x1e5c2c987870e0d 0xf4450d84450dc6 0xff62ef8c9e87c7) (w 0x209a109c6db0425 0x102e2ec85c5154a 0x368402a83d50e2d 0xb741f3847308d2))) (q (q (w 0x278c2958d23088a 0x261439384090256 0xb7644e873d0cfe 0x1dc68c81e91c69) (w 0x6ac0208d1c80ef 0xdd4461404197ea 0xf9e000880a86eb 0x104e14280830031)) (q (w 0x21ac3c18c411055 0x108e4b9889c8833 0x207c41889571031 0x104c364442f8f56) (w 0x10ce39984ac8827 0x92a21bc0071add 0x271a21cc3b104f2 0xb9c4ec8e8901aa))))))))) (q (q (q (q (q (q (q (q (w 0x85414d8c9a81ab 0x42421b44538396 0xd2e236834a88af 0x131222ec0ef10a9) (w 0x1c8463d446591c2 0xce019808088e7 0x1fbc3e1868d1065 0x41e083882c8103)) (q (w 0x5f223bc0ef0e19 0x3b3c541447f8bb2 0x1c6038817e891b 0x54450480c109f5) (w 0x339a0bfc89d0e7a 0x88c5458b2309b2 0x109c447449b8002 0x12a66118bd6884f))) (q (q (w 0x67e13a8bf1033d 0x3b02255c6510ced 0x15c430144b38bba 0xc1c47644b7816e) (w 0x12f60ff826e8977 0x2824759837b113d 0x114225fc3a50022 0x177c772447388e6)) (q (w 0x144420189ee8987 0x13165c4851d08c6 0x1b5c165846b0c3d 0x18f43b087630d16) (w 0x8ec0f385eb0b86 0x31341f48053002e 0x1b243738d7504be 0x1e544af867f10e6)))) (q (q (q (w 0x8ee2958f030842 0xb2e24e84930c59 0x117a22ac3a708a9 0x20c2235c0850a9e) (w 0x260441843fd87fa 0x1416616883089b3 0x14dc1b984111985 0x65c0b083948a1f)) (q (w 0x7e430784470156 0x9408b830d06e6 0x239c54483bb0002 0xe240a1807f076e) (w 0x1d1a08bcdcf191a 0x45c0a1807f127a 0x1efc1db88e71512 0x1fba08bc0250002))) (q (q (w 0x10045dc83738002 0xcdc01288190582 0x45c1c78001076e 0x28940d5411780fe) (w 0xe5624381eb0712 0x941ca811704e9 0x45e1db88e7191a 0x2ee469b81850f45)) (q (w 0x1efc20083f90132 0x50c02f82c11156 0x1fc13680e1071a 0xf7a02fc5e31032) (w 0x19e401885d70786 0xe24069862f0016 0x2ee469b89228133 0x1e8a070c8190802))))) (q (q (q (q (w 0x351c2574185810a 0x61452c86fb0e66 0x43df881901c2 0xc41e583df1a66) (w 0x2641c782c11156 0x232c0008337013e 0x7dc0f58ce30c82 0x8841db8ae70356)) (q (w 0x19040f5805f04de 0xcdc4658ce30356 0x2b9c2ee8dcf076e 0xc600085e312b2) (w 0x17e24286250ced 0x85471083530719 0xc61db80010062 0xc447388cb022d))) (q (q (w 0x19246724031876e 0xa7414b81ab17ea 0x2faa018c031054a 0x1404568409993ea) (w 0x14d404c800b0382 0x88c0b88c070936 0xc433b8ce317d6 0xa9414e81ab19ce)) (q (w 0x206449e81388133 0x50c32682a30002 0x264152830b071e 0x3aea04cc29d0356) (w 0x335204fc95304ca 0x149c0cb835b02c2 0x7ac30782750156 0x35cc04f81ab03f2)))) (q (q (q (w 0x232c111850d0bba 0xedc1dd845b124a 0x26601880010132 0xc404c82150ce1) (w 0x16c10240318002 0x25449040998002 0xf841f680b300ba 0x179465c83cb13e6)) (q (w 0x28404c85270d06 0x1f8c3df8007076e 0x86c6d180310002 0x22fc330821d0482) (w 0x6a41218c9506da 0x1c0e9838f0582 0x19c411f83b719aa 0x2660d280310002))) (q (q (w 0x2a04fcf5d0a4d 0x58c4778cb907b6 0x25478b815d035a 0x1f8c0a1851703fe) (w 0x27c34185e50f7e 0x8740188da30436 0xdb445f86610cf2 0xedc0d48243192a)) (q (w 0x19c404c8389047e 0x190465140998002 0x27e00088bf047e 0xee41dd89a51371) (w 0x328a050c1a90002 0x433c8ba7138a 0xb0419a40e1834a 0x2a0c19b8143071a)))))) (q (q (q (q (q (w 0x6a440c83b903fa 0x6220aec0010132 0x336c49e418593a6 0x3fc31986831412) (w 0x90c33c84850fde 0xcd4160838f071a 0xc402c80991032 0x706000836d066e)) (q (w 0x1fbc3d580831911 0x7040a1838f0582 0x65401887e31032 0x706000833702ba) (w 0x6120fbc93d0d85 0x50c00081f7145a 0x8fc123839114a2 0x6540e083b718a6))) (q (q (w 0x264018881902ba 0xaa46d480e082bb 0x28401883b718a6 0x2640ae809f0722) (w 0x28419b83348143 0xe441c681430582 0x206404c815d013e 0x169402040998002)) (q (w 0x294467186cb1302 0x8bc04c80010c82 0x65c28e842e8083 0xc43f1866d09a2) (w 0x347415781f503e2 0x2c8c54180990356 0x1934050c0410002 0x2841838f3281c3)))) (q (q (q (w 0x31c07140a181c2 0xd9418740c7893e 0x3474157819681c7 0x5c406380e30356) (w 0x2841c7838d091a 0x1eaa050c09901c2 0x2c8c0ff80c78e1a 0x1efc00087e31636)) (q (w 0x9e402080010062 0x2c6c0d58d1d055e 0x20ba050c0990142 0x20ac3f787ab01d6) (w 0x48a070c05d0fc6 0x38e0008b23124a 0x1af40ff869d17ed 0x3ae0da818b1e2e))) (q (q (w 0x20ac41785650101 0x20649e883318fe 0x48e3e480f30fe9 0x6620aec0010f7d) (w 0xf4425787351112 0x2846a387e31056 0x6160ae80311032 0x6143e2809501d5)) (q (w 0x1fbc0ae80310fc6 0xc2c671415d8002 0x36b20c2cdad1bd6 0x32e2ed8e9d0196) (w 0x188c18f80290ab9 0x36b4671850d0582 0xf2c3cd4029866e 0x249450285a50ab6))))) (q (q (q (q (w 0x24f401485df0ece 0xcdc0f581f90196 0xa600082af076e 0x24f40d58a6b12a5) (w 0xe4428089a88383 0x9e4568852712ce 0x28dc0c281c1076e 0x1efc01487e30356)) (q (w 0x2840ae83731a8e 0x440c80310132 0xad43b683b6830b 0x1efc01481ab030a) (w 0x26401888191a8e 0xdcc0ae80010142 0x1f8c7b7842e8053 0x351c0148031032e))) (q (q (w 0x32a0c2ca370142 0x15d41db833703d6 0x20640c281ab0562 0x5741b980990062) (w 0x43df80a11a8e 0x1f0c0798ba88197 0x1efc49e82bc830b 0x405080cb0fc6)) (q (w 0x1f8a014c0290062 0x32e1dd8279189a 0x24f406581ad0b19 0x1db40ff81f102ba) (w 0xeec0188e670b4a 0x32f44a980650652 0x44dc830d1dde 0xa601483b90142)))) (q (q (q (w 0x1f8c0d6809505b5 0x26446583b704f2 0x2860a180290062 0x32e014803102f9) (w 0x46a0aec5df01c1 0x13b45a6813d1eea 0x57467185d70942 0x16dc2f2411b9032)) (q (w 0x19d46e986230aba 0x164569811b0cf2 0x7cc0fa80cb0142 0xe3402f8c070576) (w 0xb340008b230082 0xee40ca83b70062 0x17e01480991196 0x62435f8727073d))) (q (q (w 0x17c1e5809500ba 0xee40ca81430fc6 0x26401488cb0062 0x1940ae8e6680bf) (w 0xc4000881900be 0x232c1dc8195076e 0x17e06580290132 0x6ac6d683891401)) (q (w 0x19615885d90bfe 0x232c1db80cb00be 0x17e01480310132 0x2863d180ff1235) (w 0x1c34065c0ff0fdd 0x9e43f180010142 0x65402f839103fe 0xa446583b70772))))))) (q (q (q (q (q (q (w 0xa640c80310132 0x17e3f183c7018d 0x255204cc22f0021 0x21341dc83bb197a) (w 0x14f459140a18022 0x28449e8efd0776 0x7fc00880011876 0xcb439889108143)) (q (w 0x2e9c21a81711616 0x2c8c012864114a2 0x24f401483911dfa 0x7fc063c0110002) (w 0x20aa08dcc3b0142 0x280429b86051602 0xac403281ab004a 0x27ac19b8c53076e))) (q (q (w 0xe341c880eb0582 0x93400080830052 0x4461d811b03fe 0xedc15a87aa8107) (w 0x1af434e831f066e 0xe441608143030e 0x30ec0418011071a 0xeda041c11b03fe)) (q (w 0x42032cc5300ca 0x8c02340eb86e6 0x1384263813d07e6 0x5c42e7819700b2) (w 0xffc6f08a010612 0xac415a80250356 0xe3462983b700ca 0x8e008822f0722)))) (q (q (q (w 0x25418e88e30311 0x34538882b036a 0x50c0118337124a 0x3a41c683910582) (w 0x3ac04180ff1032 0x9340ff80a10236 0x8e61d80110002 0x11e449884f1d01)) (q (w 0x33643414065937e 0x93407787c300b2 0x20e00880010fde 0x9429b8de71601) (w 0x20e18580828143 0x3ae00880010195 0xac415580830355 0x93402f40838022))) (q (q (w 0x4415a82790052 0x4050411b8106 0xac415581ab0616 0x20ac08d85db0022) (w 0x1fbc04186f7036a 0xb04011824d0002 0x399a041c01104f2 0x3bf45918c130012)) (q (w 0x14f40088001178e 0x28477e82ee8143 0x44000893d0a7a 0x388a041c083049a) (w 0x3d62050c3c30b9e 0x4400082ef114a 0x25412f411b860e 0x6d418e86f910c2))))) (q (q (q (q (w 0x43f785db1056 0x254644413d8022 0x46c09e80251032 0x934000822f0fde) (w 0xedc19b82c10046 0x132208dc0830022 0x3cc40c8b0b001a 0x165c3af86fd063e)) (q (w 0x22f406b8a430a52 0x16ec70580c71eb6 0xb045d38a51086a 0x1fbc4168307066e) (w 0xdb43e1836b0002 0x132206bc011127a 0x22fc0e9866300b6 0x10fc0d5800710ae))) (q (q (w 0xbbc17889970052 0x24f41b5836d01ae 0x8c12680010236 0xedc18383bb0582) (w 0x24ca02dc0830022 0x20c2041c7c301de 0x12ac1e440d78c66 0x46e2e885cf0356)) (q (w 0x6946298a5b1099 0x4f611780010352 0xeda0aec11b0cf1 0x192441841c1861a) (w 0x44012802883e3 0x7de3098c9483e7 0xedc19b836902b1 0x20ac0acc1b50562)))) (q (q (q (w 0x4400087ef13e2 0x40ac87ee83fb 0x1bc2cc41598022 0x20640758f1680df) (w 0x86e4f28845035a 0x102440f82ed0792 0x16c011809500de 0x7f42e785bb105a)) (q (w 0x20ac46e84470bb6 0x56600882b102b2 0x1254077871d0a25 0x35b433b88890f86) (w 0x110c23085190e56 0x43f783cb0302 0x165a0c0c0110562 0x6d4295825f0eae))) (q (q (w 0x10240c0881e8483 0x155c223806f0806 0x20ac2ed857511ba 0x20c429b80950482) (w 0xac40fe85bb02b2 0x43f7882d0046 0x23bc08d41598022 0x38c4415418196a2)) (q (w 0x93430982410a6e 0x20b401180010fde 0x31e20fec1590022 0x86c41581b507ca) (w 0x7f441888451032 0x207c0c080010fde 0x8c223806f0812 0x86e0ac8011105a)))))) (q (q (q (q (q (w 0x18cc40c84630755 0x20ac0fe8831108a 0xfdc10d85db19b6 0x207c0c084590f56) (w 0x8c223806f0812 0x43f7882d00b6 0x12c2037c01102b2 0x1924318846301d6)) (q (w 0x2abc2b1873b0356 0x207c616881907a2 0x1b84204872f0f0e 0x90412f892d1062) (w 0x8c299882b036a 0x43f7882d00b6 0x3ae037801102b2 0x26242cb85291c61))) (q (q (w 0x183c13c825b0dbe 0x20b4011824d0ae6 0x1bc00881590002 0x11120c0c0eb0bb6) (w 0x1d740d68729194e 0x176c2048599125a 0x207c477815c83fb 0x8c309853703fa)) (q (w 0x3ac0c08159105a 0x6ac15580a082bb 0x444f68ac50792 0x46c16583c883fb) (w 0x96c13c858b0142 0x14a42cb875f0dce 0x6040ae883103fa 0x8c03780eb0bb6)))) (q (q (q (w 0x8bc0ac882d00b6 0xfac341406f8022 0xaac0d585db0cea 0x125c3fe40a18022) (w 0x14ac33a86351b5a 0x16c12680a11056 0x9e400087ef105a 0x6ac5de88310046)) (q (w 0x25403785bb0556 0x6aa050c01102b2 0x446d186750382 0x30b401040eb8c26) (w 0x118c3d583ab1032 0x251c319882b032a 0x176c66d8c53109a 0x2ef433c8ec10356))) (q (q (w 0x16ec05080eb1062 0x1fbc0ac809500de 0x44117805b0002 0x1bc1b5893c80df) (w 0xa52050c011076e 0x6ac40182310586 0x166420689b681d7 0x3ac2f7827d0ffa)) (q (w 0x6cc0c586bb1312 0x2ee478b86f1035e 0xe940cb80a301de 0x1bc3f7882d0046) (w 0xeec3e180110002 0xdb477e80a1066e 0x441db806f127a 0x20c476a890a8143))))) (q (q (q (q (w 0x1d2c274875f059e 0x64c0778bb900be 0xcdc02d824d0142 0x43f7882d0776) (w 0x1bc49e836d0f86 0x44a02fc011076e 0x29d4264871510ae 0x22fc04f86790cc6)) (q (w 0xe341c78dad0486 0x24f41b6805f0052 0x9340088001076e 0x17e340806f00b6) (w 0x1f5204fcaf30719 0x52440f80a19712 0x18740a18463148e 0x20c43fe82cf070e))) (q (q (w 0x20b449e87ef0a7a 0x2f1c31a86810002 0x1b7c4af86ff00de 0x27c011827904b6) (w 0x44126805b00be 0x14a430b80d680bf 0x1a8472340a388c6 0x3ae6b3801081af)) (q (w 0x4202fc09500bd 0x18d4032411b8776 0x17a43a98497066e 0x11c36f89890b2e) (w 0x11e32a88930a56 0x2f1a032cf4b0ab1 0x3bc378415980de 0x3ac4fb89830f86)))) (q (q (q (w 0x8c008864d0cc2 0x5243ea8bc704f2 0x93402d809f0ffa 0x3ac4c1415d80de) (w 0x218412d81590c9a 0x1940ae83870e02 0x1ff416780471056 0x9e402f80230002)) (q (w 0x1bc29e85371062 0x44126805b013e 0xbf47ba8f28808f 0x5c453a8b01024a) (w 0x3d7413386630cc2 0x1a0c12188bf0a6e 0xa41c681f3071e 0x27e008836b0002))) (q (q (w 0x496077813b08b9 0x5660088525103e 0x1a0a092c1250021 0x17c012883102b2) (w 0x576008836d0f86 0x1bd437f8149070d 0x60607982cf1c1e 0x118c28b84fd1e7d)) (q (w 0x6ce4638ba70d06 0x27ac3ea81931305 0x6cc41882cf0302 0x1ff40ae881901e6) (w 0xdb40d587c3013e 0xedc19b836b06ca 0x93400880470776 0x20b402f805b0046)))))))) (q (q (q (q (q (w 0x24f400880010fde 0x145c75c402380de 0x118c219404782d2 0x16cc201879e80b7) (w 0x172c4cf405f8b62 0x199c33a867707f6 0x1be00883650c9a 0x20c204fc3ef19a5)) (q (w 0x254041415d918e 0x20c09284e882d3 0x17b40b8809515ea 0x19e433180af05fa) (w 0x207c5b6811b076e 0x8c568882b036a 0x4400080990fde 0x2a240084083823a))) (q (q (w 0x20c08dc3b7015f 0x8452240838022 0x1f0c1b683b6823b 0x4408e88310106) (w 0x20c2e6811a8107 0x19b2041c0230022 0x2c2c08dcbaf1232 0x8c2e685cb015e)) (q (w 0x46e057811a8303 0x187406182c512b5 0x1ac0368a870a9a 0x29c0528063006a) (w 0x20bc3d58033010e 0x243c4af86af0e52 0x7fc12c86df0dca 0x2e0c29085b70faa)))) (q (q (q (w 0x199c31a86790a2e 0x1f0c0ed81f500ba 0x139c27181ab01d6 0x2bc08d8b0b00de) (w 0x2643f781b50046 0x60413c80110002 0x2740728ab68067 0xf240a58d4d1ab2)) (q (w 0x240338b0b0a46 0x192c5928417085a 0x6a45b6823f0cf2 0x47441885350066) (w 0x2b4441580830302 0xce40f80230022 0x243c2018a4f0ff9 0x7fc35d8b2501c6))) (q (q (w 0x3ac04a86f10316 0x19d433c864d0a2e 0x1fbc0778023049a 0x1f0c00880010132) (w 0x16440f818104f2 0xd6019800d049a 0x1ff4033c21d087d 0xd41db80af02b2)) (q (w 0x16400687c31062 0x1fbc011824d0066 0x19a019c0110002 0xd65b686410002) (w 0x1ff462780d70df5 0x20c428e87d5006a 0x2db42e686410cf2 0xcdc1b680af0f86))))) (q (q (q (w 0x2b4441581b5076e 0x1fbc01985250046 0x5a201ac0110002 0x2c942818d4d013a) (w 0x146c271811b047e 0x60433c8a5111de 0x20ac0da803504f2 0x1fbc019852515a2)) (q (w 0xce01180110002 0x26412682a901c1 0x4400080331032 0xedc19b86ac806b) (w 0x20643f7803500cf 0xcc01487fd0002 0x1f545b686411062 0x8c2e686790a3a))) (q (w 0xefc03340358022 0x14743ea803515a2 0x1ff400088190fde 0x173433c80330052) (w 0x8c5b686411062 0x358022 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(1,220453289410566),(6,16309280983),(7,53174921293828390166853875138845392906),(8,1572993),(10,8782600305488826236171156298588189),(12,15975456864322124636174),(15,19194314774),(16,133605495619799),(17,15704530991),(18,16309403863),(19,71939572589096243238879400),(20,14362878139),(21,824258249356419210),(22,7343088965789655503639749220188186),(24,117660697714863),(25,136903627120687),(26,1121516715349385263),(27,46528334626506628647457288874960748550),(28,435807790716356108556700885127),(29,1004398935513636999),(30,106113409359929),(31,75264524574524632911257745),(32,1121529912240906427),(33,106114617516185),(34,12618608874393092939858),(35,1032476752739020349521298645014),(37,1080992568060379280),(38,121509659238538),(44,14966702233),(45,1932160244524965910),(46,16107307089),(47,589330793994185846116252508174),(48,133606770819253),(49,1504281447962853390),(50,71939646596776408078753966),(55,1121525514395623553),(56,8117274542246028517515),(58,8523413698179507732623),(59,75264524664630714949877934),(61,579424553153906724231464738985),(64,74962256289190369471160367),(76,16712081537),(79,8671014676765196492966),(80,999919527893614620),(81,97863179329587),(86,12885286934),(87,136901614207105),(88,6604326223994952278045),(90,3894658449575589667846926940340358),(91,1121528813870252205),(92,1094477526070386822),(93,8892402629447102603444),(99,8855491100509136494721),(100,6368939076971017257972522568499240),(101,12214525975),(104,1080966727188471920),(105,133605830647955),(106,8966135553199758074039),(110,8892335047412259610793),(111,65288783476248604570755222),(115,1090000867966935083),(124,11437373171306787553299),(129,25993897478173524536410118),(131,1053912687723634714),(139,73451025061065352342266008),(140,11806425149669825175577),(141,1121515066350731393),(143,3408064),(144,67103500542408130997485714),(145,8855256894083166822423),(146,53197495840978689637933081),(147,67404514350054094482522262),(148,601709892007997355495731306630),(149,1504261105521393678),(150,981884784526180375),(151,1116992773347606578),(152,108203325485551235583762519),(153,136905506881705),(154,7084031659498214383642),(155,122607359049743),(156,819734305609277466),(157,86747548793258855467769878),(158,132504104575133),(159,1094475326912929942),(160,1441257446358351928),(162,224852074258438),(174,136903291977842),(179,27506272503542194532114442),(181,981886985562406939),(183,6899906535768945041547),(185,916146356987535491015058538524),(187,12765664862997775466522),(188,16175030477),(189,981886985563209856),(190,15973335193),(191,70374851690515),(194,846824134927031063122482487351),(198,1049461320066269206),(200,4722911482202137485337),(204,157233854144537),(205,1121529912375017644),(206,9187518983037966016681),(207,596759036478928474794915725454),(208,1085496718316134569),(209,222104838832168),(216,968376736571383955),(226,1121499123834757255),(234,1121530461996646552),(235,56522004955947568431063127),(238,792375319292005981896594251817),(239,1121528813870252208),(240,113648177709826069652488308),(242,1080983769819512859),(246,1094501167717859475),(247,6899906538517992513686),(248,16443154546),(249,133606636216449),(251,136355281010803),(253,589330491578065396123341004968),(258,1053964373293752467),(259,4722830386070548766731),(262,277331515976455218006417620998),(263,17531121683048928624328710),(264,32038452888361113923944458),(265,14905446625006609326090),(267,70730388533078430749868174),(276,157240363769903),(278,1004420926685913241),(279,16712081601),(285,2596433188423626103368691254378534),(292,9150666030035837517881),(299,136904768684089),(305,960732746783178471124440047654),(308,100616656707630),(309,136355616497779),(320,1121523313292009641),(325,4722884429266077171738),(327,1441218405574451217),(347,7084382987553988771984),(348,1121528812058017945),(351,8634112159971199967296),(364,34456525938062699905761286),(366,38689869460746877939703822),(368,102816485163155),(370,8966176092743297212554),(379,16309199005),(382,121510666248348),(383,133606837903575),(384,995415924977893520),(386,126034796609696959604080660),(395,1121528813870317752),(397,1558304301049856059),(403,8634112156672665083962),(405,8634112154473641828406),(421,284753715345052498620337020950),(423,1094498968694907027),(424,100617193595030),(427,6789226048229694988314),(428,8892375601248845799566),(441,1581110),(442,132506923630792),(446,91276150149420264703877134),(450,100065759723546),(453,1121528813870317737),(462,8486367065094702358570),(465,2250764014361208225820),(468,91277847448039477437923375),(471,175926223011888),(478,15053083657681976754216),(479,1058468522676854957),(480,216059672625224),(482,8892371099301103132841),(492,1080899648455303210),(497,38689574294818501500985358),(499,1499200),(504,75264487744112170787782809),(506,7084369463005371957271),(510,1058472919313989746),(514,3357685765020355543046),(517,1085496717980967130),(520,1040455773703315625),(521,70373106638865),(522,1058470171944280203),(524,9150620958850762547288),(527,1630361895557636173),(529,8929206034050524577814),(530,183624683593798),(531,4021867634162894471208),(532,132503701938349),(533,132506923409581),(537,1932092624492707862),(539,8929061901823173116039),(540,792352958149339777471309422648),(549,544997681681326127),(552,1504264402646474766),(553,8892172917275381571719),(554,911197617853657403930228269113),(555,8929061901823173140615),(557,75264561364439886183399599),(558,1288079525166899225),(559,19193315345),(560,14295900304),(562,616567892562534070508934848722),(565,100955858475349576912601105),(567,1085498363892015185),(569,38689795660241639324131342),(571,2029358046731506491409),(574,1035948325248360595),(575,132506923155609),(576,1094498968963309715),(577,616568194867789461260083028168),(578,121510397894811),(580,9187573055923462529205),(583,931043344366741608341088698420),(595,106114617417881),(596,71031291772857638706036870),(601,132506990280879),(602,73148646198845036336513074),(603,75264524673637914204881069),(605,8523229028602338467990),(606,792729752825872427),(607,292766415130648598),(608,8670987648018593210524),(609,8966176092743229816966),(610,503678055113035390572941681966875486412827),(619,75264524642103368145567896),(620,1121525514999611506),(621,589330187723301519778324537516),(622,1085496718316282025),(624,119311441690777),(635,96723215973969597569703984),(642,1017933926738837618),(646,9150675063626861584556),(647,5030636815415312065675828730912920),(662,7504788693721075031186426613301288),(671,9150638968851158327395),(680,1094506113641406611),(693,35738087776304),(694,111829918476942290041921591),(701,1121528813870317781),(707,75264192533143952200892568),(709,74962293209714411527602344),(712,1080990361923018823),(723,15906463915),(726,1121499123901980838),(740,9150670557278186627245),(766,1116998272919207993),(768,9187482952041386860713),(769,8781695141208057888977),(789,1121515066753458342),(799,112443752355270242096021554),(801,160950038792278780000107315206),(807,157234122432526),(813,999919527357014173),(814,1085494517279621265),(818,9187573044927205572792),(821,1121523865061097589),(823,1121525515402256537),(824,1089973926376087722),(831,3473536),(834,544997684231733304),(835,1042418959786412277015595376678),(837,213856219643910),(839,216055242899462),(841,213308745809960),(842,34456636623030742931537938),(843,222652312666118),(844,224851335921670),(845,224853617901608),(846,3449143),(847,8929219547604024778902),(848,3514655),(849,3547451),(850,584378429263391017159820189743),(852,216057524879400),(853,4722848400468722704410),(857,183631797108750),(858,3514649),(859,8929061901823307538601),(860,1117012566838542363),(865,2351232),(867,220455571390504),(868,3539072),(869,1121529913650503862),(870,8670811988390934077609),(871,1004405532986228875),(872,32038674276311596202786826),(878,828762948495417479),(881,4722830383870988599310),(883,3547439),(885,1058448728581857422),(888,216198623455789070),(889,33853944681715447718035462),(894,3547447),(895,3416379),(898,13208332681418425950255),(899,13208332681419566800943),(902,216198623455789073),(903,1072111387911986405949902807054),(904,71937986182618902122774670),(905,3547457),(907,3099395317538511470598),(908,4722776358269995270214),(909,4722848424660730306640),(911,224306009833544),(913,614090803558139192279955792038),(915,3481935),(916,3514703),(918,186368428949510),(919,3449175),(921,3514711),(923,8523400165938068603033),(925,1085495067505336493),(926,3514715),(927,1094507216441450673),(928,1040428282691068039),(929,508942495779250218),(930,11806492703664504242205),(940,75264635318068610969821394),(941,481935743770640398),(946,62126769537071),(949,10552406893410900205585),(952,75264635367608206870896850),(953,1950161454934712345),(962,3449209),(963,3449191),(964,71939720181063231424790694),(967,576496490189807633),(968,70373106745392),(969,1445686270402904086),(970,3408000),(971,3440768),(973,576509136654090262),(974,842273747645841542),(976,1441214007528095791),(978,1080995317913796655),(985,999917328266371207),(987,1932092074401251350),(991,117659959230487),(1004,508942495779045393),(1005,1080966175620202523),(1008,14832836817),(1010,66524816007216),(1013,8486186851289478258711),(1027,62126769504303),(1033,73148646198845033249505318),(1035,981902378725490711),(1037,576524531696025650),(1038,4722659247085215490062),(1043,1085496717980942540),(1054,39549279527957141547062042993867686055),(1056,1058448728514699406),(1058,1094495120404390089),(1059,95667176218673),(1060,3383583),(1061,2629919),(1064,136354877808745),(1065,8781492448434473517195),(1067,12550594707),(1068,4722659247634971279374),(1069,12550815771),(1070,12482994203),(1072,3481903),(1075,13872496542763753201752),(1076,1035947773545725979),(1077,3383424),(1078,71939720181062681064751242),(1079,576527280542253112),(1080,1058442681200550027),(1081,3481959),(1082,4722884455657577693222),(1087,38688024574640084908064782),(1088,9187559539074045223080),(1089,74962367014719950362837190),(1090,136903694672053),(1091,576522881690370096),(1092,3547423),(1093,29058351118),(1094,70374851567630),(1096,1058448728514674830),(1097,11142297321521979711530),(1098,1004420377198420115),(1099,128658296430691),(1100,133603213631658),(1101,1441214007528063023),(1102,3506304),(1103,576491542320398358),(1104,576520133112717354),(1105,108205613165563492789141574),(1109,1094477525801844870),(1110,11437526296992653131814),(1112,75264192524140601371189414),(1114,72846562326922064265871494),(1115,1062978716488294539),(1119,16375980203),(1120,88521223381056),(1121,132506923630800),(1122,1121523864993988761),(1123,136905506832562),(1124,1085498367852429514),(1125,106115288629401),(1126,8892389088408227872910),(1127,3506368),(1129,2351296),(1132,4169256925423617753102),(1134,1085494517749383337),(1135,986391134678147211),(1138,4722830383871055749134),(1139,1071962826737049773),(1140,8781442908839042203787),(1141,106114617548960),(1143,14832853192),(1144,1121530462063755417),(1145,136352327213111),(1146,136352328237113),(1147,106114953126063),(1148,213310893555784),(1149,136905506881720),(1150,12322934004626560786446),(1151,12550815883),(1152,842269349062525062),(1153,842267148361449518),(1154,8781708627814328426662),(1155,1058466322714157231),(1156,132504104665263),(1157,136905506963634),(1158,1094504467595583658),(1159,3416411),(1160,136905507012824),(1162,8228225255655572308142),(1163,1071952929722081295),(1167,136901614207129),(1170,1089973926577488042),(1171,106114348982425),(1172,1040432130981970062),(1173,13208413754460270542886),(1175,1121528812863299737),(1176,14631010331),(1179,74962293218737005958398120),(1180,1035930179346415643),(1181,8590114830),(1182,16644964481),(1184,842274297670213779),(1186,3481969),(1188,11806492703664302841873),(1189,3449203),(1191,8634076146023963771018),(1192,8486484158686758821927),(1193,102816753819802),(1196,16040878255),(1197,1918659564040838266886),(1198,32340684347767820887670790),(1199,3416435),(1200,11142315338119445266446),(1201,1612380482732572742),(1202,828762947891413043),(1204,1116976274834137143),(1205,11585073225236054728730),(1206,1071985919098314891),(1210,102262299353139),(1211,1802357),(1212,999919527894008008),(1213,8191340775256492564627),(1214,8855274888140710928435),(1216,1121529913650462902),(1217,9664061455),(1218,3481963),(1219,16711901397),(1220,3416427),(1221,132506923581610),(1223,1121523314097250473),(1225,1085497268072218825),(1226,8892389113697733558444),(1227,1089987120515678387),(1229,1094495120404332698),(1230,999917328870465671),(1237,1121530462198112440),(1238,9187577558973267247304),(1239,96722736381154323641933880),(1240,1914056233065988110),(1242,74962330125735402235445422),(1243,17833685210871661313736710),(1248,1094477526070542490),(1249,106114617385105),(1251,133603213631642),(1252,8966117539351138853014),(1253,133605831188693),(1256,999917328870744214),(1258,73450729886136376067539078),(1259,157236001456153),(1260,1094498968359362743),(1262,414381198463688726),(1264,16175054894),(1265,576519582350270546),(1267,1099011915513651410),(1268,8634076146574324023500),(1275,106115221397657),(1276,1558304301117038621),(1278,157234122432534),(1279,8590319642),(1281,1071985919098839245),(1283,59822521210098784730594229708680224808),(1284,8590147606),(1285,8590114833),(1289,70374851567638),(1291,1040432130579177622),(1292,100616656593031),(1294,576509136654090295),(1296,576493741612089370),(1297,576493191252230170),(1299,8486502191785355919560),(1300,8929174493463661822102),(1302,157236001693722),(1303,13208413754460270772294),(1305,1094477526070583435),(1306,116010826260627),(1309,1121529913046130869),(1311,1121530463808970968),(1312,1085498366912831664),(1313,136905506963666),(1315,11585037213481465954351),(1316,1121529912375025817),(1318,1121529911972389045),(1320,16712098028),(1321,16175161566),(1322,842273746907775115),(1323,8670969634171383144587),(1324,1396163716999209010),(1329,1121528814205984976),(1330,19193348113),(1331,1085473625216508057),(1335,224307956056145),(1336,16175128798),(1338,133055739748507),(1340,70373106712624),(1342,101716906614955),(1343,69521425950599285541626006),(1344,12953452601),(1346,576517383058546710),(1348,136902151184556),(1349,1058470170803527855),(1350,74961592138866218083991577),(1353,1666466560019808338),(1354,198463056855046),(1355,19194306586),(1357,1121526064285843656),(1359,12550619187),(1363,1933405),(1364,1121528812796190873),(1366,14832697501),(1367,13208337187767973240879),(1369,1085494518957662409),(1370,9187451429043555442842),(1372,1085498367919333575),(1373,1085498367919333552),(1375,16175161520),(1377,133605831139541),(1380,15839486109),(1381,1085496717980950733),(1382,16175161564),(1383,999917324843294791),(1384,15772475614),(1386,8781690634857973473415),(1388,1094495669891588250),(1389,120409074057373),(1392,1932094823784398907),(1393,132506923507913),(1394,1396214294534086678),(1395,133605830910133),(1399,166029477404714),(1400,1540287703315832914),(1404,1666466566462398514),(1409,71031291808897980798419078),(1410,111829881506892948957519927),(1411,1540294300318351379),(1412,132505379938449),(1413,136903762043084),(1414,75264524673637914204905686),(1415,136903761952921),(1416,15772385453),(1417,1121523865061171353),(1418,75264155666690047064072345),(1420,136904768413877),(1421,16711909557),(1423,15973703895),(1424,134156526633141),(1425,1089973926376145066),(1427,18438258805648117498970122),(1428,842273746773524627),(1430,1121529912375042229),(1432,102816619602074),(1442,1121529913717514440),(1443,8892393620597372199057),(1447,1121529912576647383),(1448,15839404232),(1449,1121529911972421813),(1452,16376537323),(1454,9187573055922657452232),(1456,819738705199775883),(1457,9187573055373639614641),(1459,1121528264047395029),(1461,136905641001160),(1462,16376488109),(1466,1117022464725639347),(1468,1842034374364004401),(1469,157236001693710),(1471,106115221397649),(1475,106113610752145),(1476,999919527893639322),(1477,132506923507916),(1478,1288079527045980215),(1483,13355924648406880313355),(1484,14765629643),(1488,1121523315305160857),(1489,1121530463137489065),(1491,16712098012),(1494,1058470172212813997),(1495,136903694680245),(1496,8855473083357954695207),(1497,16712040629),(1500,252231819058159630),(1501,16309256373),(1502,16309387445),(1504,576493741612023834),(1506,1085496717980688523),(1512,102816082509963),(1517,224854087524358),(1518,1747432393037717551),(1519,222657211752454),(1520,11806492703664504217625),(1521,1819489987075645487),(1522,120409073991837),(1525,129205167055002),(1537,1121529913046163637),(1541,136903762042904),(1542,977399328853729337),(1548,1040432681274695830),(1552,1094495120403939478),(1553,98416425255046),(1555,8966135548799832473746),(1557,8486502191235264069766),(1559,73450582456316567458594962),(1562,71939609680754869359984774),(1566,14832853020),(1569,31131758528153741401669642),(1572,16376357021),(1574,576487143736950822),(1575,11437499272096421175334),(1576,599232500440088165882096926854),(1586,126447528566823),(1588,8634058074443668545626),(1594,134155385659603),(1595,1071985919098724522),(1596,1504258906229702670),(1598,8590319638),(1599,126456051392551),(1601,10469466139),(1603,1085496717980688557),(1605,8818534579561804955823),(1606,1071959527463968938),(1607,1071959527463968941),(1612,824256600088977543),(1614,8781690634858845749382),(1620,995415378779332754),(1623,71937949244090909535092874),(1624,1117025214175502509),(1625,1071985919098577069),(1626,129207784300717),(1627,102816082665626),(1629,15772401839),(1631,1099011915781652655),(1633,15503966383),(1635,833266548525547670),(1637,132506923630768),(1639,968374537145409671),(1640,8670987648018593210506),(1642,8929066406522781909138),(1643,1657386792259166225),(1645,16175194339),(1647,102816216883354),(1648,106115288604832),(1649,134156526633132),(1651,8855306452925152616608),(1653,8781708627814932406441),(1654,1121502421899878560),(1659,6494042137350181625991),(1661,1071953480082710663),(1663,8228076619823022727334),(1667,1085496717980590253),(1669,1103484724587069579),(1670,1067475718978773158),(1672,8781704123665549222057),(1673,13577348635934797389872),(1676,1121528814205984944),(1677,216198623455821838),(1682,9187564047073665196177),(1687,13355960682153648021546),(1692,34759827421229969580310534),(1694,136349643120727),(1699,136353804386393),(1702,8597218688323234226386),(1703,106115221545133),(1707,1071984816164249742),(1709,1044952773643403353),(1714,132504104632497),(1717,119311374590104),(1721,16175055023),(1722,13208386729564038815782),(1724,71939831077705953421156518),(1726,129757339148491),(1727,1071953480082636839),(1728,119860794843274),(1729,8486502191231237406803),(1735,136905507012792),(1736,9187573055373639614631),(1738,71939794188743396533059756),(1740,97318524297280),(1742,1121523862846480534),(1744,1630361895557619754),(1745,133057081778349),(1746,981870491076845706),(1747,819740354534367366),(1748,995384038738034832),(1750,1053945129088696492),(1751,1040432681274704047),(1754,75264524642108318028071063),(1755,16175038637),(1760,842273747646120104),(1762,1071953480082612263),(1764,136902151102633),(1768,1099011914909573335),(1771,8670811983992216232071),(1774,1094477526137757831),(1775,6899911046515666509959),(1777,8191349782456284315798),(1781,9150675063626861543596),(1785,136903225057464),(1792,954879131560116373),(1794,8523238036351483216022),(1796,71939609680763665520074886),(1797,130304208887976),(1799,11437499272096421175318),(1801,136901614297260),(1802,1004423126850265222),(1803,70373710807054),(1804,1094495120404078731),(1806,824254950418882710),(1812,14630608971),(1813,98967926169768),(1817,131957100216437),(1818,75264524642109965081100456),(1819,69520318997255801788555286),(1821,1630433370859986986),(1824,1094502817254269129),(1825,1396163716999208998),(1826,6125438744705404038538038238920710),(1827,1288061932712206361),(1828,1094503914618151085),(1830,11806492703664571342873),(1833,118207768879242),(1836,842270996987723910),(1837,134702725259445),(1839,122610243788823),(1840,19193520150),(1841,10200997911),(1844,1099011913835569335),(1847,8744797145060078903469),(1851,98967926202513),(1852,1040432681274515591),(1853,6863017558368784269427),(1855,1914089222441812010),(1856,108203104088588605979025455),(1857,213858971246598),(1862,132504104591520),(1867,1121529912375124149),(1868,213858702778378),(1869,1085473625216540847),(1872,8486484144393913065499),(1876,4722848401019082498074),(1879,14765367467),(1880,8117288054694580789395),(1881,70373106745400),(1882,97315369525304),(1883,4722884429816101527578),(1884,414381199000559638),(1886,1085469777194246313),(1887,13872496542763753201720),(1888,132507124990128),(1889,8590147601),(1890,891425031574052344718489354278),(1892,767614100285683728870908674075),(1893,2176950012070290743302),(1897,1085497268072161446),(1899,16376357064),(1900,222654258888719),(1902,950361788171845811),(1907,1071985917487882413),(1908,11585037196439035723823),(1914,71939831077705953421156391),(1915,136905507037357),(1918,136905305702581),(1919,1094503917570941109),(1921,576519582752784426),(1922,1010267275345448851108805279782),(1923,7261399777570449922909246547361830),(1925,157236270161967),(1926,1062978719843737770),(1927,8929061902373466005673),(1928,19194404881),(1933,130845172359183),(1936,11806492703664235683857),(1938,9187451442788792991913),(1945,9187577548526832779416),(1946,8781492448434943303822),(1948,8781474434036165386382),(1950,136903694655641),(1955,132505379864733),(1958,1666452816124330034),(1967,1121514516997619865),(1971,9187564038827797864621),(1972,1121517817948741785),(1974,792356585258722914493996171311),(1980,134702188298408),(1981,157244792987695),(1988,252231818252861462),(1989,1085494517279613073),(1991,132506923376816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568226 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11b42b68ae10eed 0x20c428b8035103e 0x173431a86410cf2 0x206401187ef16da) (w 0xcc01487fd0002 0x11b402340358022 0x11e5c686bb01fe 0x1fba033c6cb16c5)) (q (w 0x1ff40008819008e 0x207c00880330052 0x1d3c4448b8c808f 0x14a42b181b50a86) (w 0x1b2c4c08d8f1056 0x1fbc40f80471062 0x1ff400088190046 0x2bc00880330052))) (q (q (w 0x19c1db4047806a 0x2bc00880010046 0x1f52033c099006a 0x2dec4fe898316fe) (w 0xd405780290ffa 0xcc40c87ef01fe 0x1bec35080110002 0xb3c40c80ff0646)) (q (w 0xa43fe80671062 0x4400087ef0066 0x1fbc41581b500cf 0x27a035c0110002) (w 0x261c08d89150aee 0xcc1268011076e 0x19c0d68035015e 0x11c011806b15a2)))) (q (q (q (w 0x2b8c23f84f08067 0x19e45ac849d049a 0xcc011893d0b8a 0x1642668818806b) (w 0x1c343e180e901fe 0x43f7824d08ee 0x2afc15a87ab04f2 0xdd4464854b006a)) (q (w 0xf2421685b503fe 0x4433c8b59093a 0xcc49e85c50bb2 0x39c22040478046) (w 0x1dd4373872704b6 0x264c22382790ef2 0x6ac5de8047012a 0x13742e28abf0556))) (q (q (w 0xcc49e80110046 0x14940b88da480cf 0xe3c68583b90996 0x118c3fe802915a2) (w 0x1fbc30d8619059e 0x3de431a86790002 0x2ef44188b59061a 0x137455f82ab0356)) (q (w 0x11c55c80350022 0x24f401185d90b8a 0x17a01ac0670066 0x111c04a80350a52) (w 0x2afc13c80471326 0x24f401185c50bb2 0x13e440f40358066 0xe3c48781430a0e))))) (q (q (q (q (w 0x224c7bc8d950dbe 0x145c13c82ab0562 0x93433c8abf16b2 0x171400880010fde) (w 0x262c0ff80351056 0x24f42ec88c90806 0x2afa023c0230066 0xd402385350e7e)) (q (w 0x8c019893d0b8a 0xa9425940238022 0x4401187e3127a 0x1ff41a588308067) (w 0xa46a3862d01e6 0x4400087ef1032 0x1fc3ad40358f86 0x8c3f182a50166))) (q (q (w 0x35fa023c82d0022 0x1f47c480470156 0x1241c788ff0286 0x49407787410ffa) (w 0xd401281971062 0x23bc5568493103e 0x2afc00087ef0792 0xa941dd83370bba)) (q (w 0x24241868e9b0b9e 0x17440d58a670f86 0x24f401187e30022 0x1ff201ac0330a2e) (w 0x5c41c780ef13ba 0x1fbc40f82fd0812 0x2afc41683bb0002 0x299c3e18e9b054a)))) (q (q (q (w 0x24f401187e30022 0xd47c583010a2e 0x6ac53382a50776 0x1f8c00880330ba2) (w 0xc3433b893d0046 0xcc2e881ab1212 0x24f401187e30022 0x441e8d78806b)) (q (w 0x11e00880230fc6 0x76467d802f0995 0x177400882a50002 0x67a017c0230fc6) (w 0x1d7c444802f152e 0x5c4520852b0b2e 0x19dc418814314ea 0x11c01881f3071e))) (q (q (w 0xd4415802703fe 0x6ac74d8a67061a 0x20b41dd89090002 0x177400882a5157e) (w 0x17442dd80230fc6 0x132a017c93d0066 0x1c42b8997116a 0x29046d48cd5071e)) (q (w 0x7cc01889090002 0xeec2ee860f0156 0x4401187e3054a 0x19dc23086528067) (w 0x1c4428780ab0066 0x7e40f581f30c1e 0xbc0d38ebd0086 0x177448483bb157e)))))) (q (q (q (q (q (w 0x1f8c000893d054a 0x6aa017c0110046 0x1f8c14b8dc91dfa 0x44017822f0046) (w 0x49422d87fc8067 0x1fbc01187e30c26 0x231a01ac0110002 0x1af4231869d15ca)) (q (w 0x31c3fe845d1d72 0x19045d388bf0a2e 0x1f0c07780351062 0x372400081ab0fde) (w 0xdb41b28337045e 0xcc1dd802f076e 0xce00880230fc6 0x29441608cbf1af1))) (q (q (w 0x20c40d6831f0c82 0x1af409d8f890d3a 0xa5c3fe8e470292 0xdb43e180ef066e) (w 0x372477e81ab1a9e 0x8bc3f780230fc6 0xd60088001005e 0x8c3f18215018d)) (q (w 0x18742318c8a8087 0x1bd403f895f04e6 0x90c1678e0f1772 0x19e441886350baa) (w 0x1f5428e8ba70cee 0x3bc02187fd006a 0x353c19b836d0f86 0x3bf40d588eb052e)))) (q (q (q (w 0x401987ef103e 0x8bc01187e31b92 0xba019c011005e 0x2c2c5d74035815e) (w 0xbc0378bae8087 0x37240d580350066 0x8c3f18011005e 0x2a42168078805f)) (q (w 0x22dc2da867902ea 0x8642e682730496 0x178401788eb052e 0x4401187e30066) (w 0x8e04288fc8023 0x2faa017c0110d85 0x44364403392da 0xc8c023c6fd006b))) (q (q (w 0x113422481668093 0x19e0088ec280bf 0x19b2035c1ed1061 0x27fa036c36f1aae) (w 0x1a04429406f8022 0x199402c837080f3 0x19d412385d5191e 0x10434081ab0cee)) (q (w 0x33b40d54041801a 0x221a03ec8f711d6 0xce406440838022 0x37204cc1e3059e) (w 0x2434418409d86ba 0xa42e58042813f 0x2961b28efd1766 0xbca053c47b1061))))) (q (q (q (q (w 0xb7c41840a98c26 0x2be17188308157 0x20c2059c6451061 0x18b441840c38c52) (w 0x3262988830818f 0x14da06bc8ab1061 0x188c41840dd8c26 0x38e313883081c3)) (q (w 0xec2072c6211061 0x184c17840e78022 0x46e320883081d7 0x196208ec6471061) (w 0x11e441841258022 0x52e31288308277 0x17c20acc0110bed 0x442f941678022))) (q (q (w 0x5c6173883082d3 0x20c20bac2eb1061 0x441d6418185d2 0x67e00885f8832f) (w 0x21620d9c0111275 0x266c41841c18022 0x7b6309853483c7 0x227a0f9c9d91061)) (q (w 0x293441841f98022 0x86e0088a1c83fb 0x1c6210ecac31061 0x4443542418022) (w 0x966008886e8497 0x1e5212dc0110f2d 0x4444e42658022 0x9b6008867e84cf)))) (q (q (q (w 0x288a137c01113c5 0x272c41842958022 0xaa60088a08852f 0x20c2157cb4f1061) (w 0x2cb441842b196ba 0xaee56c8830856b 0x2f8215ec8831061 0x4443f42cb8022)) (q (w 0xb6e6178830859b 0x21d216fcc031061 0x242c41842e38022 0xba66e8883085cf) (w 0x20c2175cddd1061 0x294441842ed9132 0xbc63098dea85df 0x20c2179ce691061))) (q (q (w 0x2d4c41843019b1e 0xc3e61388308613 0x20c218fce191061 0x445104329968a) (w 0xcd60088e4c865b 0x20c21a5c8451061 0x2b9c41843539842 0xd960088e1686b7)) (q (w 0x1e421b4ce411061 0x2e9c418436b8022 0xe1e47d883086db 0x20c21caceff1061) (w 0x1b2c418439f9476 0xeb6008848e8757 0x25221d8c0111899 0x4447243bb8022))))))) (q (q (q (q (q (q (w 0xf6e0088c7c878f 0x3c821efc0111781 0x4450543e18022 0xfae3098b2287cb) (w 0x3ada094c1291061 0x18441843ed8022 0xfbe4f3883080c3 0x20c21f9c6131b45)) (q (w 0x184c78743f79b22 0xffe008878e87f3 0x20c2200c6131025 0x1204418441793aa) (w 0x10be30989b4885b 0x28a221fc0111425 0x184c62844418c26 0x111651988308887))) (q (q (w 0x20c2069c0d31061 0x4437140218042 0x116e00884f6889b 0x20c222ecef71061) (w 0x1a1c41844619c92 0x66008801888ef 0x1ada23cc9c11061 0x184c492447b8c26)) (q (w 0x12060088a7888ff 0x20c2243c0110e1d 0x2444418448d9486 0x125674b8830891f) (w 0xa2a24bc0110e89 0x4440e428b8022 0x127e0088f6c8937 0x2a12007c011001d)))) (q (q (q (w 0x4478144a18022 0x12ce00888a08957 0x1c6a263c011135d 0x443cd44cb8022) (w 0x1226244883089bb 0xd5a00ac0110029 0x184c25a43578022 0x138e4e38830896b)) (q (w 0x20c205cc0b91061 0x4440d44e98aa2 0x13c6309869e89db 0x4e227bc6130ce1) (w 0x66c41841398022 0x13e65dd88308337 0x632281c0111d65 0x44355418d8022))) (q (q (w 0x64600881908a0f 0x2232097c011025d 0x4cc418450f8022 0x3600688308267) (w 0xe120bdc01102f5 0xd3c41843858022 0x75e00881d6869f 0x20c2103c011040d)) (q (w 0xbfc4184025804a 0x14c60088eb485ff 0x104a17bc2f71061 0xb9441844138022) (w 0x14d6332883085cb 0x41a29bc0111d51 0x4416e41078022 0xf8e00883e285bb))))) (q (q (q (q (w 0x115a21bc613086d 0x272441844578c26 0x10e600884388a73 0x265a20cc0110831) (w 0x354418453d8c26 0x44309842281ab 0x5fe008817e8847 0x20c2239c01108e5)) (q (w 0x4411d44c38986 0x8ee309850c8023 0x61208bc1171061 0x292441841858c26) (w 0x4fe09f88308a1b 0xfc2020c0411061 0x335a1f8c361162a 0x1024016454b90a2))) (q (q (w 0x15367468ce6805b 0x39fa2a7c0a7129d 0x13b22a8c26d0a56 0x1a8c1648ee90606) (w 0x15946ba42c9806a 0x15560d388808aa7 0x155e3f482cf0969 0x20344078e810fd1)) (q (w 0x157616785068ab7 0x1f8a2b6c4c70fc5 0xb04063456f9986 0x30e23180c28ae7) (w 0xbba2bac1430551 0xd2c304457f8ba2 0x92c385458186d2 0x91440588f50872)))) (q (q (q (w 0x336c55d82ab1c56 0x17440d281a90622 0x1f94405424591de 0x1ed420988148873) (w 0xaac14d87e30872 0x9b2156c279055a 0x2541f1458390e6 0x20643f1882d1056)) (q (w 0x1eac22c86108b0b 0xf8c23b80870ac6 0x20b463f882b04b6 0x16121f1c3111016) (w 0x2aec7c785dd0bb6 0xab647785d1055a 0x1ecc4b4879308b5 0xe440b28e370016))) (q (q (w 0xc3c3f182791c56 0x1cec30885dd0582 0x141455980e9019e 0x378c1b4834b0b02) (w 0x914156800d014e 0x6940d4831111de 0x174433c851b0ba2 0x14c2122c5d105de)) (q (w 0x15f42e8861104ae 0x21e04383c684af 0xab613c829b0fc6 0x19b43f183370775) (w 0x1eac1568ec10bba 0x202c41582571612 0x1744477857d0a32 0x9141f980350e26)))))) (q (q (q (q (q (w 0x202c19f8530861f 0x1f8458786110f86 0x23bc2be851b061e 0xc3e12283f30ba2) (w 0x161a1a5c459168d 0x34643f0829b02fa 0xc4418785db14c6 0x1744477857d034a)) (q (w 0x186a0bec24507e6 0x5f433c430f8626 0x5f6122826b0ba2 0xf2476085db07c5) (w 0x2afc2e88675023a 0x8433c42458fc6 0xda62be834a8627 0x17441b48aad1b6d))) (q (q (w 0x346414d8e3486d3 0x95c40543e3834a 0x95e6db8aad045e 0xda409580850f55) (w 0x9b4393881f105a 0x174417781ed0816 0x74c0028d808257 0xa6c06e8ed31dce)) (q (w 0x176c68c83e3155a 0xc4412b84470256 0x1744177817d034a 0x1cbc0c2412b9b6e) (w 0x2c2c587881904b6 0x36dc290812b09a2 0x4ae0be85d105de 0x91440c418584d6)))) (q (q (q (w 0x202c1a085310626 0x61433c852102fa 0x74e0958cb10ba2 0x842b18aaf1031) (w 0xea41d142458696 0xeec14283e10672 0x1e1c122849f0f6a 0xd412d87130dce)) (q (w 0x205441f88391e8e 0xc4465887e303a6 0x4ac0b6817d0462 0x17440c2867905ee) (w 0x2aec13c843882db 0x5b44198f470bb6 0x17440c282f70256 0x9e421c883282db))) (q (q (w 0x4f4095816d157e 0xbf45a8858a8257 0x8bc2e881a50cf2 0x4f6095817d0556) (w 0x18fa0b6c4811015 0x1a6c3bd8755140e 0x61619c833d0d8e 0x1f8c6d0825105b9)) (q (w 0x19e476085170bba 0x1fec0c285310902 0x174411885e71002 0x261412d894b0f0e) (w 0x3c1a0e9c17d04da 0x9a117c1b504fe 0x6942ee8027842a 0x91411787e2848b))))) (q (q (q (q (w 0xc442f384810a62 0x61412d87870462 0x19d431a861b058a 0x174411885e703a6) (w 0x74e12d894b0f0e 0x1eba117c42b104d 0x17447608d25055a 0x197c2418d4c84af)) (q (w 0x20641d886a50afa 0x1a0427b81d703fe 0x192c3f181b504ae 0x19d421485170c6a) (w 0x14ac19388230cf2 0x19542e8831103a6 0x74e0be81ed045e 0x203c6d081ff07d5))) (q (q (w 0x20243fc880f0a56 0x6a4188822f03a6 0x4f4136898503da 0x27e441041d382fa) (w 0x20d43eb86790a2e 0x243c135822f03a6 0x5f409585d104ca 0xe6c1f641d383da)) (q (w 0x75e75087d7101a 0x7fc4c58c690309 0x25ac1c08341029a 0x8c42f3839b092e) (w 0x1a8c38982cf03da 0x96c4a58787006a 0x4ac09e81d303ae 0x18d42ab425782fa)))) (q (q (q (w 0xa2c0ff898b0cea 0xc4412b8809029a 0x7b40be813d0ba2 0x8bc0b9414d83a6) (w 0x5342e886750c6a 0xb3c12d894b03ae 0x4f409581ed03a6 0x23d40a0414d82fa)) (q (w 0xdd417e867882e7 0x17441f1857101ba 0x5f4188814d04d6 0x4f4479414d8256) (w 0x5b40a685d105de 0x148c218858b04f2 0x19d4177849d05fa 0x4ac09e814d0cf2))) (q (q (w 0x4ae0d285d102fa 0x4f63f3850f0fd9 0x141406980cf06a5 0x18d42b940d385b6) (w 0x5b62ed8b0c829b 0x6aa0e9c1ff0aa1 0x86406e41d79aae 0x1a0413a827100ea)) (q (w 0x37203ac1cd0356 0x8be0058c9d044a 0x12042b183371ab5 0x92c3b4829319ae) (w 0x9ae074848684af 0xc5c51f830d0355 0x202a138c2a10536 0x48a12bc7ab04ae)))))))) (q (q (q (q (q (q (q (w 0x48e0fc83f5100e 0xd5a155c341032d 0x44421b42ad866e 0x21e144808685b7) (w 0x19da144c7b704cd 0x11c19040e581ca 0x2ee2ec80ba808f 0xb761dc88eb1511)) (q (w 0x1fbc030854d12e9 0x41b1812f0002 0x23ac0d5412f85ba 0x3a341dc8ce1025e) (w 0x1f54624881e825f 0x6b47c4814902ae 0xc343e180ef0f12 0x1ff468881ab14ce))) (q (q (w 0x242419b82a50bba 0xb7600087ef0256 0x16ec0ff84b3103d 0x330c760847f0a4a) (w 0xb744658031022e 0x17743f7882d0256 0xbde4848001054a 0x3b0464685bb03a5)) (q (w 0xb7412288cb022e 0xa9448482f71056 0x74e000882d0bba 0x2a24465823b022d) (w 0x4bc1d981d3022f 0x8ec0d280268477 0x9e09780010766 0xc3c75f423b876e)))) (q (q (q (w 0x20cc31a88970aa6 0x252c0528ce300c2 0x6ac12d87850f0e 0x9c6a7823b053a) (w 0x20b40e9882f0fde 0x18a013c0011056 0xeda030c7ab010a 0x1ca403082a3022e)) (q (w 0x239c29282671c52 0x20bc01380311986 0x7a013c82d03a6 0x1a840a487d50326) (w 0x206407f82670552 0x9c3fe80010fde 0x2c7c40f4031825e 0x1eaa031c7fd087e))) (q (q (w 0x3bc3e181950ed6 0x1fbc13380630d42 0x9c01887fd0002 0x5241c24027825e) (w 0x40c981950faa 0xf943b58e628063 0x99c35080310f56 0x18e00087ef0ffa)) (q (w 0x1fbc3e180ef0365 0x2963d580850002 0x1c7c20c86371065 0x101c1e784d109ce) (w 0x184228846b06a6 0x3a407d8143028a 0xf9403386a10e52 0x23043ea804b04ce))))) (q (q (q (q (w 0x1eac02e8085014a 0x20bc09787ef074a 0x20ac340882d03a6 0x12e00080270bc6) (w 0x253c2318a9f0c3d 0x18c3408bd1112e 0x178c12d894b025e 0x2d842a74061804e)) (q (w 0x24c4030834f06a6 0x256434083850286 0x64c000802700c6 0xa4097804b032a) (w 0x11d2013c12f00c6 0xa2424580c50e5a 0x13c04883d10942 0x27f2025c1b30552))) (q (q (w 0x18607f84971096 0xb04256846302b9 0x3cc13381f90e66 0x29607f81f880c7) (w 0x6a41aa8ddf0b59 0x45e0178188818b 0x4be538800d0051 0xcd44eb837b14b1)) (q (w 0x8d43684145867e 0x8ee010836c83a7 0x222407389170315 0x58c005429d8e26) (w 0xa960e584151606 0x70216ec0291015 0xcdc1b087c301e2 0x3140e281aa85ef)))) (q (q (q (w 0x232c0ca88ea818b 0x1f7c15481390f7e 0x1f9c3e6814900de 0x4e658f80011032) (w 0x55604581550311 0x71624c851f0cf5 0xbf63e180ef0551 0x33da186c00d0a4d)) (q (w 0x212c073430f8532 0x21040ec43138312 0x10fc40f41d99122 0x6940fd43278ffa) (w 0x390c02782d883f7 0x1bf45168b7b0646 0x1a0467542d99112 0xd2e3408904866b))) (q (q (w 0xd7c0e388b10abd 0x7520e3c5790d02 0x48c3fa43578236 0x294c15e4123900e) (w 0xb941fe81d109b2 0x324006800507ba 0xaf62ef802483a3 0x1c2c3d082490a05)) (q (w 0x25400c42e58496 0x23d44034363806a 0x1a2a1c0c3a506d3 0x200a046c093011a) (w 0x97c0ff8379071a 0x2fc17c8bdd011a 0xc8418e87e50582 0x1fd45d888430492)))))) (q (q (q (q (q (w 0x218412d869d0702 0x2361d282e504da 0x32dc48082e10355 0x102c56640938722) (w 0xa4e14984728493 0x13ec02784250e2d 0x134c202836509ea 0x7ea172c46d09aa)) (q (w 0x12320fdc681077e 0x7ec299836d09fa 0x66a1c0c059061a 0xe0626883810a1a) (w 0x1f543d5814900cd 0xab428143858ffa 0xe961cd8149055b 0x9e40ff81370c9d))) (q (q (w 0x99c1b583df0d42 0x33421d9c39b0292 0x6aa019c6810066 0x2543f18f351e72) (w 0x2faa1dcc68100fe 0x11fa1ddca2d0286 0x400689f7124e 0x336066806a877f)) (q (w 0x20ea1efc0ff0365 0x13a434143e18a56 0x1f8c5d8804687c7 0x5340fc40478fea) (w 0x149429c414d84b2 0xfb6292897a87d7 0x4a203dc1a700f5 0x176c25b400d801a)))) (q (q (q (w 0xfd6292854e8253 0xc8a1bec37d075d 0x3fc25043af85a2 0x1a14567892a880b) (w 0x165411b820e880f 0x35d2107c4091b42 0x2e419842378b06 0x10ca05cc17105d6)) (q (w 0x6440fc82670c2a 0x25920c8c34301e6 0xbae0cb8383066e 0x10b40c085291145) (w 0x14a44b182768303 0x6040058415044a 0x30a0c0c5e100fe 0x30e4338af10c6a))) (q (q (w 0xc12112c40d172d 0xd1c31d80d9058e 0x1a3c1e086a9072e 0xaa206cc1bb0da6) (w 0x1542163c32d062a 0xf441b240118022 0xcb64be87f4860b 0x10e58d85210085)) (q (w 0xaa21c1c4bb1831 0x12e431543c190b6 0x331c199440b9cf6 0xace15988dc881b) (w 0x676140835f0339 0x36d46ce83510355 0xa060ef8571016e 0x2c241a8c4df0af5))))) (q (q (q (q (w 0xbe40cb42818502 0x102a16ac2d5068a 0xc340e68c190b5a 0x3c6c191440b8a4a) (w 0xd437e82cf0ad6 0x231479e81d68833 0xb820ebc0590d02 0x7fc09b42e18286)) (q (w 0x99c35081890516 0x15ac6cc87aa884b 0x143c13c8059010a 0x10960ab842505fa) (w 0x20ac7bc84551065 0xcdc1c183310086 0x12043b480e90faa 0x92c21f83b3055a))) (q (q (w 0x1fbc000880b02ae 0x1494186881f084a 0xa9c14c882f0356 0x10943f7827908f6) (w 0x1494186881f0ffa 0x1204148882e8087 0x1a2c19b82490d26 0xb41698331105a)) (q (w 0x73414a81ed0582 0xe641cb827503fe 0x22c048813701d2 0xab439e898500fe) (w 0x99c136850f087e 0x440581570d02 0xc3440f84250fde 0x214287402d8a4a)))) (q (q (q (w 0x1ff401680430f56 0x1f8a016c525103e 0x55c016804380de 0xb6292881f0ffa) (w 0xc0c30d8249112d 0x2f8c16a83450a06 0x252c0768bdf0dde 0x92c12d81b30e16)) (q (w 0x1eac3e1828103da 0xa1c1428059105e 0xb41bb830d049a 0x544000880b0622) (w 0x6aa140c525103e 0xa043f18601191e 0x45c0a18b310d02 0x32dc0d54281805a))) (q (q (w 0x1044697882a850b 0x33fc06e882d03fe 0x6940df86cd024e 0x6f2093cb31050a) (w 0x49430d825f0a76 0xe4416a863903fe 0x2f7c36a86ef17c6 0x9fc3e1834d01da)) (q (w 0x3a409387e300b2 0x1b9c3c1894b130a 0x96c13681b30e26 0xa0441980350496) (w 0xc3408b814302a2 0xb41bb8525103e 0x496000880b0622 0x202c093c0190069))))))) (q (q (q (q (q (q (w 0xd3424041518002 0x18043e181bd9066 0x5443f18285045a 0x202c01681431662) (w 0x45e08b81250002 0x73420488970955 0x7fc1118275105a 0x1fc04a81370fc6)) (q (w 0x207c1868681022e 0x41a08bc02d0a4a 0x20b425985bb154e 0x6ac170881f03fe) (w 0x225c3a081c30016 0x88441684090956 0x1bac3d581ff042a 0x1fc042813704ea))) (q (q (w 0x24a092c81f0d02 0x1aca049c1c3039e 0x37441685610812 0x24e34080930696) (w 0xcc4168897041d 0x3d40a1809303da 0x4940d9818901f6 0x261439483770fc6)) (q (w 0x99c350815504da 0x1f0a019c81f0fde 0xcc126819900b2 0x45c3f782670d42) (w 0xce0168525061a 0x1fba049c0ef07b5 0x2543e1809302a2 0xcc13c87e300b2)))) (q (q (q (w 0x1304697882c822f 0xdac0b78985164e 0x72c130800b04da 0x16b40f6882b037e) (w 0xd241a281b10816 0xb41bb830d066e 0x45c126803304f2 0xbc0aa80011016)) (q (w 0x9e42408525103e 0x6f4000880b0066 0x4405803304f2 0x337c78887aa824b) (w 0x1f0c08681ef0532 0xcc016802f024a 0x30340eb402f822e 0x1f942408833066e))) (q (q (w 0x1eac15182991016 0x9e40c48a6500fe 0x99c35081170066 0x38aa086c02f0fde) (w 0xe3c47881f50616 0x20cc19b88c50722 0xefc40587e50902 0xb408681431262)) (q (w 0xbc3f7803304f2 0xcfc240402d8a4a 0x3bc00f82a31016 0x99c350802d0f86) (w 0x9e408b802f0fde 0x31fc024402d8066 0xce65d8026805f 0x12613a8a7d04ed))))) (q (q (q (q (w 0x43601689d10791 0x19b208bc02d099d 0x49a092c337181a 0x7d42af4127850e) (w 0x15c255415183d2 0x12fc3fe405780aa 0x1220b7c80b0fde 0x1f8c03f8d5b03d6)) (q (w 0x1a041ed81b3031a 0xcd4792418d805a 0x382c1764199920e 0x121418441b186aa) (w 0x19d40d8804112a6 0x254c55a4041805a 0xd5472d86688363 0x6fe10a87e2837b))) (q (q (w 0x2cc28489530cd1 0xb429341cf8612 0x7a60b28a5483af 0x6ac73b8eaf026d) (w 0x1f8c00f88850a3a 0x6cc1ed86a10faa 0x13443fe82670766 0x3c4000880b1a8e)) (q (w 0x4de01688190f86 0x20bc0d983b904ad 0x1f0c07880011ece 0x206409b81bd0356) (w 0x13440168d4703ae 0xb43b98818837b 0x1f5401e880a83eb 0x52420c81f9003e)))) (q (q (q (w 0xbf40d982cf0d42 0x3cc34087fd04ce 0x7d200fc02d1032 0x3cc01a81f90582) (w 0xb416e833f1032 0x14044a9403d8fde 0x7a079cb1b175e 0x1f0c0de87ef007a)) (q (w 0x69c078818c803f 0x1f0c0168819003e 0xe1c08d8040803f 0x7c186403d86da) (w 0x6f619b85028083 0xdb4247857711dd 0x4de09b804083eb 0x202c24a819300f9))) (q (q (w 0x1bf43ea87ab028a 0x2143f186a10e16 0x99c12580350292 0x3c417e81b307b6) (w 0x1f63fe802d1032 0x1fbc15a818d026d 0x7c6a384d100fa 0xb440c87c301e2)) (q (w 0x50c65b87e280fb 0x1f209bc2a907b6 0xb46a3801f007a 0x1f40e7818d09a2) (w 0x351c268804101e2 0xb440c801f0f86 0xc8c16080a2803f 0x206201ec1b50e0e)))))) (q (q (q (q (q (w 0xd340074041805a 0x1c2c13386a10d6a 0x20cc02783e70496 0x1a8407889d70366) (w 0x1f600f804104ce 0x206441981910fdd 0x28e016801f00fa 0x6ac2e6821f013d)) (q (w 0x360028395001a 0x4740058ad50791 0x341f7842d1406 0x1f8a006c6810192) (w 0x16c0a6409f8776 0x1f8a02dc34304ce 0x16c419414597d6 0x28c00f87bf0fde))) (q (q (w 0x1f0c016807d1032 0x1f678d8e4280b7 0x1a9c1a480db006d 0xf341d982cb0d62) (w 0xc347800f08be 0x11c4233880b0ffa 0x1c2c00b804f095a 0x6cc35a86a10e66)) (q (w 0x99c12584dd0552 0xde00f804101e2 0x384c6e08e591c09 0x6740f4819d018a) (w 0x7c09b84a11056 0xb4211803700b6 0x28e02080f1003e 0xb743f7833f001d)))) (q (q (q (w 0x1ad4350870b009e 0x99c12582a90366 0x28c01b802d01e2 0xf22007c01f0082) (w 0x35ac333813b07f6 0xad405981fd06aa 0xde02d802d0356 0x118c08d82f3064d)) (q (w 0x7c1338733095a 0x128441540a380b6 0xb401b81c701b7 0x3c4051805b003e) (w 0x1f8a01bc00f0082 0x347998325042e 0x46c1b6815d012a 0x1ccc03f84ad08c6))) (q (q (w 0xb413381b301b6 0x3c4051805b003e 0x3601b800f0082 0x3c00681710781) (w 0xd5a006c04101e2 0xde1b8805b005a 0x5ba051c00f0619 0x3c440587ef067e)) (q (w 0x118c18481aa8277 0x5361338733095a 0x142427789531355 0x2cc0e783090922) (w 0x532059c05b005a 0xb620b7c05b003e 0x5c2af87ef035a 0x1ccc2bc84af0796))))) (q (q (q (q (w 0x99c01a81b301b6 0x5bc02d801f0d02 0x4ec1bb80f1001e 0xda0b7c041001a) (w 0x4ec0b780b3034a 0x3c020800d0146 0x186c4778976801b 0x15842af85290aee)) (q (w 0x1bf41678323035a 0x1ff43f783cb12be 0xa426e8265006a 0x206402d801f0d02) (w 0xb43df802d0002 0x3e0eb800d0002 0x19dc031851d0271 0x46c01481d5066e))) (q (q (w 0x206402d801f0d02 0x75c007802d001a 0x206400f80da801f 0x3c000802d0f7e) (w 0x2a006c7c3001a 0x1fc19b80791282 0x34340818b053a 0x3064082822e801f)) (q (w 0x1fc19b89291cf2 0xb4340818b053a 0x120200fc1cd001a 0x1a0447a880b00fa) (w 0x1a845bd80350dfa 0x131a01bc7ef04ce 0xeec424870b11ea 0x1d419b853080b7)))) (q (q (q (w 0x3a450b8c190706 0x16401683e7003e 0x99c3508035001a 0x18e0208037003f) (w 0x6aa03ac1b10509 0x1eac3fe8f350362 0x117c03f84190286 0x1fbc07f8b7b145a)) (q (w 0x1a8402c86811016 0xb400f881904ce 0x3403184d11742 0x1f642e881e80f3) (w 0x1ff420d8b0f00e9 0xf3420c898f1a72 0x202c3f783cb07a6 0x13742568143009e))) (q (q (w 0x16434082a90366 0x99c3998063001a 0x1e4016801f1032 0xb400f88190196) (w 0x383c1d38098803f 0x18e1b380de809f 0x1e6545850b17d5 0x2c46681051c39)) (q (w 0x115c04d800d0056 0x1ff204cc415001a 0x149c006805900f2 0x26401b4079805a) (w 0x3402c807906ee 0xb440c852703da 0x21441494079803e 0xf440428079105e))))))))) (q (q (q (q (q (q (q (q (w 0x2064405882b0f56 0x6aa03cc01f005a 0x1054006802b013a 0x149c2e48041006e) (w 0x16400f81ed005a 0x375c2544041801a 0x2a2c15281ef0a16 0x1ff420a800d175a)) (q (w 0x149c0f6800d00b2 0x16c3f74099805a 0x26440c880b0ffa 0x7c0068059005a) (w 0x864786405b80f2 0x38740d681ab1a1a 0xac1e881051256 0x20bc419882b0016))) (q (q (w 0x7b4293841508ae 0x96c3c3800d00b2 0xddc40c8037005a 0xb400f804100b6) (w 0x2b2c15c800c8083 0x3402c80411a0e 0x7c0f6802d0a4e 0xfe465a81aa80b7)) (q (w 0x7b400683610056 0x3fc027856a8057 0x1bfc40587fd0fde 0xac01a86fd04ca) (w 0x1042c7824d1032 0x149c0068059082a 0xae00f81ed005a 0x2c3c5b381990355)))) (q (q (q (w 0x2a2c63b84ff1636 0x16c0158223175a 0xb434085270082 0x7c0f6800d00b2) (w 0x341ae83f88057 0x31e423785448083 0xd62027c68107a2 0x13c2a2807f0ac6)) (q (w 0x1eaa027c29b07a2 0x103415380e907ca 0x16434081ab0f12 0x3434305405b801a) (w 0x158c0d6805b0536 0x225c1e8854105c6 0x96c3c3882d1056 0x2064015801f0d02))) (q (q (w 0x3402c8041005a 0x3a4084800e8083 0x2a007c00d00b2 0x7bc59484530d9e) (w 0x3e0068059001e 0x3c0d683d105c5 0x20ac13380350d42 0x10440c880b105a)) (q (w 0x3e015802d003e 0x207c72f84190365 0x225c132895f160a 0x1a0440587fd0fde) (w 0x10640c802b003e 0x1d202dc02d001e 0x99c35081870286 0x134407981aa80eb))))) (q (q (q (q (w 0x26614d824480f3 0x1014268892f00f1 0x16404c8527006e 0x20643f7805b001a) (w 0x7c415802d001e 0x199c1858e7a801f 0x6b42b18361065e 0x4c417185411066)) (q (w 0xb440c800d07a2 0x16b202dc25b0f0e 0xb8c41981ad06c2 0x225c02d83d10262) (w 0x2064416882b105e 0x3c12d8787001a 0x16e015802d003e 0x1b2020c02d0082))) (q (q (w 0x3fc5bd807500fe 0x99c350800d0d02 0x1d610d84d100db 0x16409883d11066) (w 0x206412d8787001a 0xac4168041005a 0x3c417801f1056 0xe12007c05b0fde)) (q (w 0x3c006801f9386 0x106253800c8057 0xb402080290055 0x3e0068059001e) (w 0x1fbc47a80610fa9 0x16e04e800c8057 0xf12030ce6f0cf1 0x1e601682a100f6)))) (q (q (q (w 0x1ee0fa8f6906d9 0x1f543fe83b31015 0x26e28e84f88133 0x2760eb8099001e) (w 0x3402c851d00c1 0x26404e81ab03ae 0x20641ef87ee80c3 0x9cc051c07f005a)) (q (w 0x147433c8e0b048e 0x75c00680590d02 0x26404e81ab00c2 0x175c28e867280c3) (w 0x3840a88e150786 0x382439b8daf0986 0x1a041ae8a1900b6 0x69401681d7001e))) (q (q (w 0x16e00680590386 0xb406481a10e45 0x3402c81c3001e 0x1a40728512813b) (w 0x28c436827702be 0x26402d800f0a3a 0x75c01680790e46 0x3402c81c3013a)) (q (w 0xc0202dc0610d02 0x18402d836f0af2 0x31a02dc00d001e 0x3c05581f118ea) (w 0x35f42da406183ae 0x1840d582190b9a 0x75c00680590d02 0x3a4025882a80c3)))))) (q (q (q (q (q (w 0x16400780611c3a 0x20640eb84f3001a 0x2afa030c05b005a 0x6ac00680590542) (w 0xe1428e84f91622 0x1f62034c1d7001e 0x23d43d5882f0196 0xb440c80691016)) (q (w 0x7ec02c406980c2 0x13e203cc1d7001a 0x26603c81ab001e 0x1f543f788f50161) (w 0x26427e80c70ffa 0x6ac0f8802d1032 0x18400781d700f2 0x3c0d5809b00b6))) (q (q (w 0x16c030807903ae 0x202c01587fc8133 0xae030802d1032 0x14740c7815b1d61) (w 0xec438800b0056 0x1640348099053e 0xca2015c1d7001a 0xe1c2758b0f0b96)) (q (w 0x1e448f800f001a 0xac03081d7001a 0x3bd4027402b80b6 0x1a0415384db126e) (w 0x36201dc02d1032 0x54c027841d089e 0xa3c417830518f2 0x9342a5808514ca)))) (q (q (q (w 0x994419800d00b2 0x3c415804b01fa 0x1ca435081d709e6 0x1da401a871304ce) (w 0x8c412d87870496 0x2c6e2892a80c3 0xec14c8039105e 0x6ac03087ab031e)) (q (w 0x1ca43c38e1d027e 0x99c12d87d501d2 0x20cc1d283d10096 0x1a0440587fd1056) (w 0x2064279800d00b2 0x14cc2168311005a 0x75c007805b0056 0xde01b88188073))) (q (q (w 0x6aa01cc039005a 0x25c73b8f3911d2 0x13c417403b8d02 0xccc01181ab035a) (w 0x1eac39487871c3a 0xec133825b01d2 0x1b74415800b0096 0x3c1b0839f085a)) (q (w 0x2064279800d00b2 0x75c0158533005a 0x1232011c03900b6 0x341c0804508c6) (w 0x1ccc2998819001e 0xac016802304ce 0x12a011c03900b6 0xae41587ef1cbe))))) (q (q (q (q (w 0x3264005889509c5 0x3c016817111be 0xe60eb800d00b2 0xde0168023006e) (w 0x2064006806d00b1 0x263c0a6403b805a 0x1d409b84d10796 0xdc3f78e5f0076)) (q (w 0x75c0068059001e 0xb401180391032 0x75c279800f0056 0xb401180391032) (w 0x3400f8058801f 0x1640208029001e 0x36007802d001a 0x3e29786990e91))) (q (q (w 0x35ca00fc00d14e1 0x345294023801a 0xb5c76c86ee8057 0x1f8a016c2f9017e) (w 0x3465d40379976 0xee74c86928073 0x1f8a020c00d15a1 0x1bc01b40458072)) (q (w 0x13e0068682806f 0x20bc02cc095024d 0xe6c163849680b7 0x186125870b0292) (w 0x1f8c034c00d1985 0x7c417805900db 0x1e607d818a80eb 0x202a04bc3531031)))) (q (q (q (w 0x164421409980ea 0xdf47418bdc8137 0x41c40f409d8312 0x207c71481768147) (w 0x1654048820c8163 0x107c2878da102fe 0x207c03e8e290146 0x9242f3882d112e)) (q (w 0x26408f898903da 0x32ec21740b38ffa 0x31e006809903da 0x1ff44f08c8300dd) (w 0x6dc04e40cb801a 0x20ac04a82c912c2 0x118c01187e3105a 0x1c2c065851d13d2))) (q (q (w 0x1b9c13386a10496 0x5e406387fd006a 0x27600680990166 0x1f32059c4631e99) (w 0x13143ea40c79592 0x32e00681430292 0x28d40d68337080d 0xb6c61584430882)) (q (w 0xf4417240d9801a 0x36e07b846d15e2 0x18e411981dd0421 0x1fbc0f0828b0fca) (w 0x3a406d881901b2 0x10fc0aa87e30122 0x20ac7bd882f0a1e 0x27440f807d1066))))))) (q (q (q (q (q (q (w 0x1a8412587830e16 0x99c39e87330e52 0x26412d87870d3a 0x2a06cc7fd0b1e) (w 0xc1206dc47d05b6 0x118c20182890306 0x1f5428e8b890a22 0x341e881430292)) (q (w 0x1d8422485c081bf 0x1a2c0418d130732 0x3f40458f1b05d6 0x37c154818901d2) (w 0xf44583892b035a 0x178420a80db1032 0x20ac2b2858f03da 0x1ff412587690e16))) (q (q (w 0x1e1c13387330d42 0x38601a86a304b6 0x2de42dd8a6f02cd 0x18d431c86370cf6) (w 0x5cc0f087e50a3a 0x1643f180e10fde 0x364419882b0aca 0x1da4385809d105e)) (q (w 0x36604c824b0f06 0x5fc345846911f1 0x89418d83cf083e 0x99c39e80a31c52) (w 0x154c00e882d103e 0x20cc415882f145e 0x225c03e882d0ffa 0x47c4c4825b0f0e)))) (q (q (q (w 0x28e04c809d01b2 0x12f2070c9770c35 0x1f8c0cf859b04f2 0x1da402c843b087a) (w 0x6b4072c07f0496 0x28bc2a988510312 0x20cc415882f0196 0x28c44b882d0ffa)) (q (w 0x1a843c3894b1312 0x364133825b023e 0x1a5a04ec099013a 0x624255801300a6) (w 0xb4c1bd83790552 0x1a6c0d1877f0c7e 0x99c35083970732 0x109a029c25b1296))) (q (q (w 0x27440540a3847a 0x36601187e2813b 0x20aa050c00d0141 0x29c40c809901be) (w 0x50c0a480a1013a 0x92050c07d0ffa 0x3fc04b40f38bb2 0x1bc4f0409781d2)) (q (w 0x2ac0244105801a 0x17840e58ccf0666 0x2ac0d540498222 0x72c64c8a19195e) (w 0xa343214005800a 0x2ae2b5808b0522 0x40a083c06f0089 0xc6c0bf8463151a))))) (q (q (q (q (w 0x128c416881f0812 0x3407482670e7a 0x14cc10e80130116 0xaa413386a10312) (w 0x41c04c809d0622 0x28ba083c0a10ffa 0x20ac1e8808b001e 0x96c3c3858f105e)) (q (w 0x62415480f701fa 0x30a07ec2670d42 0x20ac40f831b094a 0x3f4299882d105e) (w 0xaa43c187330e7a 0x41c40c824b04ce 0x20cc082809d0132 0x20ba083c0a10ffa))) (q (q (w 0x1a840c480130156 0x41c3f782a904ce 0x41e05087fd020a 0x62403f80490085) (w 0x29c61582670d42 0x12600682a901d2 0x20cc53f833704b1 0x12429982e90c6a)) (q (w 0x3a405383eb09a2 0x602024c00d0552 0x1f8c1e885e1000a 0x3f441c809b0f96) (w 0x1fc074825b0f0e 0x3c413386a10312 0xa4404140058552 0x134c36981bb14de)))) (q (q (q (w 0x30c34c868f1256 0x20ac428808b07a2 0x20cc188882f012a 0x92c3c180050a66) (w 0x4c12d87870e66 0x3dc13386a10312 0xaa408280491032 0x41c050809d0132)) (q (w 0x4e2688684800b 0x12640c8a2d0fdd 0x103c2d181c50219 0x14cc47789790242) (w 0xd4c1f589d1019a 0x12400680a701a6 0x1a84074809d020e 0x26400282a904ce))) (q (q (w 0xdd2002c80b0142 0x9e424083371be6 0xada024c8c31996 0x5b40ef831704e2) (w 0x15c42ed86030252 0xa9c58c8e348137 0x2dc0ef82b30356 0xd44301409d8ae2)) (q (w 0x15c42ed809d1612 0x16e02d856e813b 0x28619e829101cd 0x206203cc09100f1) (w 0x1aa05bc4371b06 0x1f401b406b821e 0x2dc18d4037801a 0x1cf407487e30162)))))) (q (q (q (q (q (w 0x1ff413382a900de 0x34416807d103e 0x206409a89e08163 0x1f440f80050476) (w 0x17a03ec00d105a 0xc1426582410116 0x20bc11d881907a2 0x20b471480b100fa)) (q (w 0x14415881f006e 0x4ac0d5403780ea 0x20bc0c7803f00c6 0x206405587ab09ce) (w 0x3fc07d80850faa 0x10fc287806101d2 0x1ff440f87ef02f6 0x26a01bc005006e))) (q (q (w 0x2e8c0d5403f813a 0x17e244811b0afe 0x15c402480dd007d 0x12615781f4807f) (w 0x262c4ca823f157d 0x1c60af807080eb 0x1c203ec35f07f1 0x6f419840719c02)) (q (w 0x118c30f82c106f6 0x6cc0c480e91856 0x96c4a582670d42 0xabc3b8408b801a) (w 0x26e00680a70236 0x29c08d82af0eb1 0x3b44ad409d801a 0xd241cc8153029e)))) (q (q (q (w 0xb3468d86f1068a 0x104416820907b2 0xfc404a82870f86 0x344178cc30fc6) (w 0x2ae3fe8005003e 0x14055803f00b5 0x225c065403f801a 0x1f8c03a806f105a)) (q (w 0x252c0f687fd1ae6 0x1c202dc00d04b6 0x2d46158987187a 0x1cc7af80e90736) (w 0x2a473b82a9055a 0x252c2aa80cb0356 0x20b403e847d04b6 0x22c04287ab00fe))) (q (q (w 0x7b406d8415112e 0x20bc02c87e305b6 0xdc08f898900b6 0x34002803f0ffa) (w 0x15042b3805280e3 0x37c4168897055a 0x96c3c386550072 0x20ac02c87e307a2)) (q (w 0x1c440c805b105e 0xdc01f811f1312 0x3b5a01fc7fd000a 0xa1c17b83010aee) (w 0x46c03487e3012a 0x17c41780491032 0x206406f806e8093 0x8c3f187fd0136))))) (q (q (q (q (w 0xdc01f80491056 0x12404e4023800a 0xd841fb833280a7 0x12c07480f10f86) (w 0x20ac01180531032 0x13cc002803f0092 0x342324023806e 0x26b42318a92807f)) (q (w 0x15ba024c00d144e 0x1f8a025c00d07b6 0xcc3f14053804e 0x3413386a11e16) (w 0x2e22019c7fd103e 0x50c3ea8c3d0166 0x1f8c04a806f0c9e 0x343fe82cf1986))) (q (q (w 0x99c12d86a11296 0x1a4021405b8066 0x16c01983530286 0x12c07480ff1032) (w 0x2c4a019c0010fde 0x9e41da404389ce 0x193c2dd80c68097 0x43f880950aa2)) (q (w 0x31fc764405b8412 0x82402d82cf0aba 0x96c34e82670d42 0xcc41680350dce) (w 0x2544764405b8002 0xdcc167855d148e 0x1a7437386a300b6 0xcc000825b006a)))) (q (q (q (w 0x144202dc82d0412 0x3428e8ac91c76 0xa0c13e89b680bf 0x6d419187db00d3) (w 0x23c02f87d70752 0x2dec4fe814302a6 0x8241b980ff145a 0x16c0698819105a)) (q (w 0x1a7413386a10fc6 0x262401a86e704b6 0xcc000853304ca 0x141c016853680e3) (w 0x5ac3f6813d087e 0x1f8c02d882d0002 0x23c034402d80e2 0xea40da844d1d92))) (q (q (w 0x824434815303ca 0xd4373825b0d3a 0xeb40f389b680e7 0xec43be82391066) (w 0xc540448ed905ce 0x3ec16082c30632 0x141c29b818901ea 0x1e0c35080730552)) (q (w 0x14cc016824b04ce 0x16c41682090066 0x9e01380710fc6 0x5c495402d8072) (w 0x1e1c07d81b90366 0x12c1e3401784b6 0xdfc03488928073 0x50c04b83da8097)))))))) (q (q (q (q (q (q (w 0x1ae42b1804280b7 0x3b2c297833b0a86 0x8041418749063a 0x11341e38bdb06fe) (w 0x60c07d8817025a 0x21a412d87870d3a 0x55c000803312a2 0xc8c047804a8087)) (q (w 0x7944a880430366 0x40ab815310d2 0xd4373825b0d3a 0x60c01c40438066) (w 0x20bc04387ab0062 0xbc62783371056 0x43f18c7f059e 0x1bc019825b0d3a))) (q (q (w 0x10a017c02d0fc6 0xbc037858f00b6 0x1fbc01687e3004e 0x346b980278002) (w 0x6d402f8938805b 0x50c0ab8ec912a2 0x824000855d059e 0xd4373825b0d3a)) (q (w 0xbe01982651312 0x60c04b844d1041 0xbc0ab83db0286 0x1f8c03780330412) (w 0x5ac02f87cc805f 0x262410481430292 0x1f8c037800104ca 0x294c416802d005e)))) (q (q (q (w 0x9e3fe800d004e 0x23c16882c512b9 0x96c34e81b30646 0x8cc34b8212805b) (w 0x60c22683c700aa 0xa22017c0f501f6 0x3e40078101007a 0x6d41e88707040e)) (q (w 0x1e1c01a86fd0b1e 0x3b74246400f84b6 0x34266403185ce 0xe600685148067) (w 0x267201ec00d0991 0x344bc4043801a 0x1560068c2a8097 0x253a02dc00d1a99))) (q (q (w 0x3452b405f801a 0x1c60068b8880d3 0x812039c00d0f65 0x3432d4075801a) (w 0x21600689d080fb 0x1c12006c00d07c5 0x17843f140878b22 0x22e11187e28113)) (q (w 0x8aa047c1cb0fc5 0x8843f14097849a 0x2ae12688468153 0x30d2058c9590fc5) (w 0x33443f140b3849a 0x2de64c87e2816b 0x1f8a061c8910fc5 0x93471a40c7999e))))) (q (q (q (q (w 0x33612684168197 0x1f8a069c24d1b59 0x237c3f140d181a2 0x1de126807681b7) (w 0x1f8a032c24d00c9 0xc3c3f140df888a 0x3c60ec87e281db 0x19a2023c24d008d)) (q (w 0x1207bc57716d6 0x2be402d4005804e 0x8202dc66d0cd2 0x391207ec36d013a) (w 0x6d419180f90202 0x224c02881d2820b 0x14b2028c7ff078e 0x1441678399020a))) (q (q (w 0x1d94050880705f6 0x1b9c125870b050e 0x96c4a580350dfa 0xcdc29a836c80a3) (w 0x9c4054105900e 0x20c0518168820f 0x1da418881250ac6 0x20e17d82870496)) (q (w 0x201c04180511031 0x1c2c32a87650142 0x16a028c1070496 0x404345405b89ce) (w 0x1f2402d881901f2 0x98c1038337067e 0x2ec41968c4f0646 0x41c02888371006)))) (q (q (q (w 0xd437e86e70622 0x2032028c25b1296 0x3e01387f9001e 0x41402dc5cb05dd) (w 0x20c04388368107 0x14a407e8819001e 0x163c188805109b2 0x14022825b0f0e)) (q (w 0x13b42b1866a801f 0xf41e584630a8a 0x1bf419180e90066 0x14612d8787006a) (w 0x3e020802b001d 0x20e58780f70cd9 0x382043c28702d1 0x41c0308c3d112e))) (q (q (w 0x1ff4167825b1296 0xdc0834061801e 0x20da01bc061004e 0x9c04c406187c2) (w 0x3bf40184099806e 0x28e04c800f0622 0x1405180b1009d 0x20b410483d88163)) (q (w 0x152418083371016 0x1ff404c8027009e 0x3c00280a30a66 0x28e06c80998162) (w 0x8e413f82c50745 0x1bf42818481063a 0x9ec44940b1806a 0x2c2c26b40e18406)))))) (q (q (q (q (w 0x173c1c581eb0106 0x156403b80cb00ca 0x8ea032c5710bb6 0x17ec18040778136) (w 0xc4183804f05de 0xc44299803705ce 0xc60028099001e 0x9e433b865d1559)) (q (w 0xffc24081410f56 0x46c18083371016 0xc42b8806501ba 0x9c125870b0146) (w 0x1404c800f0622 0x3e654836c800b 0x41a002c0050fdd 0x1600280270046))) (q (q (w 0x12011c7a5009d 0x94014402786ee 0x38cc0f04025800a 0x2dd2018c24b0f06) (w 0x2b6c28e80710b4e 0xde002816100fa 0x6fc02280530061 0x13dc0184065800a)) (q (w 0x1140298065000a 0x1c61c880048063 0x1203ec0af0009 0x22c0024099844e) (w 0x26e06b80048117 0x12051c1650009 0xe2400240af82c6 0x35e1c680048197)))) (q (q (q (w 0x1206ec3930009 0x5c400240f7871e 0x4060df800481f3 0x12054c0a90009) (w 0x7cc002410582ea 0x42615d8004820f 0x12087c2df0009 0x30c00240b5816a)) (q (w 0x4465f280048187 0x12090c9530009 0x1a400241259b82 0x49e176800480d3) (w 0x12094c3090009 0x9c1d1412d86b6 0x3360668004826b 0x1209bc4790009))) (q (w 0x34400240d381a6 0x1d603a800481a3 0x1209cc56d0009 0x32cc00240db81b6) (w 0x5601380148277 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581239),(1,220453289410566),(2,186),(6,102816619323506),(7,9187460451088028811378),(8,34760565381062160053256230),(9,977347647177023544),(10,130870426222781319407394845),(11,544997684231462919),(12,1950094376000937998),(15,1974503),(16,121510666362994),(17,131957100691503),(18,15973490802),(19,59),(20,14362878139),(21,1974507),(22,284758549830665695489943715862),(23,32040334510305875408936983),(24,9150666050926558470190),(25,118761685827734),(26,432),(27,136354140086429),(28,120410617757850),(29,2029376059480614297610),(30,118761685926038),(31,75264635322574959376261330),(32,1925351),(33,118211594215559),(34,1925166),(35,72544035498868365467181078),(36,7505108120034717828284770050531426),(37,120410617757896),(38,121509659238538),(39,238),(40,5050854846392788943917650935169062),(41,15705055278),(42,1035946125889290374),(43,58830448975883),(44,7583834159),(45,136904969920626),(46,16107307089),(47,1053962723422060682),(48,8855491124144945102947),(49,75263602079690012673384598),(50,9150666050926558928942),(51,213009),(52,129207314825355),(53,1035946124077326450),(54,1892398),(55,385050),(56,1392794),(57,118210990121095),(58,15705268371),(59,136905372655730),(60,19193585671),(61,1121523315506356338),(62,12148170866),(64,74962256289190369471160367),(65,1121523314499977369),(66,118211594494102),(67,13577312604388730609711),(68,16040943662),(69,15771983918),(70,9150666050926558060591),(71,100616522227758),(73,3691372569),(75,1053936882281431087),(76,15771984011),(77,98415552807026),(78,1121522765751050354),(79,10552596058884471709742),(80,1441214007528054825),(81,14698111115),(82,47832514355250),(83,120410953375858),(84,11476754478),(85,79172420902959),(86,12885286934),(87,14698111123),(88,284745856220280745320052473884),(89,71939609680754869359657007),(90,1058470171876868142),(91,824256598612434990),(92,102816686727282),(93,1085496717980836020),(97,129203757498414),(98,1121499123834781831),(99,968374537145081902),(100,129208120270962),(101,12013887643),(102,8486326515110568149039),(104,131953677172782),(105,128654807236655),(106,8338910223695779127410),(107,1458346),(108,1974318),(109,120408469757998),(110,11946770586),(111,842273744961290286),(112,91277847448042775972798509),(113,124808731189362),(114,7342643306771049915493461585829903),(115,175926222979120),(117,819754100241612915),(118,6383339152709354840110),(120,71032878246906565814698030),(121,132506923491442),(123,1458330),(124,12282388594),(126,136904634458226),(128,11611234350),(129,25993897478173524536410118),(130,12013690994),(131,124258908299378),(132,120960440287346),(134,968390482211733654),(135,136904365744242),(136,14698234013),(139,118211594469526),(140,11806425149669825175577),(141,16712114290),(142,16443416690),(143,3408064),(144,12416622746),(145,4868253728863219482285842192810031),(146,100617327837352),(147,12282314866),(148,136903292002418),(149,16174653495),(150,15168086130),(151,1085494516742840434),(152,108203325485551235583762519),(153,136903694557298),(154,274748167525040156),(155,100616723710066),(156,1441281077737357358),(157,130857656139949),(162,129205166882862),(165,134704335839346),(170,19193880587),(172,1657386792527724592),(174,136903291977842),(190,132505849405495),(191,6107512851),(194,503677388429974213412066372579163946541100),(203,175926223011896),(205,1121515066552057970),(217,180238),(224,292764765326065678),(232,1058472920454586482),(234,1121530461996646552),(240,113648177709826069652488308),(241,986406529451376754),(246,15436898419),(251,136355281010803),(252,30790016974870),(263,7342497225312351914061631659786246),(270,124259244089458),(276,157240363769903),(283,517972787999858726),(285,136903829151858),(292,132506923581658),(293,413),(301,420),(306,416),(307,428),(308,100616656707630),(309,130872971774374953070288910),(310,424),(311,58830046847058),(331,124259646742642),(340,213014),(341,1441218405574606903),(344,9187564036628237844594),(350,129208120172658),(351,8634112159971199967296),(362,792374110366181863118170431506),(369,517972787932479526),(371,136904365719666),(372,1099002568590942322),(375,16712040562),(376,9150666053125447975027),(382,10200997914),(383,132506655055986),(393,292764765326098446),(399,986406527370879090),(405,8634112154473641828406),(423,1017931725836279922),(425,986406526230118514),(433,4362469423),(434,4966629390),(436,9150449851751534698543),(437,4362567728),(438,16711909490),(451,136903694680178),(462,8486367065094702358570),(469,1121525515335155826),(471,11437499269896189689875),(472,26391433527334),(478,15053083657681976754216),(483,463901001410535438),(493,385046),(499,1499200),(501,986407080079573106),(502,986406529451647123),(505,132504104575091),(506,8634062633022300176498),(510,1058472919313989746),(512,70730646814484068185931814),(521,4362461201),(534,1017933924591100018),(549,544997681681326127),(550,463901001343385614),(558,136904969658482),(560,1058448729051603058),(576,4362534960),(578,121510397894811),(582,136904365981810),(583,136904768684146),(589,292764215570276366),(597,58830449360938),(602,70730646814484620961644594),(620,1121525514999611506),(624,119311441690777),(625,102816619380850),(632,8154447287105919041651),(641,4362567736),(642,1017933926738837618),(646,1121515066619011186),(670,950359589014364275),(671,9150638968851158327395),(680,517973337956999210),(681,108203325485551235583762470),(685,7261682063566002567025611843829807),(698,1269782),(726,1121499123901980838),(766,1116998272919207993),(823,1121525515402256537),(842,34456636623030742931537938),(843,222652312666118),(844,224851335921670),(846,3449143),(848,3514655),(883,3547439),(889,33853944681715447718035462),(898,13208332681418425950255),(905,3547457),(921,3514711),(926,3514715),(929,508942495779250218),(974,842273747645841542),(978,1080995317913796655),(991,117659959230487),(1010,66524816007216),(1013,8486186851289478258711),(1060,3383583),(1064,136354877808745),(1072,3481903),(1081,3481959),(1092,3547423),(1093,29058351118),(1099,128658296430691),(1101,1441214007528063023),(1110,11437526296992653131814),(1124,1085498367852429514),(1125,106115288629401),(1127,3506368),(1129,2351296),(1132,4169256925423617753102),(1143,14832853192),(1146,136352328237113),(1153,842267148361449518),(1186,3481969),(1189,3449203),(1197,1918659564040838266886),(1198,32340684347767820887670790),(1199,3416435),(1206,1071985919098314891),(1218,3481963),(1220,3416427),(1221,132506923581610),(1240,1914056233065988110),(1302,157236001693722),(1303,13208413754460270772294),(1344,12953452601),(1354,198463056855046),(1357,1121526064285843656),(1364,1121528812796190873),(1375,16175161520),(1399,166029477404714),(1400,1540287703315832914),(1413,136903762043084),(1415,136903761952921),(1416,15772385453),(1424,134156526633141),(1452,16376537323),(1469,157236001693710),(1475,106113610752145),(1477,132506923507916),(1484,14765629643),(1496,8855473083357954695207),(1497,16712040629),(1506,1085496717980688523),(1518,1747432393037717551),(1521,1819489987075645487),(1541,136903762042904),(1553,98416425255046),(1569,31131758528153741401669642),(1586,126447528566823),(1595,1071985919098724522),(1599,126456051392551),(1603,1085496717980688557),(1649,134156526633132),(1687,13355960682153648021546),(1694,136349643120727),(1699,136353804386393),(1714,132504104632497),(1717,119311374590104),(1747,819740354534367366),(1812,14630608971),(1833,118207768879242),(1840,19193520150),(1868,213858702778378),(1890,891425031574052344718489354278),(1900,222654258888719),(1922,1010267275345448851108805279782),(1991,132506923376816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568226 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1209ec5ad0009 0x321c002413f89c6 0x5261a780048283 0x12097c12f0009) (w 0xa400240d581aa 0x53623080048053 0x1206fc0df0009 0x1e74002414f9206)) (q (w 0x316062800482a3 0x120a9c3ed0009 0x51400240f181e2 0x55e5e28004828b) (w 0x1204fc09f0009 0x9c107400d801a 0x1605c800482b7 0xba05cc02705a9))) (q (q (w 0x9c34a402f804e 0x9e01380b082bf 0x13c2058c0451059 0x50c154867901d2) (w 0x2ecc0a980eb01ee 0x12c4231805e82a7 0x28b407f83d10286 0x16ec20181531032)) (q (w 0x20ac44b85510956 0x1ccc01a88890fde 0x7fc018804504ce 0x187a02fc0b10152) (w 0x3d405f80c10656 0x139c03980488163 0x2c17e8a2d1032 0xd444487ef112e)))) (q (q (q (w 0x28c0a1825b1296 0xc402f8071015e 0xba440c4031808a 0x7843ea8635002a) (w 0x563f7880b11ea 0x12628280cb07e9 0x92c01a87830029 0x12401b8029002b)) (q (w 0x11429980310152 0x12408d8ce28093 0x12601880450202 0x92c3c1805303c1) (w 0x14cc174809d0c6a 0xdb4242807080bf 0x17c0148015091a 0x44401880450a66))) (q (q (w 0x2e6402540158092 0xc6042810d11de 0x53c0a880af01ed 0xcc1a680128093) (w 0x2f402b80e90206 0xf2c07281890366 0x28bc0d6801d1032 0x202c44b85530262)) (q (w 0x20cc415882d10a2 0x9b44448873130a 0x3440008311006a 0x2bc405b8d3c8027) (w 0x1ccc415800b1032 0x36c282846304ce 0x4c07c842d020e 0x4e02280150a66))))) (q (q (q (q (w 0x761af82690279 0x40405480c50091 0x3b2024c0150026 0x1eac062805f811e) (w 0x50c05780670016 0x1eaa039c0dd01b6 0x28c033815100be 0x1cc09280710286)) (q (w 0x540098049003a 0x140c405401381b2 0x20e200ac05311ea 0xc0c4ad401d8a7e) (w 0x5c0aa817f0142 0x20ac41987ef002a 0x222438980531016 0x1940384015806a))) (q (q (w 0x2244b680b4802f 0x10c07180d68093 0x1fc40c80c301e2 0x10e0458189013e) (w 0x202c424870b0271 0x7b4012804311ea 0x1fbc0a180890092 0x78414680148087)) (q (w 0x202c389878301ce 0x38a401a824b11ea 0x207c417882d00a6 0x5600980170086) (w 0x1234082823b001d 0x145c084401785ce 0x118c27d826f0286 0x56c44b881f091a)))) (q (q (q (w 0x38a40aa807902fe 0x9b4444873d130a 0x14cc416803504ce 0x207c3f78015008a) (w 0x51200ac0d90026 0x49c00981ed0092 0xd92021c0150116 0x5540ad809107aa)) (q (w 0x20b444b8e2902fe 0x22244c2882b103e 0x4c021803504da 0x1ac06f800a808b) (w 0x11407c80d5018e 0x5400980430a66 0x560ff80708027 0x13a009c06d0025))) (q (q (w 0x1c02a40438b42 0xa4075853d019e 0x1fac0fc404581ee 0x12612d869d063a) (w 0x7da029c39d0025 0x90c17840438086 0x10e021805f83ee 0x622032c08d0739)) (q (w 0x1c2017c1b3005e 0x25401740438086 0x233c350858f00cf 0x4c02287e9101a) (w 0x2064273803280d7 0x3a407780ff0f7a 0x159c1e58011005a 0x1ac407855b0802)))))) (q (q (q (q (q (w 0x11440687e9036a 0x4c13688730086 0x19a019c01300b2 0x20dc3fa88cf0d42) (w 0x163c02280330026 0x3ec1d0895c80b3 0x11c281827f0162 0x3840c280270902)) (q (w 0x257c43088730022 0x20ec08f826d05c6 0x2ec4408805900c2 0x4c01987f5106e) (w 0x9e0218655008a 0xce16283390639 0x3ac55f8009012d 0x1c407b83f31aca))) (q (q (w 0x10e01580268013 0x257416286390969 0x4401680b101f6 0x156c0da856905c6) (w 0x203440a87e9101e 0x96c4a5826d10e6 0x11e6328012808b 0x257202cc0950899)) (q (w 0xbc05880fb04fe 0x99c35081b3078e 0x96c34e80331296 0x8d400e818480c3) (w 0x944240836b0fca 0x21cc2f3805900c2 0x7612d894b04da 0x3ec4ae8ed904bd)))) (q (q (q (w 0x76c19082d117c6 0x6ac1a088ad0fca 0xcc00e8839106a 0x9b4430812b008e) (w 0xce009825b0d3a 0x11e2a885bb03ed 0x19e12a824f0031 0x18e437680b90c35)) (q (w 0xf444ae80030206 0x9440d980b10036 0x96c4a5824b0e16 0x15a42a387f30416) (w 0xcac01a80670a86 0xd8c3f8826d10e6 0x1fc43fb87f3008e 0x10c02280130066))) (q (q (w 0xe00980270012 0x14c1b182791f1d 0x171412481ff1536 0xce009898b0176) (w 0x82c7628e990ea1 0x6ac00881db005a 0xafc0da812b0e0a 0x179c40687e9101e)) (q (w 0x182016c26d10e6 0x10e0da8059012a 0x3fc3e28aa91031 0x10c0d583db0126) (w 0x108437940438256 0x97c2a884ab036e 0x2a52023c26d10c2 0x93c1718ec507aa))))) (q (q (q (q (w 0x15c13f827b008e 0xf6c04a8363017a 0x1fc419587f300de 0x21cc32a85e70086) (w 0x1954019802d04da 0x7b400980090006 0x1a840174003804e 0x1a64782400984ce)) (q (w 0x2c407d81e70416 0x252c0d983c7089a 0x21cc0da854304b6 0x2c2c028402784da) (w 0xc8c19b80ff1032 0x96c34e81b5063a 0x14ac013402d8026 0x1a641de40278012))) (q (q (w 0x97400d83e903ce 0x2bba017c2e3046e 0x4840ff83b704f2 0x9b4430800300e2) (w 0x94403240338026 0x541d840438026 0x240da80330086 0x20e2004c0130b1e)) (q (w 0x2441b880d0896 0x3da004c0330026 0x19ba016c02d0582 0x46404387c50ac6) (w 0x172c0168837101a 0xc0048bb30b76 0x4c12587690e16 0x2c82004c7ef0066)))) (q (q (q (w 0xb60d480d30616 0x2600180130012 0x9b2019c1b50761 0xc2c5ac40439362) (w 0x146004800301ee 0xeda029c0f5075d 0x6bc01d40598242 0x9740d982030416)) (q (w 0xee13688610086 0x139c3eb818f00c5 0x3a6440c87c5028e 0x2dec0c480e901de) (w 0x18613386a10366 0x14e12980531db1 0xee17a80950075 0x20e40a381350555))) (q (q (w 0x6cc0c480611d32 0x9fc13d87ad00a6 0x20342098be317ba 0x20d401d827900b2) (w 0x99c350800305ea 0x96c34e824b0e16 0xca01dc01300a2 0x2540134033802a)) (q (w 0x9e2f380130caa 0x164013801d0089 0xec0da803304f2 0x4c02880090006) (w 0x80c0588c428013 0x10c12e81b30416 0x96c4a5826d10c2 0x1fcc3f882f5012a))))))) (q (q (q (q (q (q (w 0x310c00d8546803b 0x62405880570d2e 0x21cc13386a10366 0x6e12d894b04da) (w 0x94c12880110a8d 0x1fa413d8be30036 0x1fcc00e827900b2 0x21cc00487f10656)) (q (w 0xbd4009805104da 0x13433c40038006 0x17642e281571192 0x460ca8b868013) (w 0xc0a1806f0025 0x6e04a80128007 0x17c29e8c0b0079 0x50c016807101ee))) (q (q (w 0x3bc07f81891032 0xd40d9888901d2 0xc00d801f0026 0xe00180410fde) (w 0x44200dc5a501b9 0x9ac1ed401d806e 0xa1c013c095006a 0x4c000880b005b)) (q (w 0x20ba019c82f0006 0x4c000880b005a 0xd1c1d08196805b 0xee00f8032806f) (w 0x15c023824f005d 0xd437380bd0a56 0x179c416882b005f 0xac1ed806f0caa)))) (q (q (q (w 0xf9c013827b012a 0x4c00180330076 0xf61f38002804f 0x7da021c12501ed) (w 0x242e28043034e 0x9c01980030282 0xba001c03b03da 0x20fc41c801904f6)) (q (w 0xd404a806f07b6 0x25741ea82e28013 0x9ec13f80471886 0x1f5400c8057006e) (w 0x74416882b112e 0x2f401a80950e26 0x2600483db00de 0x20ac40f80151a5d))) (q (q (w 0x9944c48009105a 0x4c2f3806f0286 0x9c01d80330006 0x16bc06e4003807a) (w 0x561b480128013 0x19d200cc0e301b9 0x46c26c809b0036 0x264038401b8006)) (q (w 0xcdc0ea401b8036 0x2124385882f1136 0x46c00d8143030e 0x3f43df880b0026) (w 0xe200dc0030756 0x19d42d185a50032 0x48a00cc0030236 0x4c08d81d5066e))))) (q (q (q (q (w 0x57416088191016 0xc1d580fd0006 0x3c2ba8018803b 0x1efc00d8007003a) (w 0xc1d584d901fa 0x31408a80cc800f 0x1040a6800d01fa 0x372006c0030026)) (q (w 0x1f409485a5090a 0x4cc1b683710cea 0x3e26c811b070e 0x3c0038d6b1715) (w 0xc00683ab01fa 0x308c0048148800f 0x78c1a980690226 0x2ca004c003014e))) (q (q (w 0x4c2ef80c907ae 0x234405400d8006 0x172c1e4800d001f 0x4c33b8679023a) (w 0x1c00180210006 0x3a004c0090033 0x4c004800f83a2 0x62004c003000e)) (q (w 0xaf46d38055014e 0xc00780090006 0x3982004c013000e 0xf2c25787351112) (w 0x177c06480b3001f 0x6640c80030026 0x6ac0e4800f07f9 0x32400c812d0276)))) (q (q (q (w 0x1efc6a380810bbe 0xc00980091032 0xc0794007800e 0x243df80ac8013) (w 0x702003c013000e 0x4da004c287012a 0x1d0c18981ff0286 0x4c1438003012a)) (q (w 0x3c19b8004801f 0x50c09f40058006 0x4c04a80030312 0x1c015802c801f) (w 0x661ed8012800f 0x6e3de87e901de 0xa1c3e1849b0fdd 0x2540018077105e))) (q (q (w 0xda4417401d8026 0x7417f80278026 0x1efc00c402d8006 0xb600d802d005f) (w 0x2600487eb11b1 0x113402482f912b9 0x1f1c0d581db0a06 0x3d407780fb0f8a)) (q (w 0x24417812b0032 0x1c0168533025a 0x17f400980950006 0xbc3f7801b003a) (w 0x99c350800e800f 0x3a40864007800e 0x173c160814b03f2 0x87433c867701a6)))))) (q (q (q (q (q (w 0x2600180130256 0x1fbc01a88890451 0x1e00380010026 0x19e400485ff1501) (w 0x11740cd4009809e 0x6e00380030a1a 0x1a40038e5307d5 0x12a00ec003014e)) (q (w 0x7427084e5081e 0x760038003014e 0xc00d805b161d 0x26463b401b800e) (w 0x874006800b0792 0xc06481d10292 0x6c00a400d8bbe 0x202a00ac82f1016))) (q (q (w 0xac00a882f000a 0x1c001807a800b 0x66c27582b0802b 0x43c003817d091a) (w 0x8c009401b8006 0x54299801b002a 0x29200ac7ef000a 0xfc0ae88190582)) (q (w 0x15dc1e482970926 0x2c3c041848f066e 0x46c1b682ef086a 0x5a00dc003000e) (w 0x5400d85330006 0x202a00ac7ef000a 0x5e00f8015004e 0x22b415581db02bd)))) (q (q (q (w 0x31fc41981ab01c2 0x3d4095882d1056 0x92c3858019011a 0x9b4430825b0d3a) (w 0x14cc001812d0026 0x5400b80051016 0x234c00740058fde 0xc7c0384005800a)) (q (w 0x1401480030146 0x42c1ee8116801f 0x1d4053800f0016 0x4001800d000e) (w 0x562005c0050052 0x16ec13689450156 0x20bc00580210cf2 0x44009812f00ba))) (q (q (w 0x140148003000e 0x564445876e8017 0x1c41db814304f2 0x2c442dd85a11196) (w 0x20bc00e80210cf2 0xc012802b00ba 0x4400980950052 0x26a006c007000a)) (q (w 0x3c28280310216 0xc10e8007014e 0x1fba003c0050052 0x1e9400380210012) (w 0x4c005800d0a66 0xc01280290002 0xa 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h16 h31 h39 h48 h55 h59 h61 h79 h94 h95 h97 h112 h123 h125 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2568226 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4060,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1025,Z1850,Z2895⟩,⟨(R u39 Z307 39),Z1188,Z2109,(R u127 Z3260 127)⟩,⟨Z532,(R u18 Z1305 18),Z2306,Z3594⟩,⟨(R Z723 u94 94),(R (R Z1469 u31 31) u61 61),Z2692,Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4127,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1063,(R u34 Z1911 34),Z2946⟩,⟨(R (R Z352 u79 79) u103 103),Z1215,(R u98 Z2163 98),Z3337⟩,⟨(R Z588 u16 16),(R (R Z1366 u31 31) u59 59),(R u126 Z2375 126),Z3680⟩,⟨(R u18 Z894 18),Z1512,Z2730,Z3900⟩⟩,⟨⟨⟨Z185,Z4162,Z185,Z185⟩,(R u82 Z1108 82),(R (R (R u39 Z1982 39) u47 47) u55 55),(R u126 Z2992 126)⟩,⟨(R u1 Z421 1),Z1235,Z2211,Z3465⟩,⟨Z617,Z1401,(R (R Z2615 u55 55) u59 59),Z3756⟩,⟨Z949,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2778 u50 50) u62 62),Z3930⟩⟩,⟨⟨(R u65 Z232 65),Z1156,(R (R Z2062 u103 103) u112 112),Z3112⟩,⟨Z498,Z1267,Z2253,Z3539⟩,⟨Z654,Z1430,(R Z2646 u123 123),Z3810⟩,⟨(R u18 Z974 18),(R (R Z1794 u97 97) u103 103),(R u127 Z2847 127),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4069,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1038,(R u39 Z1866 39),(R Z2906 u128 128)⟩,⟨(R u15 Z314 15),Z1192,(R Z2115 u97 97),(R u63 Z3273 63)⟩,⟨Z546,(R u82 Z1322 82),Z2315,Z3613⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z1490,(R Z2696 u114 114),Z3864⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4131,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1070 u81 81),(R u34 Z1922 34),(R (R Z2959 u123 123) u125 125)⟩,⟨Z381,Z1222,Z2185,Z3366⟩,⟨Z595,Z1375,Z2488,Z3686⟩,⟨(R u82 Z910 82),(R (R Z1627 u16 16) u31 31),Z2738,Z3908⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1121 82),(R u39 Z2014 39),(R u126 Z2998 126)⟩,⟨(R u65 Z440 65),Z1242,(R Z2219 u123 123),Z3491⟩,⟨(R u15 Z621 15),Z1411,Z2621,Z3774⟩,⟨Z953,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2783,Z3936⟩⟩,⟨⟨(R u65 Z239 65),Z1167,Z2070,(R (R Z3120 u123 123) u128 128)⟩,⟨Z512,Z1277,Z2265,Z3547⟩,⟨(R Z666 u79 79),Z1437,Z2656,Z3826⟩,⟨(R u82 Z997 82),(R u34 Z1802 34),Z2870,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4075,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1046 u17 17),Z1887,(R Z2911 u128 128)⟩,⟨(R u39 (R u15 Z318 15) 39),Z1200,(R u98 Z2145 98),Z3321⟩,⟨Z558,Z1341,(R Z2326 u125 125),Z3618⟩,⟨Z815,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2710,Z3880⟩⟩,⟨⟨⟨Z139,(R (R Z4138 u48 48) u112 112),Z139,Z139⟩,Z1076,(R u98 Z1942 98),(R Z2963 u125 125)⟩,⟨Z401,Z1226,(R (R Z2196 u47 47) u59 59),Z3417⟩,⟨Z604,(R (R Z1390 u95 95) u123 123),Z2525,Z3721⟩,⟨Z924,(R (R Z1631 u16 16) u31 31),(R Z2747 u125 125),Z3914⟩⟩,⟨⟨(R u1 Z206 1),Z1132,(R u39 Z2021 39),(R u126 Z3010 126)⟩,⟨(R u65 Z447 65),Z1251,Z2223,Z3498⟩,⟨(R u15 Z631 15),Z1421,Z2633,Z3793⟩,⟨Z963,(R u39 Z1763 39),(R u126 Z2794 126),Z3950⟩⟩,⟨⟨Z275,(R Z1177 u95 95),Z2080,(R u126 Z3220 126)⟩,⟨(R u15 Z519 15),(R Z1285 u81 81),(R Z2275 u112 112),Z3564⟩,⟨Z701,Z1441,Z2678,Z3835⟩,⟨(R u82 Z1007 82),(R u98 Z1828 98),(R Z2880 u55 55),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z4115 u48 48) u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1053,(R (R Z1901 u97 97) u103 103),(R (R Z2933 u59 59) u61 61)⟩,⟨Z332,Z1211,(R u98 Z2157 98),Z3327⟩,⟨(R Z563 u79 79),Z1355,(R u126 Z2361 126),Z3633⟩,⟨(R (R Z826 u79 79) u112 112),Z1502,(R (R Z2724 u55 55) u61 61),Z3884⟩⟩,⟨⟨⟨Z172,Z4156,Z172,Z172⟩,(R u18 Z1087 18),(R u98 Z1950 98),Z2969⟩,⟨Z405,Z1230,Z2203,Z3460⟩,⟨Z613,Z1395,Z2594,Z3735⟩,⟨Z937,(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z2752 u125 125),Z3923⟩⟩,⟨⟨Z218,(R (R Z1151 u31 31) u55 55),Z2056,(R Z3093 u59 59)⟩,⟨Z469,(R Z1260 u17 17),Z2239,Z3521⟩,⟨Z650,Z1426,(R Z2642 u123 123),Z3805⟩,⟨(R Z967 u81 81),Z1781,(R u127 Z2834 127),Z3956⟩⟩,⟨⟨(R Z295 u66 66),Z1182,Z2096,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨Z528,(R u18 Z1293 18),(R (R Z2300 u47 47) u61 61),Z3577⟩,⟨Z719,Z1452,Z2682,Z3841⟩,⟨(R u82 Z1011 82),(R u98 Z1838 98),(R Z2884 u55 55),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4061,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1027,Z1852,Z2897⟩,⟨(R u15 Z308 15),Z1189,(R Z2111 u97 97),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z536,(R u18 Z1306 18),Z2307,Z3595⟩,⟨(R u15 Z735 15),(R (R Z1470 u31 31) u61 61),Z2693,Z3858⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4128,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1064,(R u34 Z1912 34),Z2947⟩,⟨Z353,Z1216,Z2170,Z3339⟩,⟨(R Z590 u16 16),(R (R Z1367 u31 31) u59 59),(R Z2377 u112 112),Z3682⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1525 u62 62),Z2732,Z3901⟩⟩,⟨⟨⟨Z186,Z4163,Z186,Z186⟩,(R u82 Z1109 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z2994⟩,⟨(R u1 Z423 1),Z1236,Z2214,Z3467⟩,⟨Z618,Z1404,(R (R Z2616 u55 55) u59 59),Z3763⟩,⟨Z950,(R u98 Z1735 98),(R (R Z2779 u50 50) u62 62),(R (R Z3931 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z233 65),Z1158,Z2064,Z3113⟩,⟨(R Z507 u66 66),Z1268,Z2257,Z3540⟩,⟨Z663,Z1432,Z2647,Z3813⟩,⟨(R u18 Z981 18),(R (R Z1795 u97 97) u103 103),(R u127 Z2850 127),(R (R Z4025 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z4070 u48 48) u112 112),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1039,(R u39 Z1867 39),(R Z2907 u128 128)⟩,⟨(R u39 (R u15 Z315 15) 39),Z1196,(R u34 Z2119 34),Z3317⟩,⟨Z547,(R u82 Z1323 82),Z2317,Z3614⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R Z1494 u94 94) u95 95),(R Z2697 u114 114),Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4135 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1072 u81 81),(R u98 Z1932 98),(R (R Z2960 u123 123) u125 125)⟩,⟨Z388,Z1223,(R (R Z2191 u47 47) u59 59),Z3375⟩,⟨Z597,Z1381,Z2499,Z3688⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1628 u31 31),Z2739,(R (R Z3909 u48 48) u112 112)⟩⟩,⟨⟨Z194,(R Z1126 u94 94),(R u39 Z2015 39),(R u126 Z3003 126)⟩,⟨(R u65 Z441 65),Z1245,(R Z2220 u123 123),Z3493⟩,⟨(R u15 Z622 15),Z1412,Z2623,Z3787⟩,⟨Z960,Z1746,(R u126 Z2787 126),Z3938⟩⟩,⟨⟨Z249,Z1168,Z2074,(R Z3121 u123 123)⟩,⟨(R u15 Z513 15),Z1280,Z2269,Z3553⟩,⟨(R Z670 u79 79),Z1438,Z2665,Z3829⟩,⟨(R u82 Z998 82),(R u34 Z1813 34),Z2872,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4076,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1048 u17 17),Z1888,Z2912⟩,⟨(R u39 Z319 39),Z1202,(R u98 Z2148 98),Z3323⟩,⟨(R Z559 u79 79),Z1343,(R Z2327 u125 125),Z3619⟩,⟨Z817,(R (R Z1498 u94 94) u125 125),Z2719,Z3881⟩⟩,⟨⟨⟨Z146,(R (R Z4139 u48 48) u112 112),Z146,Z146⟩,(R u18 Z1077 18),(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125)⟩,⟨Z402,Z1227,Z2197,Z3424⟩,⟨Z607,(R (R Z1392 u95 95) u123 123),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3722⟩,⟨Z934,Z1649,(R Z2748 u125 125),Z3915⟩⟩,⟨⟨(R u1 Z207 1),Z1135,Z2027,(R Z3015 u114 114)⟩,⟨(R u65 Z449 65),Z1254,Z2226,Z3500⟩,⟨(R u15 Z632 15),Z1423,Z2636,Z3799⟩,⟨(R Z964 u81 81),(R u39 Z1764 39),Z2795,Z3951⟩⟩,⟨⟨Z276,(R Z1179 u95 95),Z2083,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z522,(R Z1286 u81 81),Z2276,Z3572⟩,⟨Z706,Z1444,Z2679,Z3837⟩,⟨(R u82 Z1008 82),(R u98 Z1829 98),(R Z2881 u55 55),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4118,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1057,Z1905,(R (R Z2934 u59 59) u61 61)⟩,⟨(R (R Z348 u79 79) u103 103),Z1212,(R u98 Z2158 98),Z3328⟩,⟨(R Z564 u79 79),(R Z1362 u31 31),(R u126 Z2363 126),Z3635⟩,⟨(R (R Z827 u79 79) u112 112),Z1503,(R (R Z2726 u55 55) u61 61),Z3885⟩⟩,⟨⟨⟨Z175,Z4158,Z175,Z175⟩,(R u18 Z1089 18),(R u39 Z1965 39),Z2981⟩,⟨(R u1 Z411 1),Z1231,Z2205,Z3462⟩,⟨Z614,Z1398,Z2598,Z3738⟩,⟨(R Z938 u17 17),(R (R (R Z1656 u94 94) u95 95) u128 128),Z2753,Z3924⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1153 u31 31) u55 55),(R (R Z2058 u103 103) u112 112),(R Z3094 u59 59)⟩,⟨(R Z484 u2 2),Z1262,Z2243,Z3524⟩,⟨Z651,Z1427,Z2643,Z3806⟩,⟨Z970,Z1782,(R u127 Z2837 127),Z3957⟩⟩,⟨⟨(R Z296 u66 66),Z1184,Z2102,(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨(R u15 Z529 15),(R u18 Z1299 18),(R (R Z2302 u47 47) u61 61),Z3578⟩,⟨(R Z720 u94 94),Z1453,Z2683,Z3847⟩,⟨(R u82 Z1012 82),(R u98 Z1839 98),Z2886,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4062,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1032,(R u39 Z1854 39),Z2898⟩,⟨(R u39 (R u15 Z309 15) 39),Z1190,(R Z2112 u97 97),(R u63 Z3269 63)⟩,⟨Z541,Z1311,Z2309,Z3596⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R (R Z1471 u31 31) u61 61),(R Z2694 u114 114),Z3860⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4129,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1065,(R u34 Z1916 34),Z2948⟩,⟨(R Z377 u16 16),Z1217,Z2174,Z3341⟩,⟨Z592,Z1369,(R u127 Z2420 127),Z3683⟩,⟨(R u82 Z906 82),Z1606,Z2733,Z3902⟩⟩,⟨⟨(R Z189 u66 66),(R u82 Z1114 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z2995⟩,⟨(R u1 Z424 1),Z1239,(R Z2217 u123 123),Z3488⟩,⟨(R u15 Z619 15),Z1406,(R (R Z2619 u55 55) u59 59),Z3765⟩,⟨Z951,(R u98 Z1736 98),(R u126 Z2781 126),Z3934⟩⟩,⟨⟨(R u65 Z237 65),Z1159,Z2065,(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z509 u66 66),Z1273,Z2258,Z3542⟩,⟨Z664,Z1433,Z2652,Z3817⟩,⟨(R u18 Z982 18),Z1799,(R Z2855 u103 103),Z4030⟩⟩⟩,⟨⟨⟨⟨Z88,Z4073,Z88,Z88⟩,Z1043,(R u39 Z1868 39),(R Z2909 u128 128)⟩,⟨(R u39 Z316 39),Z1197,(R u34 Z2125 34),Z3318⟩,⟨Z548,(R u82 Z1329 82),(R Z2323 u125 125),Z3616⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2699 u114 114),Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4136 u48 48) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1074 u81 81),(R u98 Z1936 98),(R (R Z2961 u123 123) u125 125)⟩,⟨Z393,Z1224,(R (R Z2193 u47 47) u59 59),Z3395⟩,⟨Z598,(R Z1388 u95 95),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3706⟩,⟨Z917,(R (R Z1629 u16 16) u31 31),Z2742,Z3912⟩⟩,⟨⟨(R u1 Z201 1),Z1129,(R u39 Z2017 39),(R u126 Z3004 126)⟩,⟨(R u65 Z443 65),Z1247,(R Z2221 u123 123),Z3495⟩,⟨Z628,Z1413,Z2630,Z3789⟩,⟨Z961,(R u39 Z1751 39),(R u126 Z2788 126),Z3944⟩⟩,⟨⟨Z261,Z1171,Z2076,(R (R Z3122 u123 123) u128 128)⟩,⟨(R u15 Z517 15),(R Z1282 u81 81),(R Z2270 u112 112),Z3559⟩,⟨Z671,Z1439,(R Z2670 u50 50),Z3830⟩,⟨(R u82 Z999 82),(R u98 Z1826 98),Z2873,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4077,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1051,Z1898,Z2922⟩,⟨(R u39 (R u15 Z320 15) 39),Z1208,(R u98 Z2151 98),Z3324⟩,⟨(R Z560 u79 79),Z1344,(R Z2328 u125 125),Z3620⟩,⟨Z820,(R (R Z1499 u95 95) u125 125),(R (R Z2721 u55 55) u61 61),Z3882⟩⟩,⟨⟨⟨Z159,Z4153,Z159,Z159⟩,(R u18 Z1081 18),(R u98 Z1948 98),Z2965⟩,⟨Z403,Z1228,Z2200,Z3437⟩,⟨Z610,(R (R Z1393 u95 95) u123 123),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3724⟩,⟨Z935,(R (R Z1653 u94 94) u95 95),(R Z2750 u125 125),Z3916⟩⟩,⟨⟨(R u1 Z211 1),Z1141,Z2030,Z3071⟩,⟨(R u65 Z450 65),(R Z1256 u17 17),Z2231,Z3505⟩,⟨(R u15 Z633 15),Z1424,Z2639,Z3800⟩,⟨(R Z965 u81 81),(R u39 Z1765 39),(R u126 Z2799 126),(R (R Z3952 u48 48) u112 112)⟩⟩,⟨⟨Z282,(R Z1180 u95 95),(R Z2089 u33 33),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨(R u15 Z524 15),Z1288,(R (R Z2297 u47 47) u61 61),Z3574⟩,⟨Z712,Z1446,Z2680,Z3839⟩,⟨(R u82 Z1009 82),(R u98 Z1836 98),(R Z2882 u55 55),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4120,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1058,(R u34 Z1906 34),(R (R Z2935 u59 59) u61 61)⟩,⟨(R (R Z350 u79 79) u103 103),Z1213,(R u98 Z2160 98),Z3333⟩,⟨Z565,(R (R Z1363 u31 31) u59 59),(R u126 Z2365 126),Z3639⟩,⟨(R (R Z828 u79 79) u112 112),Z1506,Z2727,Z3886⟩⟩,⟨⟨⟨Z177,Z4159,Z177,Z177⟩,(R u18 Z1094 18),(R u39 Z1971 39),(R (R Z2990 u50 50) u62 62)⟩,⟨(R u1 Z417 1),Z1232,Z2207,Z3463⟩,⟨Z615,Z1399,Z2604,Z3739⟩,⟨(R Z941 u17 17),(R (R Z1657 u95 95) u128 128),Z2756,Z3925⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1154 u31 31) u55 55),(R (R Z2059 u103 103) u112 112),(R Z3096 u59 59)⟩,⟨Z486,Z1264,(R Z2249 u48 48),Z3536⟩,⟨Z652,Z1428,(R Z2644 u123 123),Z3808⟩,⟨(R u18 Z971 18),Z1792,(R u127 Z2841 127),Z3958⟩⟩,⟨⟨(R Z298 u66 66),Z1186,Z2103,(R (R u126 (R Z3229 u94 94) 126) u128 128)⟩,⟨(R u15 Z530 15),(R u18 Z1302 18),Z2303,Z3579⟩,⟨(R Z721 u94 94),Z1455,Z2690,Z3848⟩,⟨Z1021,(R u98 Z1840 98),Z2888,(R (R Z4056 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1037,(R u39 Z1855 39),Z2901⟩,⟨(R u39 Z310 39),Z1191,(R Z2114 u97 97),(R u63 Z3271 63)⟩,⟨Z542,(R u82 Z1316 82),Z2311,Z3602⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R Z1473 u31 31) u61 61),(R Z2695 u114 114),Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4130,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1069,(R u34 Z1917 34),Z2958⟩,⟨(R Z378 u16 16),Z1218,Z2179,Z3352⟩,⟨Z594,Z1370,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3684⟩,⟨(R u82 Z907 82),Z1617,Z2736,Z3903⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1115 82),Z2011,(R u126 Z2997 126)⟩,⟨(R u65 Z437 65),Z1241,Z2218,Z3489⟩,⟨(R u15 Z620 15),Z1407,(R (R Z2620 u55 55) u59 59),Z3773⟩,⟨Z952,(R u98 Z1739 98),Z2782,Z3935⟩⟩,⟨⟨(R u65 Z238 65),Z1162,Z2067,(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z510 u66 66),Z1274,Z2259,Z3543⟩,⟨(R Z665 u79 79),Z1436,Z2654,Z3823⟩,⟨(R u18 Z983 18),(R u34 Z1800 34),Z2859,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4074,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1044 u17 17),Z1886,(R Z2910 u128 128)⟩,⟨(R u15 Z317 15),Z1199,(R u34 Z2131 34),Z3319⟩,⟨Z554,(R Z1337 u94 94),(R Z2325 u125 125),Z3617⟩,⟨Z814,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2700,Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4137 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1075 u81 81),(R u98 Z1937 98),(R Z2962 u123 123)⟩,⟨Z400,Z1225,(R (R Z2195 u47 47) u59 59),Z3397⟩,⟨Z600,(R (R Z1389 u95 95) u123 123),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3719⟩,⟨Z922,(R (R Z1630 u16 16) u31 31),Z2745,Z3913⟩⟩,⟨⟨(R u1 Z205 1),Z1130,(R u39 Z2018 39),Z3007⟩,⟨(R u65 Z446 65),Z1248,(R Z2222 u123 123),Z3496⟩,⟨(R u15 Z630 15),Z1414,Z2632,Z3792⟩,⟨Z962,(R u39 Z1752 39),(R u126 Z2793 126),Z3945⟩⟩,⟨⟨(R Z272 u2 2),(R Z1176 u95 95),Z2077,(R Z3123 u128 128)⟩,⟨(R u15 Z518 15),(R Z1283 u81 81),(R Z2271 u112 112),Z3560⟩,⟨(R Z694 u16 16),Z1440,(R Z2673 u50 50),Z3832⟩,⟨(R u82 Z1000 82),(R u98 Z1827 98),Z2874,(R (R Z4041 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4114,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1052,(R (R Z1900 u97 97) u103 103),Z2932⟩,⟨Z329,Z1210,(R u98 Z2154 98),Z3325⟩,⟨(R Z561 u79 79),Z1349,Z2329,Z3632⟩,⟨(R (R Z825 u79 79) u112 112),Z1501,(R (R Z2722 u55 55) u61 61),Z3883⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4154,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1083 18),(R u98 Z1949 98),Z2968⟩,⟨Z404,Z1229,Z2201,Z3452⟩,⟨Z612,Z1394,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3726⟩,⟨Z936,(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2751 u125 125),Z3918⟩⟩,⟨⟨(R u1 Z212 1),(R Z1150 u31 31),Z2053,(R Z3092 u59 59)⟩,⟨(R u65 Z452 65),(R Z1259 u17 17),Z2233,Z3517⟩,⟨(R u15 Z634 15),Z1425,(R Z2641 u123 123),Z3803⟩,⟨(R Z966 u81 81),Z1780,(R Z2802 u114 114),Z3955⟩⟩,⟨⟨Z287,(R Z1181 u95 95),Z2093,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨(R u15 Z525 15),(R u18 Z1290 18),(R (R Z2299 u47 47) u61 61),Z3575⟩,⟨(R Z718 u94 94),Z1447,Z2681,Z3840⟩,⟨(R u82 Z1010 82),(R u98 Z1837 98),(R Z2883 u55 55),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z4124 u48 48) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1059,(R u34 Z1910 34),(R (R Z2938 u59 59) u61 61)⟩,⟨(R (R Z351 u79 79) u103 103),Z1214,(R u98 Z2161 98),Z3335⟩,⟨(R Z587 u16 16),(R (R Z1364 u31 31) u59 59),(R u126 Z2374 126),Z3641⟩,⟨(R Z829 u112 112),Z1508,Z2729,Z3895⟩⟩,⟨⟨⟨Z184,Z4160,Z184,Z184⟩,(R u82 Z1103 82),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z2991 u50 50) u62 62)⟩,⟨(R u1 Z420 1),Z1233,Z2209,Z3464⟩,⟨Z616,Z1400,Z2610,Z3741⟩,⟨Z948,(R (R Z1658 u94 94) u128 128),Z2757,Z3929⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1155 u31 31) u55 55),(R (R Z2061 u103 103) u112 112),Z3111⟩,⟨Z497,Z1265,Z2252,Z3538⟩,⟨Z653,Z1429,(R Z2645 u123 123),Z3809⟩,⟨(R u18 Z972 18),(R (R Z1793 u97 97) u103 103),(R u127 Z2843 127),Z4017⟩⟩,⟨⟨Z300,Z1187,Z2106,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R u15 Z531 15),(R u18 Z1303 18),Z2304,Z3591⟩,⟨(R Z722 u94 94),Z1464,Z2691,Z3849⟩,⟨Z1023,(R u98 Z1841 98),Z2889,Z4059⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
