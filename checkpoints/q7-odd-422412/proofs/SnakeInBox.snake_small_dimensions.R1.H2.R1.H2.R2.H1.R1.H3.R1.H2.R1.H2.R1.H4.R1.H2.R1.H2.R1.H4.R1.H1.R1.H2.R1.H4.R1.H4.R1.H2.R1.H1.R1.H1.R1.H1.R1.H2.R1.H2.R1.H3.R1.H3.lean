import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s1872089 : Store4 := (node (node (node (node (node (lf 548871) (lf 139100906021021) (lf 132507057856689) (lf 15436529766)) (node (lf 10268893331) (lf 15906513101) (lf 3350935) (lf 133055537627226)) (node (lf 1482915) (lf 119311441748119) (lf 3342697) (lf 1482915)) (node (lf 97318524493969) (lf 133606435250403) (lf 136349643374616) (lf 97318524493969))) (node (node (lf 13355786375) (lf 1646787) (lf 66528306159669) (lf 16107651184)) (node (lf 10330573028832560988180) (lf 62128917192783) (lf 3211559) (lf 128658296356966)) (node (lf 8486322021408760414342) (lf 119311441764505) (lf 3424627) (lf 8486322021408760414342)) (node (lf 8929043885775664726162) (lf 1612345298024710182) (lf 138548935098396) (lf 8929043885775664726162))) (node (node (lf 13624369291) (lf 127008023109831) (lf 1693419988130136120) (lf 15704342595)) (node (lf 14698111123) (lf 8855446076609772716176) (lf 3342661) (lf 14698111123)) (node (lf 96218878664843) (lf 990912328639266970) (lf 3473789) (lf 96218878664843)) (node (lf 100617327796375) (lf 136904835915977) (lf 15435874339) (lf 100617327796375))) (node (node (lf 10403094675) (lf 50033081294923) (lf 1794235) (lf 119861129461846)) (node (lf 1253521) (lf 7852433429) (lf 3473755) (lf 1253521)) (node (lf 12685025453) (lf 139103053717661) (lf 136349106503696) (lf 12685025453)) (node (lf 136901614280857) (lf 68726792478797) (lf 15033811040) (lf 136901614280857)))) (node (node (node (lf 1138823) (lf 175925887434800) (lf 132506990739632) (lf 16644489336)) (node (lf 14429659287) (lf 114912858300615) (lf 3383707) (lf 126458870415456)) (node (lf 1876141) (lf 118761685827734) (lf 3506539) (lf 1876141)) (node (lf 132503030800529) (lf 827491) (lf 12215091228) (lf 132503030800529))) (node (node (lf 13745036271623) (lf 1876169) (lf 112434528969722038816768052) (lf 13825065027)) (node (lf 14564139161) (lf 123709085573325) (lf 3162419) (lf 133056611369066)) (node (lf 11879653543) (lf 119311441666201) (lf 3309941) (lf 11879653543)) (node (lf 7852204085) (lf 127008761233574) (lf 1491107) (lf 7852204085))) (node (node (lf 24740957921293) (lf 8486430125394151096454) (lf 136905574121656) (lf 16241942642)) (node (lf 8043618171440365453450) (lf 63228026216531) (lf 3457359) (lf 8043618171440365453450)) (node (lf 129205167055019) (lf 68725987057755) (lf 10939924496) (lf 129205167055019)) (node (lf 101167352037526) (lf 8855486620552901755048) (lf 16107462768) (lf 101167352037526))) (node (node (lf 14161207443) (lf 129206509478091) (lf 1711436585663037500) (lf 126458199326806)) (node (lf 1335331) (lf 14295916693) (lf 3375457) (lf 1335331)) (node (lf 96768768688294) (lf 1585320401323098192) (lf 11678187544) (lf 96768768688294)) (node (lf 12685107355) (lf 139104396091627) (lf 16107552880) (lf 12685107355)))) (node (node (node (lf 1204363) (lf 680003) (lf 1666395641519816786) (lf 13825949774)) (node (lf 14429642899) (lf 13893189830) (lf 3244315) (lf 136354475212896)) (node (lf 100617059377319) (lf 53332287348809) (lf 3408241) (lf 100617059377319)) (node (lf 1466419) (lf 1876195) (lf 117658213859356) (lf 1466419))) (node (node (lf 1138699) (lf 1026937276964864194) (lf 139104933028021) (lf 14630469699)) (node (lf 50029725442059) (lf 132505178595529) (lf 3350935) (lf 136355548954736)) (node (lf 12416589993) (lf 8265118743802991411352) (lf 3424633) (lf 12416589993)) (node (lf 12148170901) (lf 62129454243881) (lf 1597603) (lf 12148170901))) (node (node (lf 5301739531) (lf 14564270279) (lf 2072811) (lf 117661569302606)) (node (lf 14832345243) (lf 118211795902611) (lf 3408215) (lf 14832345243)) (node (lf 1417261) (lf 68725718605853) (lf 9664225296) (lf 1417261)) (node (lf 3825541145) (lf 59930565173323) (lf 16912769148) (lf 3825541145))) (node (node (lf 15944596496403) (lf 120410416439435) (lf 16980549853) (lf 136353804124246)) (node (lf 811043) (lf 16443482325) (lf 3490145) (lf 811043)) (node (lf 11812593830) (lf 1585320401323098192) (lf 13087473688) (lf 11812593830)) (node (lf 12550758555) (lf 9298240007368016167116) (lf 1523894) (lf 12550758555)))) (node (node (node (lf 873787397950750854) (lf 1728707) (lf 16309313715) (lf 1523813)) (node (lf 14429905047) (lf 44535523155985) (lf 3178789) (lf 16241279077)) (node (lf 127005875364007) (lf 66526426882073) (lf 3506545) (lf 127005875364007)) (node (lf 133602945179827) (lf 1892455) (lf 126454307012636) (lf 133602945179827))) (node (node (lf 2885902347) (lf 47834057990151) (lf 9298276040562678857908) (lf 827459)) (node (lf 12550643867) (lf 132506252353741) (lf 3522881) (lf 138555109113976)) (node (lf 15637749897) (lf 1558296054712647706) (lf 3375485) (lf 15637749897)) (node (lf 16443220149) (lf 66528037642281) (lf 14630469667) (lf 16443220149))) (node (node (lf 14027202705) (lf 15638077641) (lf 1990875) (lf 128656685744206)) (node (lf 1261718) (lf 8043744303020015894674) (lf 3539287) (lf 1261718)) (node (lf 11879686315) (lf 139103322218715) (lf 126453501706256) (lf 11879686315)) (node (lf 136901614297269) (lf 15772442795) (lf 1597614) (lf 136901614297269))) (node (node (lf 1237015) (lf 7315496973) (lf 3227907) (lf 15369715802)) (node (lf 1859747) (lf 1540279456911474758) (lf 3359079) (lf 1859747)) (node (lf 3288670225) (lf 123709823844560) (lf 123155503644696) (lf 3288670225)) (node (lf 68723570810909) (lf 1657386792527921232) (lf 14362787926) (lf 68723570810909))))) (node (node (node (node (lf 548875) (lf 139100905906333) (lf 132507057660081) (lf 15704965226)) (node (lf 100615582834835) (lf 8707854109071898132620) (lf 3449251) (lf 136354072559706)) (node (lf 1417385) (lf 119311441649815) (lf 3359083) (lf 1417385)) (node (lf 132503030849705) (lf 8634112179769926238370) (lf 138548666662936) (lf 132503030849705))) (node (node (lf 11208417415) (lf 1745091) (lf 68727329415253) (lf 16241868914)) (node (lf 10330573028832560988168) (lf 53331750412305) (lf 3326247) (lf 131956831289446)) (node (lf 3825541159) (lf 123709622509769) (lf 3473779) (lf 3825541159)) (node (lf 8929061900174174208146) (lf 128108608413863) (lf 1425443) (lf 8929061900174174208146))) (node (node (lf 13624500363) (lf 118211393151111) (lf 1693419987324829752) (lf 15705071722)) (node (lf 12550627467) (lf 1728595) (lf 3359055) (lf 12550627467)) (node (lf 129204361732267) (lf 1810525) (lf 3506557) (lf 129204361732267)) (node (lf 828762948696850582) (lf 136904835915945) (lf 15436374118) (lf 828762948696850582))) (node (node (lf 12013707411) (lf 58829174317131) (lf 1135040162709586106) (lf 123159664394326)) (node (lf 1843353) (lf 14564368595) (lf 3490139) (lf 1843353)) (node (lf 15906250925) (lf 139103053652125) (lf 138548129792016) (lf 15906250925)) (node (lf 833265998702641304) (lf 68726792478765) (lf 1876142) (lf 833265998702641304)))) (node (node (node (lf 1204359) (lf 1597507) (lf 132506990543024) (lf 16912924796)) (node (lf 100615582834823) (lf 114363102478534) (lf 3244303) (lf 128657893703776)) (node (lf 1026919682631073954) (lf 118211594469526) (lf 3539307) (lf 1026919682631073954)) (node (lf 1080961229026328720) (lf 860261) (lf 12483526684) (lf 1080961229026328720))) (node (node (lf 40133852274697) (lf 1745101) (lf 139104933028083) (lf 13826023502)) (node (lf 7969822186296669536392) (lf 132505178595533) (lf 3195187) (lf 136355146301546)) (node (lf 12416524455) (lf 136903762043033) (lf 3252619) (lf 12416524455)) (node (lf 7852171285) (lf 1908841) (lf 1523747) (lf 7852171285))) (node (node (lf 95117487743115) (lf 8486466154191170060422) (lf 136905573990584) (lf 16643981379)) (node (lf 1286173) (lf 50033618214931) (lf 3490127) (lf 1286173)) (node (lf 129204361715851) (lf 53332555816989) (lf 11678122000) (lf 129204361715851)) (node (lf 100617260679318) (lf 9150634525732254580904) (lf 16241279011) (lf 100617260679318))) (node (node (lf 12013756563) (lf 113813212455051) (lf 1711436585662906428) (lf 128657222615126)) (node (lf 319523) (lf 14832836821) (lf 3408225) (lf 319523)) (node (lf 96768768688294) (lf 193520556802136) (lf 12215058456) (lf 96768768688294)) (node (lf 102816351084699) (lf 132507057873101) (lf 16241770610) (lf 102816351084699)))) (node (node (node (lf 1335435) (lf 811075) (lf 1666395641519816754) (lf 14362820694)) (node (lf 118209782145171) (lf 1712209) (lf 3326235) (lf 138553498501216)) (node (lf 127005338443943) (lf 66526963769431) (lf 3441009) (lf 127005338443943)) (node (lf 1378130076700524562) (lf 1908965) (lf 119857237147676) (lf 1378130076700524562))) (node (node (lf 221195) (lf 1630279) (lf 136905641074869) (lf 14631329882)) (node (lf 1270030489893355530) (lf 132506252353743) (lf 3408193) (lf 138554572243056)) (node (lf 15637815465) (lf 9150593986187708924056) (lf 3449251) (lf 15637815465)) (node (lf 16443154611) (lf 66527500755017) (lf 13825761358) (lf 16443154611))) (node (node (lf 5301739527) (lf 15638012103) (lf 2072795) (lf 119860592590926)) (node (lf 12684861581) (lf 133605361377491) (lf 3424599) (lf 12684861581)) (node (lf 4094009387) (lf 68725987057693) (lf 13087408144) (lf 4094009387)) (node (lf 8120639513) (lf 1630362445917470794) (lf 1491118) (lf 8120639513))) (node (node (lf 29139004497941) (lf 129206509461643) (lf 1139544861982818492) (lf 138552827412566)) (node (lf 1368227) (lf 16443416725) (lf 3514795) (lf 1368227)) (node (lf 11745444006) (lf 15101305049) (lf 113259898847256) (lf 11745444006)) (node (lf 846779546229620890) (lf 9298226494919463764140) (lf 1491011) (lf 846779546229620890)))) (node (node (node (lf 1105927) (lf 1859779) (lf 1099011914909499570) (lf 1876154)) (node (lf 7896026202252887867526) (lf 53331750412361) (lf 3195173) (lf 16242221170)) (node (lf 127005338427527) (lf 66526963769369) (lf 3539313) (lf 127005338427527)) (node (lf 102816619585683) (lf 1612345848116297798) (lf 128653330300956) (lf 102816619585683))) (node (node (lf 10403029131) (lf 56630151012359) (lf 2039929) (lf 1876163)) (node (lf 14698127515) (lf 132506252353737) (lf 3547567) (lf 14698127515)) (node (lf 1400875) (lf 1558296054712582170) (lf 3391869) (lf 1400875)) (node (lf 101717107957927) (lf 108807751488355205353373736) (lf 14631067738) (lf 101717107957927))) (node (node (lf 936845489248239752) (lf 15638143177) (lf 1990843) (lf 133054732320846)) (node (lf 1286297) (lf 8929188018558074372242) (lf 3359067) (lf 1286297)) (node (lf 12684992683) (lf 139103322218709) (lf 128652524994576) (lf 12684992683)) (node (lf 101717107875993) (lf 1062978719843958954) (lf 13825851470) (lf 101717107875993))) (node (node (lf 47830433718291) (lf 14027432139) (lf 3260675) (lf 126458467762266)) (node (lf 10773348927599370633250) (lf 1540279456911474710) (lf 3408231) (lf 10773348927599370633250)) (node (lf 7583703057) (lf 1859683) (lf 126454038577176) (lf 7583703057)) (node (lf 68723570745373) (lf 1657386792527724592) (lf 14631223386) (lf 68723570745373))))) (node (node (node (node (lf 548883) (lf 1135011022027194524) (lf 132506789224625) (lf 16107618416)) (node (lf 10268893319) (lf 1695823) (lf 3482023) (lf 138553095848026)) (node (lf 1482921) (lf 118761685926086) (lf 3391851) (lf 1482921)) (node (lf 132503030849681) (lf 8929260084949279064226) (lf 10940022812) (lf 132503030849681))) (node (node (lf 13355901063) (lf 1679561) (lf 68727329415221) (lf 16644522104)) (node (lf 12416393367) (lf 62127843434513) (lf 3162411) (lf 133056342933606)) (node (lf 7046766631) (lf 136904298930391) (lf 3506547) (lf 7046766631)) (node (lf 1482805) (lf 127558852821190) (lf 1425571) (lf 1482805))) (node (node (lf 909820593553113227) (lf 127007486173319) (lf 136905641238713) (lf 16107044931)) (node (lf 14698111115) (lf 50033618231379) (lf 3408207) (lf 14698111115)) (node (lf 102815948431499) (lf 53332555817045) (lf 3539325) (lf 102815948431499)) (node (lf 101167352135846) (lf 136905372803273) (lf 15704342563) (lf 101167352135846))) (node (node (lf 10403111059) (lf 58829979639883) (lf 2072701) (lf 14362124374)) (node (lf 1843345) (lf 14832804051) (lf 3539291) (lf 1843345)) (node (lf 8707709976289488486540) (lf 9298154428528259072156) (lf 85772107743256) (lf 8707709976289488486540)) (node (lf 1116994424494424216) (lf 68727060930637) (lf 15436464230) (lf 1116994424494424216)))) (node (node (node (lf 1335431) (lf 581699) (lf 132506722107568) (lf 1523779)) (node (lf 118209782161559) (lf 13960339658) (lf 3277079) (lf 131956428636256)) (node (lf 1368103) (lf 1777753) (lf 3285391) (lf 1368103)) (node (lf 1080961229026295952) (lf 893029) (lf 13087506460) (lf 1080961229026295952))) (node (node (lf 900812294115631238) (lf 1876173) (lf 136905641320629) (lf 14362001475)) (node (lf 1269787) (lf 114912858316945) (lf 3277107) (lf 138554169589866)) (node (lf 11342766217) (lf 136904298930389) (lf 3375481) (lf 11342766217)) (node (lf 12416622771) (lf 66528037642343) (lf 1523875) (lf 12416622771))) (node (node (lf 95118293049483) (lf 7047094345) (lf 136904768684216) (lf 16644595832)) (node (lf 10478164998020038606868) (lf 63227757748243) (lf 3539279) (lf 10478164998020038606868)) (node (lf 129205167022219) (lf 51133398294557) (lf 12214992912) (lf 129205167022219)) (node (lf 1515577) (lf 9150666052578913616040) (lf 16241680498) (lf 1515577))) (node (node (lf 14161240211) (lf 120410282221707) (lf 1711436585126035516) (lf 131955757547606)) (node (lf 352291) (lf 16443449557) (lf 3440993) (lf 352291)) (node (lf 96768768688294) (lf 193520556802128) (lf 12483493912) (lf 96768768688294)) (node (lf 12550824107) (lf 139104396091597) (lf 16644423800) (lf 12550824107)))) (node (node (node (lf 1597579) (lf 1630403) (lf 1666395641519685682) (lf 14631256154)) (node (lf 12282159239) (lf 53331750412365) (lf 3490077) (lf 15435874405)) (node (lf 127005875314855) (lf 53332287348761) (lf 3457393) (lf 127005875314855)) (node (lf 102816619602099) (lf 1941733) (lf 123155772080156) (lf 102816619602099))) (node (node (lf 352267) (lf 47834058006599) (lf 9150688575524852891828) (lf 15033172035)) (node (lf 10537361555) (lf 123709085573265) (lf 3473729) (lf 136355683172466)) (node (lf 12416524425) (lf 1794139) (lf 3187075) (lf 12416524425)) (node (lf 12685090997) (lf 66527500754985) (lf 14362001443) (lf 12685090997))) (node (node (lf 148435143573510) (lf 13490512009) (lf 2072763) (lf 15369617486)) (node (lf 8117414155484147122316) (lf 133605092909203) (lf 3473751) (lf 8117414155484147122316)) (node (lf 7315234859) (lf 123709890978005) (lf 117657408552976) (lf 7315234859)) (node (lf 11511308765289616048152) (lf 1630362445917470762) (lf 1523886) (lf 11511308765289616048152))) (node (node (lf 46731190542357) (lf 8634058124478226456770) (lf 3162371) (lf 123159932829786)) (node (lf 1400995) (lf 9003002018649834406036) (lf 3539297) (lf 1400995)) (node (lf 1450033) (lf 15101305041) (lf 117657945423896) (lf 1450033)) (node (lf 1548349) (lf 9298240007367613317292) (lf 1597622) (lf 1548349)))) (node (node (node (lf 188423) (lf 598083) (lf 2007157) (lf 15436562534)) (node (lf 1253401) (lf 62127843434569) (lf 3309861) (lf 16644874360)) (node (lf 127005875298439) (lf 123709622509781) (lf 3359091) (lf 127005875298439)) (node (lf 133603213631667) (lf 1612345848116297766) (lf 133051376877596) (lf 133603213631667))) (node (node (lf 13624254603) (lf 118211393167559) (lf 1693419988130267224) (lf 15435874371)) (node (lf 102814874558603) (lf 8265082710607389065360) (lf 3178821) (lf 102814874558603)) (node (lf 1342096881098178570) (lf 1558295504352788506) (lf 3416479) (lf 1342096881098178570)) (node (lf 101717107957911) (lf 136905372803303) (lf 15033720928) (lf 101717107957911))) (node (node (lf 1204243) (lf 15638012041) (lf 1925339) (lf 136353267253326)) (node (lf 1286289) (lf 8929206032956583854226) (lf 3391835) (lf 1286289)) (node (lf 11611234445) (lf 123709890928797) (lf 131951059927056) (lf 11611234445)) (node (lf 136901614297257) (lf 1941613) (lf 14362722390) (lf 136901614297257))) (node (node (lf 47830433718279) (lf 14832738507) (lf 3293443) (lf 128657491050586)) (node (lf 1384611) (lf 1540279456911376406) (lf 3457383) (lf 1384611)) (node (lf 97318524526737) (lf 63229100089443) (lf 128653061865496) (lf 97318524526737)) (node (lf 103916399665309) (lf 1657386792259289136) (lf 15033876576) (lf 103916399665309))))) (node (node (node (node (lf 9518817198302440800262) (lf 499769) (lf 132506990739664) (lf 16241836146)) (node (lf 12282175639) (lf 1504246261309063238) (lf 3547567) (lf 15369764960)) (node (lf 1482925) (lf 118761685926038) (lf 3457387) (lf 1482925)) (node (lf 132503030833297) (lf 8929278099347788546210) (lf 11678220316) (lf 132503030833297))) (node (node (lf 13356032135) (lf 1745097) (lf 68727329169461) (lf 16912957564)) (node (lf 14563877015) (lf 62128917192721) (lf 3309867) (lf 138553901154406)) (node (lf 7046897705) (lf 136903762043081) (lf 3539315) (lf 7046897705)) (node (lf 7852171315) (lf 127558852821158) (lf 1490979) (lf 7852171315))) (node (node (lf 15944059559947) (lf 7896134315035445444742) (lf 136905574121688) (lf 16107724912)) (node (lf 14698373275) (lf 63227623530515) (lf 3440975) (lf 14698373275)) (node (lf 102816082649227) (lf 53332555817037) (lf 3383707) (lf 102816082649227)) (node (lf 101167352135830) (lf 136905372803241) (lf 15704809578) (lf 101167352135830))) (node (node (lf 12013723795) (lf 50033081278475) (lf 1711436585663037532) (lf 15369683030)) (node (lf 123155772539024) (lf 16443416787) (lf 3318163) (lf 123155772539024)) (node (lf 97318524510375) (lf 1843297) (lf 10939990040) (lf 97318524510375)) (node (lf 12685107379) (lf 68727060930605) (lf 15704899690) (lf 12685107379)))) (node (node (node (lf 1597575) (lf 614467) (lf 1990771) (lf 1597626)) (node (lf 12282159251) (lf 13960339654) (lf 3522841) (lf 133055940280416)) (node (lf 1324080283297005574) (lf 48934106603545) (lf 3375473) (lf 1324080283297005574)) (node (lf 1080961228892078224) (lf 958565) (lf 113260167282716) (lf 1080961228892078224))) (node (node (lf 900812294652502150) (lf 1876181) (lf 139104933028053) (lf 14362894422)) (node (lf 50029725442067) (lf 123709085573321) (lf 3211577) (lf 133057014022256)) (node (lf 15637749927) (lf 136904298930377) (lf 3408249) (lf 15637749927)) (node (lf 12685058227) (lf 62129454243913) (lf 1597475) (lf 12685058227))) (node (node (lf 918828892453732493) (lf 14027399367) (lf 2072819) (lf 16913031292)) (node (lf 10478164998020038606860) (lf 63228026183699) (lf 3359063) (lf 10478164998020038606860)) (node (lf 8633913990596238000266) (lf 51133398229021) (lf 12483428368) (lf 8633913990596238000266)) (node (lf 3825639449) (lf 1925227) (lf 16644333688) (lf 3825639449))) (node (node (lf 14161436819) (lf 129207314800843) (lf 16980549869) (lf 133055269191766)) (node (lf 417827) (lf 14564368533) (lf 3473761) (lf 417827)) (node (lf 11812593834) (lf 193520556769360) (lf 10201096216) (lf 11812593834)) (node (lf 12550824091) (lf 139104396091565) (lf 16912859260) (lf 12550824091)))) (node (node (node (lf 1335443) (lf 1663171) (lf 1666395090623021106) (lf 15033909344)) (node (lf 14429642887) (lf 62127843434573) (lf 3522845) (lf 15704342629)) (node (lf 100617059360903) (lf 48934106505241) (lf 3482023) (lf 100617059360903)) (node (lf 100617462112403) (lf 2007269) (lf 15369207836) (lf 100617462112403))) (node (node (lf 614411) (lf 56630687948871) (lf 9298262528114529304756) (lf 15033983072)) (node (lf 10537361547) (lf 132505178595473) (lf 3506497) (lf 138554706460786)) (node (lf 15637881001) (lf 1558296054712647754) (lf 3219847) (lf 15637881001)) (node (lf 16443187381) (lf 66528037642313) (lf 14362632278) (lf 16443187381))) (node (node (lf 1187857) (lf 14564335817) (lf 1990891) (lf 126457662455886)) (node (lf 1269911) (lf 8929206034056162730178) (lf 3490135) (lf 1269911)) (node (lf 7315234829) (lf 123709890977997) (lf 119856431841296) (lf 7315234829)) (node (lf 101717107974297) (lf 1630361895557480490) (lf 1425475) (lf 101717107974297))) (node (node (lf 954862087519248530) (lf 8634058123378647646346) (lf 3187075) (lf 14630559834)) (node (lf 1466531) (lf 1761367) (lf 3342691) (lf 1466531)) (node (lf 3288702993) (lf 15101272273) (lf 119856968712216) (lf 3288702993)) (node (lf 8389107741) (lf 62129722695761) (lf 13825917006) (lf 8389107741)))) (node (node (node (lf 581639) (lf 11953940565911115726914) (lf 68727597867123) (lf 15704997994)) (node (lf 48929945346069) (lf 44535523123217) (lf 3326245) (lf 16913309820)) (node (lf 8486285992611741450374) (lf 136903762043093) (lf 3391859) (lf 8486285992611741450374)) (node (lf 133602945163411) (lf 1612345848116068390) (lf 136349911810076) (lf 133602945163411))) (node (node (lf 11476885643) (lf 127007486189767) (lf 1693419988130267192) (lf 15436636262)) (node (lf 12550627475) (lf 8855378520966094717072) (lf 3293509) (lf 12550627475)) (node (lf 102816082665643) (lf 121510733373595) (lf 3441021) (lf 102816082665643)) (node (lf 101717107859607) (lf 132506789404873) (lf 1876131) (lf 101717107859607))) (node (node (lf 5570256915) (lf 1663051) (lf 1925307) (lf 138552290541646)) (node (lf 1843357) (lf 7852433491) (lf 3440987) (lf 1843357)) (node (lf 15906218155) (lf 139103322218701) (lf 133050571571216) (lf 15906218155)) (node (lf 136901614297241) (lf 68727060930667) (lf 14631157850) (lf 136901614297241))) (node (node (lf 1252013892092182534) (lf 15906480331) (lf 3326211) (lf 131956025983066)) (node (lf 1417379) (lf 1540278906820018198) (lf 3506535) (lf 1417379)) (node (lf 132503030849709) (lf 106993846205060452603936802) (lf 133051108442136) (lf 132503030849709)) (node (lf 103916399599773) (lf 132507057856721) (lf 1876150) (lf 103916399599773))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6a35dc17b0a95 0x8c235ec20d0426 0x93c14646bf84ae 0x151c27c46c18522) (w 0x1a241d6869089f3 0x121e24384b88d87 0x144a25cc5330a61 0x8c2289c5310a66)) (q (w 0x14cc27643298652 0xdbc363c5310d8b 0x10f2365c4410d93 0x13e429646cd875a) (w 0x12fc273849c8d9f 0x13f2368c21f01f6 0x1b4e1d084fd890a 0x1afa36ac12f0799))) (q (q (w 0x1b5e14786bf84f6 0x5ca36cc5470a1d 0xa9c1b746db8292 0x1b5e36b82908dbb) (w 0x15d41a580db0b21 0xdb4189831b0cc2 0x14d425446df86de 0x1b8604c80d88953)) (q (w 0x8c221cc1b70871 0x1b8e12782490556 0x50c372c17f02dd 0x1ba608c83a68dcf) (w 0x1bae29d853d09d5 0x1bb631785b70031 0x13c2377c4890a71 0x145c26446f189e6)))) (q (q (q (w 0x132e27984ca8993 0x13a4379c54709b5 0x18cc2dd80188deb 0x1bde37985388b77) (w 0x193e2e8864f0031 0x16f62de86370031 0x16b630785ad0031 0x18de1af835b0461)) (q (w 0x8c2190c3210651 0x16fc00c43298552 0x14cc26945bf8462 0x133e2a384ce8df3) (w 0x16a400c46fb8a5a 0x1be426345a98bea 0x1bfe08c81ca8dfb 0x17f42fc83130c11))) (q (q (w 0x1c0e26784e88e03 0x112a382c53d0a75 0x14dc24d47078656 0x42a24dc0fb095e) (w 0x87a257c6670b6e 0x174408545b7897a 0x120424f45d18d3e 0x51c0b9448181f6)) (q (w 0x199e06380d8893f 0x1c2607980f70395 0x31c06180bf0b75 0x29605280d88e17) (w 0xc2a386c0c301b1 0x5c2387c2150432 0x151c26147118232 0x137238ac4e90e27))))) (q (q (q (q (w 0x1c5e26884dd8a7a 0x10ac22347198672 0x1c6e27e84d48857 0x92a38ec2fd073e) (w 0x4640b9471f842a 0xa3412580430e43 0xb2433d424b851e 0x7dc2f747238d4a)) (q (w 0x86c1d447258b0e 0x126c0ea4727842a 0x16942ec801883ab 0x169638480188937) (w 0x16cc00c47098e1e 0xdf434545b38c56 0x1de0d880768e53 0xc1a0d8c14702dd))) (q (q (w 0x3cc08f42d185a2 0x102412c83ca823f 0xe5c224472b8816 0x66c0e3472d8726) (w 0x1452398c0830e5f 0xc4c2f64485890a 0xd4433a47338bba 0xfd22cac5950d26)) (q (w 0x140a1fac3950502 0x14cc29045038a8e 0x14ce2a3851c8a43 0x14722a3c243051d) (w 0x14b4221451d8dde 0x11ac241853e8d27 0xe541f944838a62 0x14c609f816e87e7)))) (q (q (q (w 0x1264377c53508e9 0x147a39ac0fb000e 0x14f427d47378a7a 0x105c1d0851f8a3e) (w 0x11dc23a80068e73 0x11de127871e88eb 0xa3a39dc7050a21 0x11dc146473d804a)) (q (w 0x5640a744778522 0x1d0615882308e7f 0x3623a1c41f08d5 0x1e406c47458122) (w 0x1d2604780d88e8f 0xe1607c83910709 0xdc61b886c70885 0x141a261c6d90985))) (q (q (w 0x5840b746d98a2e 0x4a40b7415b82b6 0x141629e85048e97 0xdc23a6c2e705b5) (w 0x11021b8c2a7075a 0x107c32f474f883a 0x1d4e15983788ea3 0x11b23aac0c10b59)) (q (w 0x133c287475787be 0x8f418e82308eb3 0x36211ec30b060e 0xf7c1fd475b80d6) (w 0x1d7e12082908ebb 0x1d8601180270615 0x63a3b1c03f02dd 0x4cc1e54765820e)))))) (q (q (q (q (q (w 0x8c23b3c4070816 0xc2a191c31d0646 0xcbc11847698486 0x11340db84368ed7) (w 0xc64220476d888e 0x634081818a8edf 0x636020828c8317 0x111c22581370791)) (q (w 0x4c4099844c8ee3 0x5c40b98141031e 0x1dd60a581728ee7 0xca23bbc251051d) (w 0x85414842af855e 0x1de6095811e8653 0x1df60e5877b838e 0x159e2b885670031))) (q (q (w 0x11b2194c2170651 0x12f2244c4890a72 0x12f610f80070dde 0x1d4038802b0052) (w 0x62014c0a10146 0xaec118402b81fa 0x2860ce81ca80eb 0xe0a051c3ab0891)) (q (w 0x94412340fd8722 0xe0e27985188577 0x12f22b8c197038d 0x136a130c26104ce) (w 0xba244c3370912 0x8609a802104aa 0xdba09ac3bd0819 0x12f226dc2fd0e06)))) (q (q (q (w 0x1daa25ec2cb058a 0xae403a46ef865a 0x141c28b84e080eb 0x994283c3d7066e) (w 0x117422b82dc8ed7 0xc6c36484428eff 0x1d2c0b946c9875a 0xce437a836a8e97)) (q (w 0xe0e1c184f08f03 0x13c61b78715050d 0x134e26986c506d5 0x161a362c129023d) (w 0xd241a585ef0402 0x1306260821e8403 0x14ec29e84eb06d5 0xffe1ff84468f07))) (q (q (w 0x15a226bc4f309ad 0x94183478581c6 0x14ec2364787860a 0x1e1229dc3510a7a) (w 0x924182453d8632 0xa841b647858f0e 0x9c01281c88f0f 0x1e2e0ee844c8f13)) (q (w 0xdb23c6c0df0b0d 0xb9c3b8478f8dea 0x145c277836c8ee3 0xeb41cd45158a2a) (w 0x1e4609881c88a2f 0x1e4e27686f905f5 0xf0c1d3812b0899 0x1e5e08a83a68f2b))))) (q (q (q (q (w 0x9c12343c38786 0xea23ccc3a5074e 0x111a36ac3a50daa 0x9cc146479b877a) (w 0x1e7e09783c88f3b 0x23419947a1889a 0x87a199c3050616 0x27403f421f897e)) (q (w 0x1e8e363843c897f 0x138a3c2c3250f09 0x2b406c44e389e6 0x1e9e04c85d28f4b) (w 0x145e2f285170bd1 0xa1a3d4c0c70ba9 0xef420347ab846e 0x1ebe086839c8f5b))) (q (q (w 0xe123d8c06d01b1 0x18c03b43858436 0x3f607c80fc80ef 0xb620d1c0f70345) (w 0xe5c21a42d98432 0x10de1cb8436886b 0x91a1c3c0f9070d 0x3dc0d04247842a)) (q (w 0xb7610c82dc8343 0xb5a0a7c0f5029d 0x86416d42d78432 0x486079812085b7) (w 0x10e2124c2150491 0x85c13b4439872e 0x9d610b827484ef 0xf2235fc2170d7d)))) (q (q (q (w 0xe4c1e643c98726 0xfc61ca83f0879b 0x1d321e5c3930795 0x3d439f474d8432) (w 0xaee10a82ba8e7f 0xeea3bfc2190efd 0xe3c21443bb8716 0x3be07781928853)) (q (w 0x4f2075c0eb021d 0x3c41bf410f81da 0x4f610a86e281e3 0x8f20c9c0150495) (w 0x83c130423d8e1e 0x98610884bc8497 0x1a1bfc47d000d 0x11e4003447d88fe))) (q (q (w 0x1e23d800688f3 0x3ea23dc49901f5 0x13cc24a40fb893a 0x123e25d848e88ff) (w 0x129224ac4bb092d 0x14dc25544978a6a 0x11e629584788933 0xdfa003c50d000d)) (q (w 0x139c10f437f89ce 0x124e2588492843f 0x11f224ec4b10945 0x3cc00c447d8962) (w 0x406080801881e7 0x6207cc0f90031 0x3d400c40e981d2 0x3de07b801881eb))))))) (q (q (q (q (q (q (w 0x6207fc0ff0031 0x173400c44a38b86 0x12ae2e48018894b 0x62258c5850031) (w 0x171c00c44bb8b9e 0x662a48018897b 0x42a006c00d0215 0x5c08540138026)) (q (w 0x42e2d8810a802f 0x3c61c4821301e1 0xe1a07ec21b01f9 0x86c07c43878722) (w 0x3a62d780e881f3 0x128a085c63b0215 0x192425243898c7e 0x129632384aa8947))) (q (q (w 0x12ea255c58d0961 0x190c25e44b18c9a 0x662a980188977 0x1eaa0c9c0090325) (w 0x139e2ed84bd84ca 0x139a279c4dd0989 0x1032273c2930566 0xfcc0b181030796)) (q (w 0x116c2ea43cb8ece 0x4c00680f68a1b 0x14d6135828c8a57 0xece1d983b50da1) (w 0x71c0e280950d89 0x10340b183f28a6f 0x5ec1fd4549880e 0x16161a884888aa7)))) (q (q (q (w 0xa4c15a86bb07f5 0x25404780f8856b 0xb6603482d88b1b 0xfee1fd873b08d1) (w 0x4c00b800d0935 0x16c600580c88b5f 0xf7c208851d08cd 0x3d228ec41f06fa)) (q (w 0x148426345c38122 0x13cc19b45c78822 0x99416484e709e7 0x13ea273c2b30bb6) (w 0x145c23385c98e0a 0xce228bc37d07be 0x99424445cd8dee 0x138c27f45cf87be))) (q (q (w 0x99411b839b066e 0x193622f85d48c77 0x147628e86e38bce 0x17942f4841f0a2d) (w 0x177418282330dc6 0x17a42f2851d0592 0x133c29e82f88a2f 0x1b5423382330a72)) (q (w 0x117c2f3838707be 0x178c2ec82c90baa 0x14342f585ed083e 0xf7c371451d8bd2) (w 0x1e9c18346d588ce 0x14743d5c5dd0dc7 0x14342f585ed0a2e 0x177c17282eb0686))))) (q (q (q (q (w 0x8c41ad85ef06aa 0x119a28bc5d90bc6 0x1c1419b841107a2 0x14bc379853307a3) (w 0x10f228ec41f0a5a 0x15241d5851d0a7a 0x175422f85e706ea 0x177c1a185dd0592)) (q (w 0x17ac2f6841f06aa 0x8c41ad85ef0a1a 0x1b8c28b85d90bc6 0x178c11882e505d6) (w 0x121c10445178bb2 0x11b435d851d8a8a 0x7342f7872501ca 0x175422f85e707be))) (q (q (w 0x14f62f783430bd2 0x2435dc71f051d 0x1ed614682770f67 0xdf4273863b0bb6) (w 0x17942ea845f0bce 0x1774164853d0f36 0x177c1ae835b0686 0x112c28685eb06aa)) (q (w 0xbc428b84470756 0x17642f1823105d6 0x8c417582e50dc6 0x126a1aac5d90bc6) (w 0x11021aec095011e 0xd440fb84838906 0x1b6426a4517883e 0x8dc1be82f907a6)))) (q (q (q (w 0x175229ec2c904ca 0x145c2f786e388aa 0x15a418c81d30f1a 0x1eae3d5878d81c6) (w 0xa1a3dbc4550bdd 0x8cc132835109e6 0x115418485e70bde 0x1ee62ea87a708be)) (q (w 0xa4c2ed80df0b0e 0x17743d582c306f2 0x17ac1aa85ed0f1a 0x173436a47bb8a1a) (w 0x17bc056841f06a2 0x17543d3845501b2 0x1d4c2f480df0b0e 0xb0c3c685dd0f76))) (q (q (w 0x14342f585ed0f56 0x11842ea45cd86aa 0x17362e686d58bbe 0x1b423d5c41f0bdd) (w 0x177a368c3e707ca 0x17543c687bb88c2 0x8c42e6831d0bba 0x17ac2f685d90bc6)) (q (w 0xf7c1fc45cd8a1a 0x17941de879887f3 0x17ac2ec82f709ce 0xb0c18344e78a1a) (w 0x139c2ee87b90f4e 0x17bc06f858706a2 0x115415f85e7070e 0x14342ea80e508be)))))) (q (q (q (q (q (w 0x17642f18231065a 0xcb41bc85db0526 0xd542ec85e30462 0x1c9429d44e78b9a) (w 0xad406f85110b0e 0x11542f385ef07be 0x1d4c2f485d508be 0xcb41aa837909ce)) (q (w 0x17342ec85e30462 0x178c2d742b58daa 0x139e044830686ab 0xd861b083630461) (w 0xb721b1c3df08cd 0x1446184830500d2 0xdb415180e10a95 0x16be3c1846a8a77))) (q (q (w 0xd8a2e6c03108e9 0x94c1d34363883e 0x1e4c1b546d58752 0x1e4e06f85e08f1b) (w 0x14423dcc23705f1 0x15223dec227049e 0x7121dfc225077e 0x6b40d147bf833a)) (q (w 0x4743e0c1cb0392 0xc3422547c3812a 0x1afe17186be8f8b 0xc7e193831f0461) (w 0x1e62193c3c10749 0x1db23e3c3a504a2 0x16da3e4c227078a 0x9643b645b78b9a)))) (q (q (q (w 0x125c08745cd844e 0xeac1d2449788f6 0x14ee274853a8edb 0x112a3e5c19b0395) (w 0x4c422647cd83b2 0x1f3e1f483c70812 0x1f46113822b0569 0xcea3e9c0790f49)) (q (w 0x1ee23eac36b0dea 0x10b43e647d78592 0xfe615083f88f9b 0xe923ecc26f0519) (w 0xef408f47db8482 0x10bc11847dd878e 0x1b1e363836a8fbf 0x10a610f85290851))) (q (q (w 0xb5616a8093060d 0xa32294c27f080d 0xaac3a0427f84fe 0x14a629485488e83) (w 0x15223f0c087038d 0x3ba2a4c28f04a6 0x91414744ad895a 0x1f9617182dc8fc7)) (q (w 0x14923d1c7a306dd 0x107420a47e789ae 0x8fe11f83268fd3 0x1b74193c38307f9) (w 0xb2417d4383854e 0x1fb616482f88fd7 0x1c5e19b871705fd 0x112a3f7c3190bd9))))) (q (q (q (q (w 0x13cc25e47f18862 0xef41d244f384ca 0x1fd617684368fe7 0x68a3fbc1b90891) (w 0x1fe60e281c9011e 0x3ba2d7c3530b5d 0x3c42088413058e 0x120423d84f70952)) (q (w 0x7e41dc83b70da2 0x119c21e86cd03f6 0x14cc20f846b06c6 0x12e4275870509d2) (w 0xc542ee40f189da 0x7ee22f85e683f3 0x3ca163c45b0bd5 0xc22034c02300d2))) (q (q (w 0x74c30443638486 0x5c00985a8876f 0xd2c3c043b98bfe 0xee600683b8887b) (w 0x5ba233c37b0ed9 0x100c0b74481830a 0x25c04885a88807 0x1d2c090817289ef)) (q (w 0x1fb416487188243 0x5c439f81728d9b 0x1cfe0c281708e33 0x1a4a16cc2e305b1) (w 0x9ec13b4693899e 0x1db615184f084f7 0x1bd61b586f5066d 0x1fee06180bf0b51)))) (q (q (q (w 0xe7a1dcc5ff0771 0x74c1d684430d9e 0x1ff60b0840a8d9f 0x68228fc51f0821) (w 0x1a418441a18366 0x5fc3954069860a 0x117438c472b8206 0x20063f283088fff)) (q (w 0x3da160c26b0581 0x9ec14740f780ce 0x1afc184427b8522 0x90c3b48291051e) (w 0xc1c12882488d7f 0x4640e447698616 0x3d407981729007 0x201e04b86be900b))) (q (q (w 0x482404c0a901cd 0xa3c14682410086 0x4f413f87669017 0x9fe11983a0827b) (w 0x41409581a3038d 0xc2a3b3c7c1023e 0xe141ed480d9002 0xeac1ce480f88ae)) (q (w 0xf5c28284fa9023 0x204422448138742 0x25404786ec9023 0x24008809a902b) (w 0x205e40a80d88137 0x7240e2809501ed 0x152615885489033 0xf523adc75b038d)))))))) (q (q (q (q (q (q (q (w 0x9f413b481b86fa 0x207e129871e903b 0x20861bb85350ddd 0xde2411c2510e3d) (w 0x72a197c32f06ca 0x209e0b9882583d6 0x11e02380490e69 0x12605780710199)) (q (w 0xff239ac37d0825 0x3441b24829854a 0x1e3c19d40d186f2 0xdfc253478f8696) (w 0x34251482b821e 0x16b2416c69b0026 0x20be30d8013001a 0x3407a80f302d5))) (q (q (w 0x1e02418c10b0026 0xb243c048338626 0x20de00b882e906b 0x5ca418c0171061) (w 0x22c0e54839822e 0xa041f9408b822e 0x362140c409081a 0x20ee04083f3817e)) (q (w 0x20f613282a30f1d 0x72a41fc1f102e5 0x5fc0b8484180d6 0x211605484e69087) (w 0x91a423c6c70881 0x7ac06c42478daa 0x212e1a585149093 0x1382419c2c91065)))) (q (q (q (w 0x50c38c484d8da6 0xfbc395484f82e6 0x4c409581708e57 0x2940f885f090a3) (w 0x1a441985f890a7 0x116c0b98607004e 0x17d405681e10c12 0x17f41a580a90186)) (q (w 0x16243fd85d301c6 0x17c406385fb0172 0x5a20f0c853014a 0x182a42ac1310256) (w 0x121c10481f708aa 0x5ec153836d09ea 0x21541dc86e50c0a 0x17f41a5885303c2))) (q (q (w 0x162407080e30a9a 0x17c406380b90bf6 0x78605281cd0ba6 0xee61a4834b0b41) (w 0x18522d0c83903c1 0x18442a7858b107a 0x30c06288538c3e 0x3044294857815a)) (q (w 0x1c2a429c0ad017e 0x16cc25585ad107a 0x215c42980190976 0x2fc2de4019815a) (w 0xff241ec6170186 0xeb4153834b0a2a 0x18742a7858b0c2a 0x2d406086250c42))))) (q (q (q (q (w 0x212c30a4515817e 0x2dc06283fd0b16 0x153c2d683ad054e 0x145431286210c3a) (w 0x117c194801887fb 0xff406180b9100a 0x464071883d0a2a 0x5cc0ba817f02fa)) (q (w 0x77c05285a102de 0x1bcc29d451583c2 0xb24163453b8672 0x177c16188450bba) (w 0xb1e05285d50f52 0xc3439983630bb5 0xd2c16387810a76 0x126c2c380e30bc2))) (q (q (w 0x177c06180bf0172 0x2b428a87a90baa 0x78404381df014a 0x30c41c870886c7) (w 0x75c422806d105e 0x5a28ac08703b6 0x20ca29dc0bf0c36 0x1a1c33c869b0696)) (q (w 0x284071869d0b2e 0xd540438117001a 0x145425785a50b2f 0x20bc06180c70172) (w 0xd8c08583550a76 0x77c0eb80a5015a 0xd8e0f0808703b6 0x20bc06380b90b2d)))) (q (q (q (w 0x42c29d84af01ea 0x1e0228ac03f015a 0xb1c2f0834b0e66 0x31c2ef80ad01c6) (w 0x145409f80b90b0e 0x75c0ef81db06c6 0x5c2163c0a503c2 0x56416385d5022e)) (q (w 0x75c0ef81db0a2a 0xb1e1b180a503c2 0x188c25c874f0835 0xdac41980fd09da) (w 0x213c189834b0232 0x2b40e680e3107a 0x17540a186130c4a 0x75c0ef81db0a2a))) (q (q (w 0x162c036806b03c2 0x16b40608615016a 0x2941b1803f058e 0x2fc09f849a8b2f) (w 0x75c28a82c70b2e 0xfc0f081db03be 0x1a20edc0a506c6 0x3d40e580270152)) (q (w 0x1c3c01f80bf03d6 0xb4c0644069810e 0x22c0d180db108a 0x2112045c1d70016) (w 0x1754045870900da 0xd8c01f81db00d2 0x1a605281e1010e 0x22e073832503c9)))))) (q (q (q (q (q (w 0x41c04c81cb0256 0x794156831e814b 0x4240ae80a500b6 0x84095870f020e) (w 0x72c08c824902ce 0x188a052c2510132 0x1144313851708ae 0x5c0a781d90c4a)) (q (w 0x186c2c58615014a 0x2d403481cd0baa 0x1ac0e5812b0182 0x1b41858307061a) (w 0x4f2052c0990e12 0x614404823d063a 0x76431286cf0c42 0x186c2b6861d0a76))) (q (q (w 0x4ac08680b500d2 0x4641248233061a 0xc1c128806b0396 0x4f604c806d0616) (w 0x4f4083817d0115 0x4ac05a806902de 0x1b4183806b0396 0x175404c80a50e12)) (q (w 0x29622780d08117 0x18940be81d9105d 0x10f4073831b00b6 0x162c034856d06ce) (w 0x4f4052883c827b 0x894113824f05ba 0x1a418480210492 0xec05b8011015a)))) (q (q (q (w 0x4643b482c30256 0x31430a80990baa 0x7dc2c240218116 0x113c30f862704ca) (w 0xc8c14183dd0efe 0xb7441e837706e6 0x8418682e3087a 0x186c2c586150c22)) (q (w 0x2b438787690586 0xec05b80410022 0x46404c808b018a 0x1dc415740218baa) (w 0x63c083810903ca 0x39c1bb82b3060e 0x634360816f00b2 0x1a42ea81190042))) (q (q (w 0x2dc020803f0e1e 0x8609580990116 0xfc01081730ba9 0x14743a140218116) (w 0x22e15386c88077 0x72a010c0210dc1 0x17540f28117035a 0x5c42ea40a580d2)) (q (w 0x294095c1310256 0x17a2052c0210132 0x152c2f285e10116 0x20ba09ec5ed0ad2) (w 0x7642ea8117109e 0x24005812b014a 0xd2c2c540218042 0x99414340a58c2e))))) (q (q (q (q (w 0x8601085f08257 0x78c0d681b503e5 0x35c2d4814710aa 0x8403480970132) (w 0x1d84013880082bb 0x31c22d817303b7 0x30c2d481f101b2 0x786010815d01b2)) (q (w 0x1c2411ec117104d 0x57406c80c303c2 0x2fc3a2415d8042 0x1c220aec02102ba) (w 0x1c243fd41e18132 0x45c0e54283817e 0x7a60f480d8855b 0x7cc06181db0e11))) (q (q (w 0x6ec04c83f303d2 0x116c230815d0ba6 0x7bc37041e98042 0x174c04c81cb0042) (w 0x1520f4c1e902ba 0x174a163c4790916 0x7a40f8815d0dc2 0x116c30340218042)) (q (w 0x164c1a9868482bb 0x1d4432d41e98772 0x158c20f855e83e3 0xc7622d880c85a7) (w 0x180218fc4d30fd5 0x89c1b2432386fa 0x7a42ca4363844a 0xd96011817083d3)))) (q (q (q (w 0x1124225825b0f3d 0xbb411387a086e7 0xa1a1dcc373086e 0xefa269c2f90dfa) (w 0x1d6113822100ea 0xcea1dfc3bd0811 0x147c1cd451584ca 0x144400582488a3b)) (q (w 0x12a423d451f85ba 0xd8410184728953 0xd8616487168407 0x15b229dc7330bc1) (w 0xf322c2c6250632 0xc64258459584b2 0x3cc40c45978ace 0xc4c18c85788b43))) (q (q (w 0x160418a86908af3 0xc6c2ba45798af2 0x1bc0d145818cc6 0xf24202816e8b4b) (w 0x210c3b9469184b2 0x89c11582be8d3b 0xb242e384bc857f 0x31407945c786fa)) (q (w 0x160433846fd8182 0x6cc0e245798af2 0x160638486ec8367 0x9b61ab826d0681) (w 0x15f21abc5c90739 0x1a3a2e4c68b062a 0x5ba387c57f062a 0x1c6c1ce47338296))))))) (q (q (q (q (q (q (w 0x1fac3f384168e8b 0x2fc2c0474f8592 0x1d4604c86e10186 0x1a4640f8691051d) (w 0x1b022a4c2250a91 0x1cba3b0c22504ee 0x8dc26d472f811e 0xdf4426833c8ee3)) (q (w 0x117c321477384ca 0xe2416482370ee6 0x1fec22d81190c92 0x3cc37683290c56) (w 0x30c38580bf0506 0x364141c10d015a 0x3cc19485b28eff 0x20404285a88f3f))) (q (q (w 0xe1e10d83868103 0x205216cc30105b1 0x21c04043018132 0x14ae00b852a8103) (w 0x1ef2395c1090e55 0x8a43e447a184ae 0x1dde12b87768f53 0x1f0a3dec6e1102d)) (q (w 0xe3c21447c38016 0x10a6004880a871f 0xdca3e4c0ed1055 0x42410143738e5a) (w 0xe361c686d08407 0x14aa1c5c38b0765 0x118418e43b38216 0x14ae3a58690863b)))) (q (q (q (w 0xcfe020833f04ed 0x1f02348c61b106d 0xb2421e46d1822e 0x9061208120887b) (w 0x16c23f3c7430c11 0x8dc1cf45b18012 0x15c604785709003 0x1da2404c3491065)) (q (w 0x840e3870900de 0x197c11b86a69017 0x20561248308901b 0x72a1b9c11906e5) (w 0x106a0cfc08f033e 0x1c7a40bc2c306f6 0x11da3b0c27b0ec2 0xf641c348278086))) (q (q (w 0xe9c36a83cc87b3 0xeb434982fc879b 0xa843b84693846e 0x15c62b880168dab) (w 0x20ae35383ad0d71 0x3ca419c3bd0891 0x1f5241bc819022e 0x25440247d58696)) (q (w 0x9441bc4845811e 0x1a941d686b49097 0x4c00b8804909b 0x45c04a81c290a7) (w 0x215642080d88387 0x11da123c2470751 0x1d6a42bc00904e6 0x1d6e1948837108a))))) (q (q (q (q (w 0x136a42cc3c3031d 0x107c339485b8466 0x9941eb485d8cde 0x1dc6151877090bf) (w 0x71a1e5c2930795 0xc6c42348618042 0x1b1e363844290c7 0x193a017c25d005d)) (q (w 0x11a2404c4a31012 0xd5e1ef837d06ae 0x34009801701f1 0x5c07943918722) (w 0x2196173843688d3 0x219e2af82a50cb5 0x21a6359841f0d5d 0x11a0a9c153092d))) (q (q (w 0x33c066807100e6 0x1d5c39d875c808f 0x7f40ca81f280e3 0x1cee078836a80e7) (w 0x6743df8023038d 0x21ae18c87ea8047 0x10de0ce8195086d 0xd5a05ec0bd00e5)) (q (w 0x18ea1abc41f075a 0x4440b8463b8592 0x21be04981c690db 0x1d0a438c1190389) (w 0x1132375c36b0dd6 0x200a439c4490fea 0x7741c848758132 0x3407a487783b2)))) (q (q (q (w 0x342d94879802e 0x195632a80170026 0x16ea31dc37d0c75 0x21ee25585bd0696) (w 0x4c00b800d0b79 0x5c41646878d0e 0x21f61768438905b 0x111a43fc08f106d)) (q (w 0x20da440c3970726 0x3ba441c1b10e5e 0x50c43b44a98952 0x2216138828c90ef) (w 0x1ef23f0c0690fc1 0x45c3bf47bd828e 0x60c0bf84ae910f 0x222e1a187529113))) (q (q (w 0x20a213dc02704f5 0x10bc3a0488d82f6 0xfa61f4840a911f 0x1bb2448c37d082d) (w 0x4dc3cb40838106 0x6bc0da81c4826f 0x1ebe1d587ae8f2f 0x14c2449c1110ff1)) (q (w 0x84417f453182fa 0xd242354895841a 0x22660be816e912f 0x8d4188829b09b5) (w 0x18041de86048537 0xbc617884368623 0x1124175825b0661 0xd2418f42eb8896)))))) (q (q (q (q (q (w 0xede1db856a89b7 0x21b244dc1d101f5 0x4c43c41818302 0x6241d948798216) (w 0x1a6c4164187830e 0x17ac3eb85e48313 0x1e1a34dc5df0bb6 0x19fa193c2a1064e)) (q (w 0x155a416c6b30692 0x1fe22abc5630692 0xef42264115822a 0x86c10a83a48ac7) (w 0x227e21b844a913b 0x124623c84910165 0x7f432a405f80be 0xdf439c41fd8b1e))) (q (q (w 0x56443c458f846e 0x4c00685ba8e73 0x1892450c679002e 0x7643f848a38636) (w 0x228e451856c8fe3 0x1a02452c3150af5 0x1a142dc867f01e2 0x3c631886830b26)) (q (w 0x19cc338885d08d5 0x19fc26d86ae8b27 0x9c3b445b98d66 0x157a185c1c90616) (w 0x452318c65b0546 0x342344115820a 0x153a234c0130216 0x189430e86210116)))) (q (q (q (w 0x29605286148117 0xaee01283030575 0xc0e39683b90ff1 0x184a2e4c5c90cd5) (w 0x15b233fc56d062a 0x10423b408b8116 0xc0418f85ba8d0b 0x1ace04780790946)) (q (w 0xba13ec27d067d 0x264430402f8272 0x1d611480748273 0x173219fc2f70ea1) (w 0x26440545cd8452 0x125e07684968ea3 0xee2076c0ed02a5 0x19dc07841538e5a))) (q (q (w 0x95e12b85cc81e3 0x3d21dcc5b90cd9 0xcfa2dcc095011e 0x76e04c80c703b6) (w 0x128a0afc15f10f1 0x1c2c43d86ed106a 0x173606180ad06ce 0xc2a1c1c3ad0705)) (q (w 0xf422d2c1c70b4a 0x18421e8c4dd0e6e 0xdf43a74677846e 0x202e0c881f28ff3) (w 0x162a2c2c5850c25 0x19ea41ac61506a2 0x218617e87eb046e 0x1a9243dc8950c59))))) (q (q (q (q (w 0x21a41b886a7083e 0x2132169c84705a6 0x12e4221882b083e 0x1b7415384ed0d96) (w 0xb4e1698557105a 0x18742a783830c2d 0xc4c30b43718c42 0x155e1b883838c26)) (q (w 0x16ba256c0070959 0x17842c386dd883e 0x185a415c5eb0bde 0xcfa363c6250d8e) (w 0x26401081c9022e 0x8541118332905b 0xcce0cc81388447 0xeb418d82a70f45))) (q (q (w 0x15b430b854f083e 0x224a153c6230c3a 0x45c37e47a3820a 0xe0e1c1862490d3) (w 0xcfa39dc3530e75 0xcfe04c81c9023a 0x88e11082190445 0x189431382a70c41)) (q (w 0x22560e985669127 0x15a41b381d30279 0x374392882a827b 0x15e409ec367027a) (w 0x7fc0f9482b86ce 0x1d2c0b9818f0382 0x229e06181470362 0x225406180d901ce)))) (q (q (q (w 0x20ac1b3857905a6 0x1d0c2bf42d388c2 0x160e0e982070b06 0x110c42e87eb1099) (w 0x1c1425c85830882 0x13ac27680f1099e 0x3740f4836b09d2 0xd9c2bc80d900f2)) (q (w 0x13ae05c85cc81e3 0x36407880790771 0x11841b3857909d6 0x23c1f940f185a6) (w 0x3742c540f181e2 0x188c44982d38e76 0x188430c860d0b56 0x3c41b385790c4e))) (q (q (w 0x6743bd80a081e3 0x13b622d80f08773 0x1b1c1a484590c29 0x18742b681d3075a) (w 0x160e1b386270c42 0x3c41b3857909da 0x15a418d813c81e3 0x3c622d80f1105a)) (q (w 0x188c45182d3054d 0x188430c860d0b56 0xfd209ec3670c4e 0x5bc407828d02c6) (w 0x160a153c14b04e6 0x3c6078813d1146 0x1a4043877f0391 0x1cc4386849a827b))))))))) (q (q (q (q (q (q (q (q (w 0x3c409e808700d2 0xb4e021828c827b 0x1b821fac08d0b01 0x153c0bd855707fa) (w 0x13b61b3862101c2 0x155e1a48783112d 0x3c609e84ed01e1 0x3842a7817b06e1)) (q (w 0xdc63bd87ca827b 0xc7a276c45501e1 0x1c3437645818696 0x15e403480870e5e) (w 0x160e41683670626 0x3643ec80b50149 0x10c07a85b9029e 0x4340b8817302fa))) (q (q (w 0xa3c14682330d9e 0x1b2414982a10c22 0x15b40e9808b0d8e 0x18741d6860f06ce) (w 0x13b42ea8367027a 0x153c0bd83fc8117 0x228c1c186e101c2 0x22e276808b06ce)) (q (w 0x3c404584550c41 0x20e04680828117 0x30c05f80b90955 0x30c05f84a4811b) (w 0xc4c183861281e3 0xc04384413d861a 0x20c2b343fd8182 0xfd42b3408380ca)))) (q (q (q (w 0x40404e81e487eb 0x88c1fa85a10056 0x22c2f6402b85ee 0x160422d86b48203) (w 0x19c403c80870af2 0x22c1b3882d0e1a 0x37445341e58202 0x22c0f2859f0e1a)) (q (w 0x118434141018202 0x12c2080c08b0202 0x79604581010e92 0x1892111c6e10c25) (w 0x9220f2c08b03ca 0x4043124249849e 0x2fc25841018116 0x4060f2808b0202))) (q (q (w 0x79620d844f10f9 0x22e04581010c49 0x133c11982fd0bb9 0xdac15b84e9051e) (w 0x1e4043857901ce 0x1a6a080c36701b2 0x14ec2ee836b0e06 0x39a080c10106ce)) (q (w 0x1c34240824f810e 0xd2c2c343f5828e 0xfd422d81010bbe 0x804405410186ce) (w 0x17741be831f0e9e 0x15e42f285eb0bce 0x36402180db00f2 0x1db21a5c36708ee))))) (q (q (q (q (w 0x176c2a5823704ca 0x179429d85e70bba 0xbcc06a43f586ce 0xd2422a85d085e7) (w 0x2f42578189063e 0x10c3a5817f00f2 0x11dc1a581b101b2 0x116c08080db0af2)) (q (w 0x101a1a5c3670116 0x8b41c98395057a 0x1d2c0bf80130452 0xfd40a381b1017a) (w 0x22c08080dd0696 0x8dc32d422986ce 0x8a622f8228857b 0x1d2c05e817f1141))) (q (q (w 0x8a42ef81470362 0x2052080c08b0202 0x8a616e822705c6 0x13a080c6e10201) (w 0x434369404f8556 0x23c0cd83708697 0xb2444843718936 0xdc6080837087eb)) (q (w 0x193a257c6b301b1 0x160c25783490e92 0x116c1b8810108aa 0x4043a485ba86e3) (w 0x3b440d410186e2 0x101c104861f07ba 0xe2c149817708a2 0x153c21083ab076a)))) (q (q (q (w 0x189c22084430dbe 0x1b64274852d01ba 0xd1c1a481d3090e 0x13542678345014a) (w 0xbec3c6856d09b2 0x3641648079010e 0x188c37086130706 0x186430685ab0c3a)) (q (w 0x1a92076c03106ce 0xaf63f582fd057a 0xbee00880990ecd 0x3b2114c2290ed1) (w 0x4a076c08b0202 0xb40bf80ab03ae 0xf6a0ebc48102de 0x52c139828d0806))) (q (q (w 0xd1608085d484e7 0x5c4421818310f1 0x106c0cc81c102e6 0x74c43182c3083a) (w 0xe0c03c856d0f1a 0x1b8406c80870c26 0x189c1a4861b06ce 0x22c1a2844f01fa)) (q (w 0x21b21a2c0ed0202 0x115c1a243478306 0x81c42340ed81da 0x107c1a48557068b) (w 0x16b21b8c6230c4e 0x3b608080ed0e92 0x60e0c1811102d5 0x3b608080ed0c29)))))) (q (q (q (q (q (w 0xd14375410188c2 0xa3c33b4345883e 0x184c1d5881f0736 0x6441a081390a52) (w 0x14cc20884130586 0x1b2c296829309f2 0x36c2b681d30882 0xdf41a183530b16)) (q (w 0x189c30f841f068a 0x40422e861d0c46 0x88a1a2c08b01da 0x4061a281010626) (w 0x406080845301d9 0x88e12882550155 0x9462a780790ee1 0x3b607684590201))) (q (q (w 0x202437641018186 0x95605680bf0b76 0x40412a80bf0055 0x1852080c0ed06ce) (w 0x404231425586e2 0xd1604c82288203 0x31c1a9c0c50ea9 0xed606283fc86e3)) (q (w 0x40607683710201 0x95612a837188be 0x184a139c2730689 0xdc412a831305f6) (w 0x954189861304e6 0x22c08083850022 0x1b4015427386e2 0xc6c3098083027a)))) (q (q (q (w 0xd9c13982550626 0x40422e837101da 0x30c01584ea8107 0x3b405f80ed06ce) (w 0x95601586ec8203 0xc4c07683670186 0x31c07680bf0202 0x13e413f410181da)) (q (w 0x6408684e90522 0x12040b9837d06d6 0x1874311861f014a 0xfc02083670baa) (w 0x40404580ed0192 0x9cc05b85ac84e7 0x39a139c10101da 0x120411782e903ae))) (q (q (w 0x2dc16e81110d82 0x8a43b38041007e 0x26412a813d0f82 0xc4c309830d06ce) (w 0x40404580ed04e6 0x185421e858a83af 0x39a117c6130c46 0x1cac054814f0902)) (q (w 0x44437877d060e 0x2d4036806500d6 0x22c1b380b5045e 0x1b409e8083015a) (w 0x40407681d700ca 0x20c229808308a2 0x2a617b83b48107 0x62080c45b0105))))) (q (q (q (q (w 0x2dc01f84810d0a 0x8ac1e5413d8b5a 0x73421c86cb044e 0x106c0e3841d072e) (w 0x4f4035806500da 0x184c18985d5089e 0x3f404180ed0116 0x4042ea40658202)) (q (w 0x1b94199882e827b 0x3b4015803f068e 0x20c09e836700ca 0x21ba015c1010116) (w 0x1ac03682d503ca 0x20c07680650056 0xae041845701fa 0xd2435c84550c49))) (q (q (w 0x116c3124065863e 0x21c2bc80650d6a 0x1b8406c867100f2 0x196015868306ce) (w 0x19401584610c49 0x2423087fe80cb 0x3b604a80d88107 0x362080c3870751)) (q (w 0x85c145413d818a 0x85418241d7842a 0x115430941e58432 0x85e0e98516842b) (w 0x8661c98395080d 0x1c2117c1370229 0x1eac2f5407182f6 0x9ce0fb875684ab)))) (q (q (q (w 0x48213fc471088d 0x9dc148428b828e 0x1c60fb807085ab 0x1e2a174c0dd0a9d) (w 0x8cc23342fb878e 0x121409583d307f2 0x14e42a087130a06 0x9943ab83df0542)) (q (w 0xc6e15280708627 0x1454019805300bd 0xdb427486f3066e 0x214a019c2650546) (w 0x51c07a405f801a 0xb6616c81c68667 0x9820f8c1f10cb9 0x12f414c805100a6))) (q (q (w 0xa6616c841a84c3 0x207216cc2c305fd 0xd1635d828d0012 0x21620dbc1b703c5) (w 0x1c840b8815907b2 0x6cc22543718232 0x56439041b383b2 0x117c08041598e22)) (q (w 0x4063e1811d048a 0x1c82049c09305a1 0x73c44d411d8296 0xb4622a8528848b) (w 0x1e6a1cac3ef0ff9 0x58c09a43b5885e 0xb7c1c643cb8f5a 0xe36058833a85bf))))))) (q (q (q (q (q (q (w 0x21c398870d106d 0x8c0ed43d980d2 0xff6151836c87f3 0x13e146804f0089) (w 0x71c08b819b01e5 0x1bec3b744038392 0xe1a209c86b083e 0x3940c7443988be)) (q (w 0x134426e8336887b 0x10440d384a88883 0x4641d44467882e 0x12a608d877e88e3) (w 0x12a4257c83f01b1 0x117c13d883e8953 0x13ae20f876e8963 0x98625e829f04c1))) (q (q (w 0x125a14fc3f90391 0xa7a1fcc155034e 0xcf214fc097017e 0x1b9c02f44ed8592) (w 0x53c00488268a53 0xfb41e287b4829f 0xfa42058135081a 0x11cc2288344826b)) (q (w 0xf141de8401088a 0x38c0f14135826a 0xfa6167833c868b 0x1e41ce871b0579) (w 0x6bc3cb81c7021a 0x92e03e824a835f 0xb5a0f2c1e50c5d 0x115430e42d78a3e)))) (q (q (q (w 0x14ee44e87988a3f 0xe1a2abc559077a 0xf1c21587950f9e 0xefc0bf85da8857) (w 0x10c4215865507de 0x8fc2df43bf8f36 0x5c009800d07da 0x1d041e587ad0722)) (q (w 0x10ac1cb8431077e 0x1e6c1da83bd113a 0x101c23784468723 0x3cc0b68354876b) (w 0x57c00b8013001a 0xf1c10c83ef0802 0x1154417400d876a 0xed41e38219002e))) (q (q (w 0x78c17284e6802f 0x8c4217844b08e6 0xa343d9826b0dc2 0xf1410c80ff031a) (w 0x5c1ca83b5078e 0x1ec418340ff801a 0x3fc147881f0122 0x5fc2e940ff876a)) (q (w 0x57e00680170816 0xe5422981350a6d 0x4d6205854702fe 0x57c09a84550345) (w 0x5c22780ff0016 0x17c2006c3b5001a 0x34218844b03b2 0xd8430a400d88aa))))) (q (q (q (q (w 0xb2417f40178c46 0x75c1c8800c81ff 0x4d61cb888e801b 0x39a0afc4550be1) (w 0x75e418816d8406 0x1f74013800905a9 0x2c04a87c083c7 0x11dc04981e08407)) (q (w 0x5b4009409384ee 0xbec0f182030126 0x112c0ef81d9088e 0xacc15b874103ae) (w 0x114422a82ab0562 0xbec440844f08a6 0x764223840507fe 0xca40af844b03be))) (q (q (w 0x24c19481348127 0x1842006c391001a 0x2262006c00d08aa 0x6d43fb40938286) (w 0x111c0db844c826b 0x57e150836e8287 0x5b641987f50ac5 0x18242fe87010db9)) (q (w 0x6de2c486070c16 0x75e14e82970981 0x7dc10481d1008d 0x1c541b441e386a2) (w 0x45c0454219897a 0x3c2045c8030392 0x5cc13bc0d9022e 0xa5c42481ca852f)))) (q (q (q (w 0x6c4252427784ee 0xa5e13b808f012a 0x191c24f85b902e5 0x7ca14ec277037e) (w 0x20e40b981c101e2 0x58421e42b184ee 0x444015868d052e 0xac40f381c50232)) (q (w 0x79e358829d1072 0x191c0f381470b71 0x191c43f41e784ee 0xdca14bc29d04ee) (w 0x7cc22a81530372 0x79c14e82770382 0x1c8400480f108b6 0x51c0b98297028e))) (q (q (w 0xb2422040f1852e 0x10c0b741538fda 0x10a43ed875f080a 0xf4c32041e78132) (w 0x216a13bc20f0426 0x96c44f42978526 0x67443983c9044e 0x5fc1d9425b832a)) (q (w 0x60e0ca818302d6 0x6541d9815904b5 0x51c0de872d0306 0x7b40b941598382) (w 0x96e0cd849a83db 0x7b612d81c103d9 0xbaa12dc7290d11 0x1d3c33a429d85e2)))))) (q (q (q (q (q (w 0x112a158c68f0cc6 0xb5643282db05c6 0x7b207fc23701fd 0x51c0c141ed812a) (w 0x1a0439a867c8307 0xbc4179843685b7 0xa7417780d485c7 0x7fc02680df0662)) (q (w 0x7b406180870132 0x21cc1e383b3078a 0x6540de872d033a 0x16c15b827481ab) (w 0x11840738045030e 0xcb40618087032a 0x24043802f0456 0xecc0f6814508be))) (q (q (w 0x6543968873078e 0xa7606a819d037a 0x179c2f287f90bbd 0x9b4172c5eb0bba) (w 0xc3400a82310662 0xbbe02580e685d7 0x354175832d053a 0x30c04380790322)) (q (w 0x60c1e2819b05aa 0x7b422f80990382 0x1cb443983c70766 0x6740de819502da) (w 0x15a40fc85e081ab 0x7fc02682e282db 0xadc23082748337 0x61c025805b008a)))) (q (q (q (w 0x24043802f0186 0x12e0ca83b3028a 0x66c02587d1049d 0x35422584370456) (w 0x21cc1e383b308be 0x1cb40c18195033a 0x7b406181c1037a 0x96c158404b88aa)) (q (w 0x26417240d58d1e 0x1e40e081ed093e 0xa3a0c1c191033a 0x1f4422682af103e) (w 0x15a42ee83150bc2 0x6f40c1830d0bc6 0x21c04c80150012 0x60e0e081ed093e))) (q (q (w 0x6f422587d1086d 0x115424f80151042 0x6741c383a70726 0x560f681c10306) (w 0x17ac2ee81530bbd 0x62c06e81e902da 0x9ac1f88165030f 0xf60a2825f007a)) (q (w 0x16a026c04d05dd 0x2401780e7030e 0xbe061804504be 0x11422a81ff0079) (w 0xbc0a280c3009a 0x5402680450512 0xe4c22a83b3028a 0xea41d383c30466))))) (q (q (q (q (w 0x7040ca849f0306 0x30c04380990096 0x560ce838703da 0xe1c123816d05c9) (w 0x21c04c800900f2 0x6740e081ed002a 0x7b40e0849f0322 0xf63ac888c805f)) (q (w 0x19ec32b85590fd6 0xdf42ad404d8d4a 0x121427e888d0736 0x16e430823709aa) (w 0x16c32987f90cb1 0x157c01e82bc80b7 0x13402d865b0d02 0x105416482da807b))) (q (q (w 0x59622a887280b7 0x143c22585330fd1 0x1c8c026888d061a 0x1a8c35286570ab2) (w 0x4cc22a8158809b 0x7b40e0814702d2 0x152c44685da8267 0x16c29184850266)) (q (w 0x5941d580e5083a 0x6540de8015005e 0xf202dc19d0322 0x13402d844b061a) (w 0x3940ca81650756 0x6f40258015005e 0xf60c8819d00f2 0x12c01e80f10bd1)))) (q (q (q (w 0x223426184bc807b 0x1a04357855f10ce 0x13401e86a90cb6 0xbc0b283ab01ca) (w 0x1e40de804b002a 0x91c0c8819d032a 0x26400a83870012 0x560ce81c103da)) (q (w 0x59400a81330bb9 0x2640de8195033a 0x5b4100831e802b 0x52017c5dd0bc2) (w 0xb7200ac46108be 0xc94225403d85ce 0x1f9401e844a8097 0x10b414c87cc807b))) (q (q (w 0x213a026c1d90332 0x16e08c82470012 0x940a382410135 0x6c41b2879e8137) (w 0x12c4402413382e2 0x5960638159817e 0x72a0c1c35d01b1 0x126c22f81ef04f6)) (q (w 0x31c06180bf06ba 0x17b20c3c5d30baa 0x21cc0fa85e906ae 0x40c09781f30502) (w 0x47c3bc81c1020a 0x17ac2f7810d0d8a 0x175422f85e708b6 0xabc197411f8bca)))))))) (q (q (q (q (q (q (q (w 0x1f4415a80df0bda 0x7140e6802f0826 0x17bc2ec85e303e6 0x11842ef845b0bd6) (w 0x21c2b485dd00f2 0x11dc021811f04d6 0x36404a835d0132 0x1fbc3a7402f8baa)) (q (w 0x15a40178191002a 0x1e404c80870bba 0x17ac2f2837d01b2 0x177c22f85e708b6) (w 0x104a017c5d508c2 0x17742b485ed03a6 0x1b8403c8087002a 0x178208fc5d501b2))) (q (q (w 0xf44097c0df0692 0x1dbc28b852f0b0e 0x954164831903a6 0x14d20cdc5eb0bde) (w 0x178c3e882b5055e 0x5b426d41bd8bb2 0x17b411f81bd0bc2 0x36403c835d0336)) (q (w 0x4e42ee87e10ad2 0xe1c2ef802f023e 0x117c23085eb0bce 0x61c2f785d508b6) (w 0xbe2e985db0dc6 0xb2418f87d30f01 0x79c160411f862a 0x48414880590f42)))) (q (q (q (w 0x4cc0a3809b0852 0x1fec06c80910b52 0x27408f85f9100e 0x116c1c386070bfe) (w 0x182c1a4836708be 0xbc23085fb08aa 0x12ba08fc5f10bee 0x61e04488070efe)) (q (w 0x36438684b10ff5 0x56c0c7419b88c2 0x6842b181bd83e6 0x51c22581210e96) (w 0x20404280a70266 0x16240fb8187036e 0x1a407080db1076 0x17fc1b3811f0ad6))) (q (q (w 0x35c22a860b08b6 0xbc2f885f70336 0xacc03886048103 0x2442fc40858526) (w 0x8cc04d83610b52 0xa34147873d04be 0x15342c48351010a 0x17f407180e501be)) (q (w 0x17ec0cd80790102 0x115423086070c16 0x17dc22f860308b6 0x212a040c02f0be2) (w 0x21140c9808586c6 0xcd414783290132 0x46409c88228137 0x188438c806b0ea6))))) (q (q (q (q (w 0x9cc0ac80c90b62 0x9f419d86f30a72 0x26c06c80ad031a 0x32c2328329066a) (w 0xf3c146825f051e 0x36411e870a814f 0x1c644348614823f 0xca406c818d023e)) (q (w 0x64c4428084823f 0x29c08f8099108a 0x32c2328329079e 0x22144224085851e) (w 0x29e194811f0cfa 0x36436d81170e15 0x1e743ec88450c2a 0x1b6a053c329014e))) (q (q (w 0x89c0684121910e 0x4e437f88230e3e 0x48406485b100d6 0x1e74134884501b2) (w 0xa3c06584650652 0x78a068c335051a 0x1254023c04702f2 0x2014272801b090e)) (q (w 0x2b405f857d0676 0x26c38680d901c6 0x187c34b85c50c82 0x32c232832901a2) (w 0x29c146825f03ee 0x2114090409b810a 0x26c2ad854f0f3a 0x215a042c329010a)))) (q (q (q (w 0xca404c8845023a 0x1dd408c82a68137 0x1bfc03580f4814f 0x36419487210202) (w 0x11ac37b833c81a3 0x11dc20e82c904be 0x18409c82f50c26 0x3242d8806b00da)) (q (w 0x29c068845d0c2a 0x186c22b82af0c46 0x484056837706ea 0x1194194809b01b2) (w 0x4e43b040618566 0x36440280c100d6 0x70a036c329108a 0x4fc0f5818f0262))) (q (q (w 0x45c0b981710e32 0x29e194884501b2 0x2014036806b0dfd 0xca442280d9014e) (w 0x187c0388620814f 0x7040de40718a9e 0x30c0a3849f0e96 0x1c4060c70d0266)) (q (w 0xacc03080a70022 0xbc04080850526 0x302030c1f70196 0x8cc16c40718022) (w 0xd0403c84cf0c26 0x4f428786e10522 0x5ec3ae80c504e2 0x153c30f8621106a)))))) (q (q (q (q (q (w 0xbc14982b300e2 0x1c2042c3430102 0x1c8430a88230ea6 0x47c16988850132) (w 0x2040048085051e 0x47a042c343005e 0x21442280a70566 0x21601783290102)) (q (w 0x26c090845d1069 0x2040308351010a 0x1eca030c0cb005e 0x1c439082b30a92) (w 0x26c06f858b028e 0x11941948099108a 0x216017808100c2 0x2fc2558117107d))) (q (q (w 0x36406f858b0e1a 0xbc0408061010a 0x364194816480c3 0x45c04185b0810b) (w 0x1b2041c0df01b2 0x113c068808308a2 0x68a036c0850c4e 0x63c2278139020e)) (q (w 0x1d2c39082b30e3e 0x63431382910d82 0x1c340208763007e 0x36403680090022) (w 0x8bc1b883cc8023 0x1d14435406d8232 0x1bbc2264083875a 0x6fc0418625010b)))) (q (q (q (w 0x5cc2958615021a 0xdf4021827104d6 0x1884036861d08ee 0xca4422809500f2) (w 0x184c043856d0c36 0xe1c311861f0132 0x222c00b406d8136 0x64c12f82330eee)) (q (w 0xacc146828f110a 0x189c309844f00da 0x44422809900f2 0xb44027406d8652) (w 0x5fc390852b0566 0x30c0d8814700e2 0x211404d806d01be 0x18400880950132))) (q (q (w 0x4601783290102 0x115443980650d0d 0x14ac0df80e7017a 0x5fc3a5872108b6) (w 0x6c40a3849f00e2 0x26404a80110186 0xca40408845010e 0xbb436b404f805e)) (q (w 0x19422684491046 0x5cc390852b037e 0x26404a80410086 0xa32020c329108a) (w 0x19fc0208291052e 0x13c30d86170c26 0x20403c8099010e 0x1a12020c011005e))))) (q (q (q (q (w 0x1a4401875b0012 0x115c3e0404f81b2 0x2014030c1170e32 0x13c07380b7016a) (w 0x22a027c0d90652 0xc1c190832b0556 0x13a437983390586 0x294073829306da)) (q (w 0x2a405b818d0c2a 0x13c01086bf0eb6 0x2b4194861b0c2e 0x7ac0e1404f81b2) (w 0x39c08b817300d2 0x1c3405f80b9100a 0x20402080d9009e 0x46008802f0652))) (q (q (w 0xfe01f87210d09 0x464169805902e1 0x1b0c38e40418e42 0x19433186890d1a) (w 0x8cc411844d0af2 0x16408681bf051e 0x5bc0b9852b0902 0x39402084770086)) (q (w 0x2640438845007e 0xfe1948079012a 0x1063b180590319 0x1ac3ea81390cfd) (w 0x1bf441e858b0c2a 0x2b408b877f01e6 0x13e42088048087 0x20940a7826f0191)))) (q (q (q (w 0x10c027800b02e6 0x90c19480d904be 0x36412f8043009e 0x1ac402404f8652) (w 0xa3c02787e30dfe 0x3940be8059051a 0x36402080dd01c2 0x11da027c329007e)) (q (w 0x10c035825f0272 0x5c408c811701e6 0x38406e8041009e 0x4401f80d901ca) (w 0x46040802f0652 0x18ac05f823d1009 0x4401780810c22 0x44308870d01b2))) (q (q (w 0x16cc24f8610807f 0x20401f8095011e 0x1972020c011005e 0x10e18683190896) (w 0xeac1e8813503e1 0x10c3f581af09a2 0x7f416481b906a2 0x56c1be86530caa)) (q (w 0x7cc32f865908c2 0x7040df845508be 0x196c32b80410222 0x30c0a3845b0e42) (w 0x23c04385b30ae6 0x194401f8079012a 0x2040088611105a 0x540e44011805e))))))) (q (q (q (q (q (q (w 0xfe06380ec805f 0x1b92017c02f0389 0x22743e340418282 0x13e2e380108087) (w 0x42035c6930021 0x42c02f406d8daa 0x1c63b9801080bf 0x76a015c43b0055)) (q (w 0xd241894081817e 0xd3c1a6821e8107 0x15b40e986248117 0x29e09487908137) (w 0x189a054c1d30d91 0x1bfa05ec58b03ee 0xdec1c284170322 0x97405540c1881e))) (q (q (w 0x57c38187b8818b 0x8e01183b88193 0xf22068c41d1065 0x16a079c259080a) (w 0x40c079844510ea 0x188c027861c81e7 0x13e309861f0c2a 0x3cc37482d70f0a)) (q (w 0x107422a818b0be2 0x164149838708a6 0x11cc1158435044a 0xde41548107089e) (w 0x3ce0b0816308a2 0x40c12c87df0b29 0xa1400840f58212 0x164085c2bf0203)))) (q (q (q (w 0xd14042411d86f2 0x40c083811d086a 0x3cc07a844f0212 0x5840b1847306f2) (w 0x8c43d0804e820f 0x42c149841d0212 0x3d4083818b0dd2 0x114c239845501e6)) (q (w 0x1642278451070e 0x13e0b0816306f2 0x1154027817f0ba9 0x183a027c4550c1e) (w 0xd7c084823108aa 0x1661e0804f06b6 0x18fc1e4863b0019 0x18cc324864303ca))) (q (q (w 0x1562006c3ab0442 0x1a8c0ba882901ca 0x18ec19b84e1090a 0xf141d5801104ca) (w 0xd6402c800d0c6e 0x42402781030686 0x187a079c2c9089e 0x1852079c0f308aa)) (q (w 0xd6407980f588aa 0x115431140f3809e 0x3ce0798107889e 0x94c07985110429) (w 0x40c02c800d0c6e 0x113c1ad83430212 0x9fc228804f06b2 0xa942a9400d809e))))) (q (q (q (q (w 0x16620787a8809f 0x1c4c095801f058d 0xdb405880af09d2 0x156200fc2650f1e) (w 0x101c3d683ab0c76 0x95c279855681e7 0x1d0c2b080f30526 0x122437983dd0a72)) (q (w 0x157c1c382c9066e 0xf3c232828508b6 0x157a079c55504ca 0x15742e782c908b6) (w 0x152c416855501e6 0x7dc1a8854d0a9e 0x49c091839c81e7 0x187c1be861c8207))) (q (q (w 0x42e19186028213 0xe2208ec5010775 0x47e30e870d07e6 0x11e1a881f7008d) (w 0x1254023851f0d4d 0x99419e84e5090e 0x19ec39186a1015a 0xfc050812101b2)) (q (w 0x166408f801b022e 0x1a54072855901be 0x19a400885c10c7a 0x1794071857b105a) (w 0x166200dc6010c3a 0x1b4201fc6a703ee 0x2414540a18016 0x4160828764823f)))) (q (q (q (w 0x12aa091c45b0179 0x1a22093c08f012a 0x85c2f64129914a 0x17b2095c5870ad2) (w 0x1bcc1de85390e86 0xd442e783370bd2 0x179c2c3872504ca 0x12bc3e1413388ca)) (q (w 0x4642388247004a 0x53e0ae85f0827f 0x73404d80d10c41 0x14e4104827308d6) (w 0x217c2858503090e 0x51c30f858b106a 0x48c0ba87210276 0x25404380f902e2))) (q (q (w 0x67c1bd8011066a 0x3462328119070e 0xe1c06884190dfd 0xe0436d862281a3) (w 0x3460a7811901a2 0x344091c50d0bd5 0x21e40cc86fe81a3 0x1e243908025026e)) (q (w 0x44142824700b6 0x1ba41c984710232 0x566010887480b7 0x1bfc0aec1ad0e71) (w 0x1c84012813702e2 0xe4c0ac82470f12 0x48c08c84710dd2 0x44142814f01a2)))))) (q (q (q (w 0xa140ac813e81a3 0x15e409541378022 0x14ec2f487a900ea 0x179c09985cf0086) (w 0x1774164840f050a 0x1194392858706a2 0x1754034845f0087 0x44068840f026e)) (q (w 0xea43c4824680eb 0x88a095c011050a 0x21c3f0822700ee 0x4cc021853b074a) (w 0x1774164807508be 0x4dc2ea8011050a 0xcfa021c0d1081e 0x4dc2ea80430042))) (q (q (w 0x1752021c0d1081e 0x34420780430872 0x189443b816a80eb 0x14b410484eb02ea) (w 0x3042938533090e 0x2f4309856d0592 0x1dd42c68069039a 0x1b6c232840f070e)) (q (w 0x4640ac87751032 0x10c10d838700ea 0x174a021c0d1081e 0x1d602185f10952) (w 0x940a385c3048d 0xea012c3a902e6 0x1dc609076e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,9335174021313803460781),(8,78),(9,1026919682631073931),(10,1121499123834839191),(11,599228872333896224760591335446),(12,70729761208660938741301345),(13,126458937917542),(15,17780392065163277254860618160043958288),(16,1761465),(17,73450729886136926427529366),(18,571996610059586273063894040727),(20,3122240455364105195389349438561857214248787978),(21,1035928528602734689),(23,1121499123901980838),(25,2170458015767001613514229202255889),(29,614073271218714293566632853552),(30,9187568539678109270162),(31,1135033560404377661),(32,132502896615563),(33,1040432129706532955),(35,3568505813304937789164920678814227481449603078),(36,85837127803408787347546131),(37,1121530462735098040),(38,9187573047676252905653),(39,1657386792527716369),(44,9298280541962477576307),(45,73450766955281952189898927),(47,1026919682832433320),(48,56221802908623642280673415),(50,9150620989089882620001),(52,1515673),(53,36574175471422336863240214),(54,4169428084752198066198),(56,284758551601751306392154980378),(57,6899906541816393212058),(58,1040417285896904795),(64,8929192508411927126171),(65,571966081251154743316013768764),(66,75264192587205291147804856),(69,122407429003680743806222365),(70,102814740168732),(73,129204361732241),(77,136351925338169),(80,8929061901823173116039),(81,136905573728361),(82,1008926175781945437),(83,100617193595030),(84,4464621029226963402777),(94,138550948626493),(96,111834013960417611940257874),(98,70427898891316682393043092),(100,34155954870290006558785615),(104,1040417284219093083),(106,40213893525861085607136952157747953686),(116,80273610948643),(117,161630893957126),(118,12282183815),(119,168228769128466),(120,1080966727188471920),(121,43525941674080270886871056),(122,16980328538),(123,873796744135131270),(124,124804368777350),(125,14905419600110310195234),(126,15705358563),(127,103367400792108542871592982),(128,207),(129,1612345298024603689),(130,131953543487632),(131,2072690),(132,1053968769125081187),(133,1053968768856645731),(135,163830185680906),(138,8929264565456276480169),(142,15053083657681976754216),(143,1035930730847658123),(144,1058448729051619478),(145,1425522),(147,824244503850336284),(148,8486511163792654278743),(149,8523413693229692280998),(151,783712655214616667),(154,136904768463029),(155,1089998118584770735),(156,14429905074),(158,14698070155),(159,73148535500378296238399663),(161,9187523502580377649304),(169,34760011924706101771714630),(172,127008022913199),(173,12685009069),(174,8412548561960789434536),(182,1008923975953350745),(192,100617059377297),(193,100616992145546),(196,1089970077414260850),(209,1089973376486105234),(216,102816149790859),(217,1121515066753458342),(234,297135834677144667480610062360),(235,123314603015258981840576578),(240,968374534997622918),(244,1135030266030686301),(253,12550783082),(257,1089973376687325319),(268,2170472872558667260139255592779855),(276,599232500292500697545736077446),(290,14905419602859089215513),(292,1035942827086372998),(293,136128068501605072126751667825461067702290),(296,460559336876978131836009635919),(304,55497439296893703018447289698933293073),(310,8302021236950171861131),(314,1053962173398221003),(315,199027308986435),(321,6899870505321786163334),(333,436896997912944662),(335,7932942225992777425031),(342,824256600088952967),(349,119310837670039),(367,20771560755870332929125839613823615010),(372,12483534864),(384,100615448510550),(385,5111783787408652625982233968566452),(389,69521167673662056447795350),(392,1121524412534620262),(397,37783101309053563033591825),(398,968382784086392978),(399,34760196396652087829258262),(403,4169432588352093806640),(409,7158178969948368552070),(419,132503433502889),(421,1914121657766395974),(425,120409006760070),(430,100616992120970),(432,34760011924705551143452694),(441,75264635363083714307678375),(447,14942159955973048975366),(449,1117015867253014617),(450,16242229475),(451,16242262243),(452,1035908187906162790),(453,2454431560583041301546289728946210),(454,12765561280205473161227),(455,297140974714950986839901093940),(492,873801144329429145),(500,12765664862996902658067),(506,111829881547431942942285874),(508,35365102064323975211974666),(509,37783212016548399215509552),(510,1585320401323024401),(513,58639802162356030840946826),(563,7504776309786915115847247598993426),(564,1026919682631073959),(570,14351864145614343323654),(572,14647012050793696149510),(573,14315123789751604543522),(574,15089733908562725388294),(575,3514653),(576,132502896590993),(577,37783396497491139636985912),(578,3481969),(579,3547457),(580,37782916774058281973399612),(583,3547417),(584,19948530528354027813552134),(585,3350811),(586,3547421),(587,3689583026114675408906),(588,3219763),(589,95667310641286),(590,3350823),(591,102816082608267),(593,1089951383434608754),(598,19949194714727321077628934),(599,102816082608278),(604,3449209),(605,1053922586415644778),(606,100949254004974105169363023),(607,1252084810592174086),(608,15052993570294320398402),(612,3481935),(613,3514703),(615,3383639),(617,26599578134329822517215302),(619,3514711),(622,3416411),(625,3514715),(629,113643639274792352479641625),(630,12765664862997775466522),(632,3579064711052628934726),(635,118209715036298),(636,3383655),(638,3481959),(642,3416427),(643,32342381650910976496189482),(646,1990830),(649,3088753),(650,12765628834750780792858),(654,35063091988392191936053318),(656,3449203),(660,72846451628423431014703272),(664,102816082665617),(670,284758853980834210783664201807),(691,684627416971264024),(696,8412544060559849750675),(700,1117015867252736089),(704,34760196392146838866862102),(706,1117010367815549017),(710,124806851911818),(711,284758551601733291994249576486),(713,940910601334199779885021052988),(715,74959009283906837427200087),(722,4908912641489139218137072927146134),(724,100065357152390),(726,102264380407942),(727,4612208489316382900253),(728,981886983818403975),(729,927821796849270862),(731,2819502548305685706285523610517510),(732,873798944500670602),(733,981864992377716826),(734,1008886590141939808),(740,8634085150470546735193),(743,309519165923766794971811274812),(792,8929151952371149709393),(806,1925294),(807,1134987379708313724),(819,14698373270),(831,963872585040011353),(840,102266662387880),(845,846824135369770964982606528599),(846,75263602052675562338648203),(862,196819561537603),(870,34760011924706101771681818),(876,3481963),(877,129205167055014),(880,14429905050),(886,963850593868234838),(887,9187505493132019597506),(888,3514721),(889,3383643),(890,3579082731499056414794),(892,3449175),(895,1040432131183337622),(898,3416445),(899,1121530462063755417),(901,102814740168794),(902,12550586507),(903,8929233021562488823895),(907,27808651550416138681237526),(908,1053944579131490442),(909,2941271),(912,127005875364010),(913,8929260079443331440723),(914,138550143320125),(915,15503745190),(919,102816686727315),(921,129204428857483),(923,3416435),(927,132502896558225),(929,14020088512500852293692),(931,1261591),(933,11745444009),(934,1103514963975757970),(935,34760233285634986286137366),(936,8486470661088258113670),(939,14020088508102268911676),(942,13577366650333239574576),(945,96768768565387),(949,32342381650910976496230442),(951,13872496542762007986201),(954,129204361674891),(959,842269348794122374),(960,3579082731499056414746),(963,1585329197751697487),(969,11678228576),(971,103916131229862),(977,8929061902373466005673),(978,1228827),(979,14429831319),(981,1135002771730112627),(983,1612416770911297634),(987,12550783100),(989,12550783066),(990,6899906538517925412950),(991,1094477526137757862),(992,8929061901822569136274),(993,1089998115900416135),(994,136905573728345),(996,2435168399753973153798),(997,842273746773524627),(1002,3579078226249221644314),(1003,103367400792108542938767439),(1008,12282380441),(1011,114857103268174190911127612),(1014,12618090910408166268998),(1016,1139547609419407541),(1017,1121528813870399686),(1021,102816552280198),(1024,13208337187767973437478),(1030,9298194954321929101383),(1031,1062978720112394410),(1032,108208048433037489554079782),(1033,32342566145363964701524006),(1035,1099011911687364691),(1036,873799495061913738),(1044,13577312602188029493265),(1046,118210050842799),(1050,981886983818158173),(1051,7158165463547801387146),(1058,873798944769106058),(1064,12416573609),(1066,100616455241875),(1071,13355924648408021327914),(1080,1040432681274720431),(1082,1040449723772100783),(1085,188030850195478),(1089,7158178974896976429231),(1091,842273747377643670),(1092,8892294512816187367510),(1094,1657386792259280913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872089,get4 s1872089 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872089 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1de1d282bb0285 0xc1404183250bf9 0xf403b83a30622 0x16a40d881750076) (w 0xcd401080910112 0x16240fb83510732 0x94089811b0c06 0x103c22f838700ea)) (q (w 0xa142f885f501a2 0x9602185d30022 0x1bcc3f985390fcd 0x173c19b82330c0a) (w 0x942fc82c90e2e 0xe1c132807500f2 0xd440fb845f0c06 0x103c02185f10b12))) (q (q (w 0x180a012c01101a2 0x153422f83490066 0x17cc06f80dd0bfa 0x442f880338b4e) (w 0x4da01dc0250196 0x1b6c22d8043870e 0x1cfc2a740758232 0xa1c0eb80530c42)) (q (w 0x2cc24884930472 0x142426584e30a2a 0x1dac42f82c50596 0x1c6401887210276) (w 0x10c132805b06f6 0x16ac08c80110c3e 0x564309860d0c32 0x16e1c0805a80ef)))) (q (q (q (w 0x124411c807d05fd 0x138c19b833904ce 0x30402e852509ae 0x1f0c164858d01f2) (w 0x15b402d8623026e 0x1dc3ba881900d2 0x1d42d5860d0c26 0x4408c81590e4e)) (q (w 0x99c248405d8196 0x1bd43c0807b00fa 0x1bd203bc2c9063e 0xb2406f85e102da) (w 0x1b8400882650bba 0x19342f3850d0bd6 0x1742ea80b901b6 0x17840b6807680bb))) (q (q (w 0x4422d85eb01be 0x15a42d185d70196 0x1f62ee85d501b6 0x17601d805d0049) (w 0x1e4c03a80df0c2d 0x9401d805d0692 0x72c053815c804b 0x254030403b906e)) (q (w 0x17605a80b70b5a 0x36406e867f04a1 0x1b84309801101b6 0x17c402e80df0c2e) (w 0x35202ec0250c3a 0x5436d857900ca 0x5603c81910382 0x114234822d04e9))))) (q (q (q (q (w 0x7fc06981730e96 0x36400a845f03e6 0x37c039845b01b6 0x441428009028e) (w 0x16f200ac82d0172 0x99438b834901be 0x128c25d82370592 0x1e404780950602)) (q (w 0xc5403b40458022 0x117c02280d880c3 0x17400a80b908b6 0x4200ac335004a) (w 0xce02e80cb0066 0xd24030845b0d49 0x36c2bd80df0d12 0x54334863d0b82))) (q (q (w 0x32c02e8033105a 0x1bd200ac0250022 0x8e42db4033862a 0x2541b08389046a) (w 0x1a2400d8079011e 0x12423584230066 0x139437984950a72 0x15ec244833707c2)) (q (w 0x1c8c1ec835104ca 0xfc2cc86a50d42 0x18f434a85c10c7e 0x9400883350cd2) (w 0x116c232882d002a 0x1d1c38b403388be 0xf8418b838e807f 0x11b423582fd03a6)))) (q (q (q (w 0x121c38286f90412 0x98426684c5098e 0x7cc0ad8205034a 0x5cc0ba855f0382) (w 0x128c0a381b101ca 0x36403c808f012a 0xb2416286990b96 0x1194132803f0422)) (q (w 0x7dc1a8845b002a 0x1160088033046e 0x107435580a3073d 0x11ac3a1810d037e) (w 0x51c27e870502e6 0xbfc25d84d509a2 0x8dc03c808f012a 0x1aa416480d90022))) (q (q (w 0x117c22d804500bb 0x1160fb83510066 0x119c08181790411 0x13f429080f30092) (w 0x137c2408487092a 0x4ec0aa84e509c2 0x141c19b848901e2 0xdf40fb83510b9e)) (q (w 0x1022030c01104ca 0x2042032c16b0f5e 0x6d40dc8593021a 0x12cc0f987050f2e) (w 0x5d44448209032a 0x1b641e983dd00ca 0x20b4337837d09fa 0x11d411d881280cb)))))) (q (q (q (q (q (w 0x5ac23d8497021a 0x5d40bc80b1084a 0x1504104851508d6 0x7dc03284b509c2) (w 0xdf42da862d0cca 0x994019845b0cde 0x19ac1a8831b01e2 0x4422f8465105a)) (q (w 0x12d40bb820880e7 0xcc22d806500e6 0x3c43de826503ee 0x20b433583510636) (w 0x196008845f08ca 0x217c1e983e3092d 0xeac1ce84fb0a0a 0x65408681f3026a))) (q (q (w 0x20dc444802f0062 0x74439788830ce2 0x1940e681d3039e 0xdf41a8831b01e2) (w 0x184167801104ca 0x19942da845f0cd6 0x1ef422d866f0066 0xf642ba882d0c5e)) (q (w 0x186416862f0aaa 0x1961648265007d 0x1ce008857f0afa 0x1ce03983510ac9) (w 0x51c0b9834b09a9 0x36403c812705fe 0x166c2ce82c906fa 0x4411b8073008a)))) (q (q (q (w 0xcc22f845b002a 0x1842c8404581c6 0x20b400a80e5008a 0x7c150866c808b) (w 0x1843de80570902 0x18b42da866b0cc6 0x117c41680110b22 0x54232804503d2)) (q (w 0xa541c74061866a 0xa6c01585af034a 0x172c3878189003e 0xd8410882c50d1e) (w 0x940088265007e 0x17242c0401f83ee 0x25400f868b0d52 0x14c40c080e100f2))) (q (q (w 0x116c416805701b2 0x119402281e908be 0x18411b8335002a 0x17200fc0110066) (w 0x7a4019845f08b6 0xcd400a8465008a 0x1c3c10c402b80c2 0x1a3c324863107b2)) (q (w 0xac132803f0592 0x116c14281f7003e 0x54232804503d2 0xcc0308237066a) (w 0x1942ce401f8022 0x18411b801f0b36 0x4419a804503d2 0x117c22d801508ca))))) (q (q (q (q (w 0x49c156401f8066 0xa0a015c0c3011a 0xd82022c1cb022e 0x994180805d846e) (w 0x1e404a84bb0946 0x7bc0158351008a 0xcc00f80bf0186 0x54008845b08be)) (q (w 0xc7411b85f8803f 0x12bc08680270742 0x42c28a84e109fa 0x44303845f0c06) (w 0x16241a880250c02 0x1fec05f80ad002a 0xae06c845b003e 0x181c02e84f70bf1))) (q (q (w 0x117c301826508b6 0xd440158079023e 0x4400f86010b12 0x120a00fc015004a) (w 0x189404d841b083a 0x1340cc82c30b0a 0x8dc02f803f002e 0x211430983470082)) (q (w 0x1e404c808701ae 0x186c2f88011066a 0x13423140178c1e 0x185c10480e30136) (w 0x6142728019090e 0x2b43b1851502ea 0xd1c020805f01b2 0x4414283350012)))) (q (q (q (w 0xf3c05e861b0be2 0xdf41c5838e8013 0x6ac13c8157049a 0xe7c236846b05c2) (w 0x33406784bd0742 0x125426484fd0a72 0x145427284e10de6 0x184c3d28011046e)) (q (w 0x1c6408681170ea2 0x18342d5861d050a 0x5c00483cf0022 0x20d42c585f10c3a) (w 0x119400f80bd066a 0x3f40088265002a 0x185a004c025079e 0x153c37880e50f0e))) (q (q (w 0x18843ab831b0a86 0x20d42c580110012 0x119400f80bd066a 0x2c41bf4009802a) (w 0xf9c02381cf01f6 0x12402982090762 0x15b40bd8829009e 0x185c07280e30a9e)) (q (w 0x125424286f10f0e 0x15142a08543090e 0x183430c85ab0022 0x130421380fa802f) (w 0x82200cc3af0762 0x223428d8487048a 0x441bf847d0032 0x99c1c6401982f6))))))) (q (q (q (q (q (q (w 0x138c02480530032 0x26a00cc01108fe 0x82441481cd0146 0x5ec00c84b70a32) (w 0x394071854f0ada 0x183430c85ab0022 0x107423683e707ca 0x75200cc01708d6)) (q (w 0x8241d683b10352 0x39c0bd8829013a 0x18642d580110a9e 0xec416f83368057) (w 0x203c193825f075e 0x20dc399814b02ea 0x2a431281d90ae2 0x604348856d034a))) (q (q (w 0x1214015809301c2 0x13a427784870de6 0x185c3c382a109ea 0x11ac1ee83e70032) (w 0x1874008801708da 0x18342d585f1004a 0x20d42c5860f0c36 0x5423280bd066a)) (q (w 0x5e00f80090c3e 0xbe41d088170c45 0x13a426784f90fda 0x19fc0cb823706d6) (w 0x45c3a885ad0c26 0x185c348814b021a 0x120439f80e10302 0x4414280e50126)))) (q (q (q (w 0x8402540198c3a 0x16e40b3803a8057 0x5fc1ed85710296 0x54c1f5840b04be) (w 0x112c18686ef06ee 0x14a2019c4570f46 0x8dc01981d903ba 0x107c312802b0c26)) (q (w 0x4422b8623070a 0x186c2f880250c3a 0xcd400a88350c1e 0x5c31080090c3e) (w 0x2002015c41d003e 0x1c1c22486130756 0x14a2019c0690022 0x189420f86230332))) (q (q (w 0x72408681110066 0x183c30d861d0fc2 0x13e40438069083a 0x39c151836d09d2) (w 0x642a7802b0c2e 0x17c40128011083a 0x187c19a8015106a 0x7c00b86210012)) (q (w 0xae07185848033 0x38430b83fd0a9d 0x16c4124403381c6 0x2643708309081a) (w 0x5d4309830d0756 0x8243b78483087e 0x4414286250136 0x119405e88350be2))))) (q (q (q (q (w 0x1bc01e403b8ada 0x8404c81390616 0xcda01ec011050a 0xc3c18b82ff0496) (w 0x184c11b87d70592 0xcd422b8623007a 0x16ac2f8861d0022 0x15b4024803b0c32)) (q (w 0x1bcc37884b90066 0x14fc2438495099e 0x11ac2a285390a86 0x187c00b86210032) (w 0x162c01280110012 0x7c05e8335106a 0xbfa004c01508ca 0x125437c80cd013e))) (q (q (w 0x1b3419c84e509be 0xc2c2ee40158592 0x4414282c30592 0x5c3d28338802f) (w 0xa8c1b684e90de6 0x38c07085e10a96 0x1a404380230bd6 0x175401285d30022)) (q (w 0x5e004858706a2 0xb2401f826503f5 0x443d385dd046e 0x161c1a885d50bca) (w 0x48c06c80250012 0x2409140198012 0x4411b8014803f 0x1774010829e802b)))) (q (q (q (w 0x30c24d801f002a 0x15a400c80ad017e 0x161c3928351002e 0x942f285d308ca) (w 0x177200ac0090baa 0x4ba00bc5d30dc2 0xbdc03e80150012 0x175400a80b9002e)) (q (w 0x1a0435b80098012 0x56311846108aa 0x116c00a401788b2 0x15dc18c86828033) (w 0x7e17e82ff0592 0x68a012c0090c4d 0x106400a4033881e 0xf60ce80148077))) (q (q (w 0x1f0a023c40f0e99 0x103c3e04049881e 0x1363df80148097 0xc0a027c40f0d35) (w 0x103c2d2405d881e 0x196207811480c3 0x202037c40f0f45 0x103c1144073881e)) (q (w 0x1de207820280eb 0x52011c0230029 0x103c021401580b6 0x16e20780a08087) (w 0xb203ec40f027d 0x2c055812d01c2 0xb60dd806700c6 0xcc01680630189)))))) (q (q (q (q (q (w 0xb60ef87f1089a 0xc72019c08f10a9 0x25c00584af004e 0x17ec004860a8017) (w 0x19f400486ac804f 0x2422a864e80c7 0x2c06180678e16 0x7842d4400b817e)) (q (w 0x118422a80268103 0x2e00586e1004f 0x20e2f780090bbd 0x1852044c45508c2) (w 0x5c0838025804a 0x3d2048c019011b 0xa84278409388a6 0x27e0d384ac812f))) (q (q (w 0x1c82050c0af07d1 0x16ca051c6ff03d6 0x1c2c27684bb04ca 0x186a053c0ad017e) (w 0x115434f40a988c2 0x186c05486790012 0x4a055c2310153 0x2a402f40138152)) (q (w 0x216054808480bf 0x1832054c45f0c19 0xf642b740af8032 0x175c306820b062a) (w 0xf5c32040b18be6 0x1b64240813b0292 0xa8c26a86450aa2 0x2c426982f9012e)))) (q (q (q (w 0x18342eb882d0c5a 0x84c107820d0022 0x38c31a85f30422 0x128424c80ee8163) (w 0x105c09280eb0842 0x1cdc1d086bd0822 0xbe426a84d109fa 0x18b4058856f0632)) (q (w 0x83431e860d105a 0x84400280010426 0x2bc32585d70be6 0x2bc0548042800b) (w 0x14054c5f30bae 0x1af409280ea800b 0x4109820d0742 0x12741fb811c8003))) (q (q (w 0xe840008277024a 0x132427e86d9050e 0x83428e84110a46 0x8741088213041e) (w 0x4941fc4001815e 0x1af413b83d7082e 0x13f436c87370742 0x83c10684d509a2)) (q (w 0x84400186390426 0x362001c641015e 0x148c20b8191008a 0x111c1d5839b09fa) (w 0x21ec17c8079061a 0x117c000841d0006 0x2a4416863d0c5a 0x2bc1088213041a))))) (q (q (q (q (w 0x18342f9843b0bae 0x60808629000a 0xe2f480f10c41 0x17c408384510085) (w 0x5543e440058baa 0x99429e885f0142 0x187c084805300a2 0x394228858b0a9e)) (q (w 0x1b6419a802501be 0x1f5c26884dd09aa 0x14e000861d0022 0xdac15182e90149) (w 0x13a4029861706de 0x4419a87d7099e 0x117408440538c3a 0x153c39f810d0742))) (q (q (w 0x13f4274836f0546 0x187400884d5099e 0x45c1a940a18baa 0x17542f8873f01b2) (w 0x123425f80e6814b 0x7406c80070176 0x1e4052854f00a2 0x28417c82fd059a)) (q (w 0x187411b85ab0c2e 0xd4a028c0010022 0x17c4050c0d900b6 0x212052c5d50c2a) (w 0x101c0e6809b0572 0xf5413183dd0052 0x4340b9813b07ae 0x1b641cd83a10756)))) (q (q (q (w 0x187c084848f09fa 0xc422e84d909aa 0x29403c884505fa 0x183c30c85ab0be2) (w 0x1754008861d046e 0x3942a780df0b16 0x185402880e30ada 0x144c44640298002)) (q (w 0x189404d83ad0886 0x24c05e40318022 0x14628d84870412 0x1443ae80930c4d) (w 0xc00882a502f6 0x18542f8845d0c3e 0x5c420e837280a3 0x1741ef810507f6))) (q (q (w 0x73410380930c4e 0xc422e861f00a2 0x38c2a7817b054a 0x18742ea80df01ca) (w 0xa400186150022 0x39a018c5f100a6 0x15403f8057013a 0x364245848d0176)) (q (w 0x7401b8479000e 0x1b404b82cd00f2 0xc01886170192 0x8dc02986150052) (w 0x18742d585f10022 0x4f403a40078002 0x16c03081970102 0xa1404c81390042)))))))) (q (q (q (q (q (q (w 0xa62ea85f10022 0x1752015c02b0705 0x1a42018c5f10142 0x16402080ab0866) (w 0x9b4446862108a6 0x13e41d580470a1e 0x6fc1d0844d0896 0x8dc30785d5021a)) (q (w 0x16b406b80110c26 0x153c2f88095011e 0x1a74348403781ca 0x42407280370366) (w 0x16b433f845d0c2e 0xc40478095010e 0xac186861d0baa 0x17c40148613000e))) (q (q (w 0x16b40a081688063 0xde2ea85f1011e 0x1dc01b80330095 0x22c25340378be2) (w 0x2b401c810f007e 0xdc08680711026 0x342c5856d062e 0x8dc30c80df01c6)) (q (w 0x9940a882c9061a 0x722006c0010022 0x1f840ef8087005a 0x42400686170cfe) (w 0x1fc434884510c3e 0xac0188615004a 0xa43098007061a 0x1e046861d0be2)))) (q (q (q (w 0x1c00b80050049 0x1dd401985ac800b 0x46400280490086 0x162ea85f1000e) (w 0x21c443a803b0255 0x17c4088804310a2 0x232003c0050baa 0x17c400281dd00de)) (q (w 0x1ac001400d8baa 0xd1c04d86130b0a 0x72403c80870132 0x17542f880050222) (w 0x4c40b840038c4a 0x17c42ea80050222 0x19400a8006802f 0x17542f8800510ea))) (q (q (w 0x18740068002800b 0x224001c017000a 0x46436d8042800b 0xc00c8003000a) (w 0x8c03986e0800f 0xc04c800b0392 0x199c001400b800e 0x563868002801b)) (q (w 0x13fc26b80ff0f75 0x117c2f3837d0742 0x8dc001801500f2 0x1c2f2800b0bba) (w 0x20a00ac10d0022 0xd74006801788aa 0x1eda00ac003002a 0xbf4267852d09d6))))) (q (q (q (q (w 0x21c2b481d30632 0xbc0e485ed00f2 0x177411b8003002a 0x4400385e50016) (w 0x177c36c885e802b 0x54048402389aa 0x163c1648632802b 0x64401e84bb08c2)) (q (w 0x18bc31f845f021a 0x100c0e481c7001e 0x2c00380110e1a 0x3e00180150e5e) (w 0x961d0871b01fd 0x118411b837d0c66 0xe2441b84bb0032 0x1e439780110602))) (q (q (w 0x5422f810d012a 0xa6003800f0006 0x2034353837d0049 0x4414280090ce6) (w 0xbf43e2801e804b 0x8dc1d084ff09ae 0x9433d866106fa 0x18c0ad805f0372)) (q (w 0x1154230801903e6 0x4422f8029028e 0x1e400580070006 0x54088810d010e) (w 0x190a005c00f0382 0x6411b82c900e2 0xc041c4883708be 0x2c05680c30e16)))) (q (q (q (w 0x1cbc0038011021a 0x3c04a8003002a 0xdf43a786328017 0x117c2cb864308c2) (w 0x1cbc07b83010712 0x3c043809500f2 0x1c001804d005e 0x127c00581c50322)) (q (w 0x2e00a80030016 0x2fc061809500cd 0x1ec04f400f8006 0xfd4208801d006a) (w 0x1be4290885f05fe 0xdf427084df0db2 0x159c25d80a70592 0x30c142870b01d2))) (q (q (w 0x4411b8003017e 0x45c25740018002 0x1a422f80010006 0x600780030016) (w 0x3c000803d0089 0x5c00140018006 0x5622a8002801f 0xc0638001001d)) (q (w 0xc06380168003 0x9943ea8688801f 0x1a8433d85990036 0x4404a81210146) (w 0xc05c80c7015a 0x3e403e8388802f 0x2c0108011050a 0x7600180bf0186)))))) (q (q (q (q (w 0x5c051801b0251 0xc007801d012a 0x64000800b00d2 0x5433940018006) (w 0x31c00086610012 0x600580210006 0x1f2c376400f81da 0x3c001870d0efe)) (q (w 0x5600580210bba 0x23c0df833302e5 0x3c3178003002a 0x5600580210bba) (w 0x23c32780090b75 0xc06c845508c2 0xc00781470002 0x13c1be80228013))) (q (q (w 0x441428019001a 0x362f280150006 0x1dbc00c84550f55 0x1e417e84cf0a5a) (w 0x1c2f28237001a 0x540e680110632 0x2c03485690276 0x24001814d0bce)) (q (w 0x7740ec8012800f 0xc0a280070bda 0x40c180090016 0x5cc00240018012) (w 0x6fc44340018002 0x14001800b0002 0x3004e 0x0)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h31 h32 h55 h59 h61 h79 h80 h95 h96 h111 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1872089 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1536,Z2898,(R Z4044 u27 27)⟩,⟨(R u79 Z539 79),(R u98 Z1943 98),Z3328,Z4130⟩,⟨(R u82 Z903 82),Z2200,Z3800,(R u82 Z903 82)⟩,⟨Z1214,Z2525,Z3938,Z1214⟩⟩,⟨⟨(R u65 Z118 65),(R u98 Z1730 98),Z2969,(R Z4061 u29 29)⟩,⟨(R Z588 u16 16),Z2019,Z3500,Z4153⟩,⟨Z967,Z2253,Z3837,Z967⟩,⟨Z1285,(R (R Z2620 u55 55) u59 59),Z3960,Z1285⟩⟩,⟨⟨(R u65 Z238 65),Z1789,(R (R Z3094 u59 59) u64 64),Z4093⟩,⟨(R u79 Z657 79),Z2063,Z3641,(R u79 Z657 79)⟩,⟨Z1052,(R Z2324 u111 111),Z3877,Z1052⟩,⟨Z1381,Z2681,Z4005,Z1381⟩⟩,⟨⟨(R u65 Z437 65),Z1854,(R u127 (R u125 Z3166 125) 127),Z4114⟩,⟨(R u80 (R u79 Z808 79) 80),(R u34 Z2137 34),Z3738,(R u80 (R u79 Z808 79) 80)⟩,⟨(R u82 Z1113 82),Z2374,Z3916,(R u82 Z1113 82)⟩,⟨Z1436,Z2761,(R Z4025 u23 23),Z1436⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R Z2907 u119 119) u128 128),(R Z4048 u27 27)⟩,⟨(R u79 Z545 79),Z1985,Z3341,Z4135⟩,⟨(R u82 Z912 82),(R (R Z2221 u111 111) u123 123),Z3808,(R u82 Z912 82)⟩,⟨Z1227,(R u34 (R u18 Z2551 18) 34),(R Z3944 u27 27),Z1227⟩⟩,⟨⟨Z146,(R u98 Z1737 98),Z2989,Z4079⟩,⟨(R u80 Z610 80),Z2039,Z3553,Z4159⟩,⟨(R u82 Z997 82),Z2258,Z3848,(R u82 Z997 82)⟩,⟨(R u18 Z1303 18),(R (R Z2646 u119 119) u123 123),(R Z3984 u27 27),(R u18 Z1303 18)⟩⟩,⟨⟨Z261,Z1795,(R (R Z3119 u123 123) u128 128),Z4098⟩,⟨Z669,Z2076,Z3684,Z669⟩,⟨Z1064,Z2332,Z3899,Z1064⟩,⟨(R (R Z1392 u95 95) u123 123),Z2696,Z4010,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z447 65),Z1881,(R (R Z3199 u61 61) u64 64),Z4118⟩,⟨Z830,(R u98 Z2152 98),Z3758,Z830⟩,⟨(R (R Z1176 u71 71) u95 95),(R (R Z2456 u47 47) u64 64),(R Z3922 u23 23),(R (R Z1176 u71 71) u95 95)⟩,⟨(R u125 Z1483 125),Z2781,(R Z4030 u23 23),(R u125 Z1483 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 (R u1 Z1668 1) 34),(R (R Z2933 u59 59) u61 61),(R Z4053 u29 29)⟩,⟨(R u79 Z551 79),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3445,Z4139⟩,⟨Z948,Z2228,Z3827,Z948⟩,⟨Z1235,(R u98 (R u82 Z2577 82) 98),Z3950,Z1235⟩⟩,⟨⟨Z194,(R u98 (R Z1745 u66 66) 98),Z3004,Z4083⟩,⟨Z627,Z2043,Z3613,Z4163⟩,⟨(R u82 Z1007 82),Z2271,Z3860,(R u82 Z1007 82)⟩,⟨(R u82 Z1322 82),Z2654,Z3992,(R u82 Z1322 82)⟩⟩,⟨⟨(R u7 Z304 7),(R u98 Z1827 98),(R u127 (R u125 Z3152 125) 127),Z4103⟩,⟨(R u80 Z701 80),Z2094,Z3718,(R u80 Z701 80)⟩,⟨Z1076,Z2339,Z3904,Z1076⟩,⟨(R u32 Z1411 32),Z2706,Z4016,(R u32 Z1411 32)⟩⟩,⟨⟨Z460,Z1893,(R u125 Z3209 125),Z4122⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2160 98),Z3762,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2461 u16 16) u64 64),Z3927,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R u125 Z1493 125),Z2800,(R (R Z4034 u27 27) u29 29),(R u125 Z1493 125)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 (R u65 Z1694 65) 98),(R u125 Z2956 125),(R Z4057 u29 29)⟩,⟨(R u79 Z557 79),Z2015,Z3488,Z4147⟩,⟨Z961,Z2233,Z3831,Z961⟩,⟨Z1265,Z2594,Z3955,Z1265⟩⟩,⟨⟨(R u1 Z211 1),Z1764,Z3017,Z4087⟩,⟨(R u79 Z647 79),Z2051,Z3619,Z4167⟩,⟨(R u82 Z1012 82),(R (R Z2299 u47 47) u61 61),Z3873,(R u82 Z1012 82)⟩,⟨(R u82 Z1332 82),Z2665,Z3997,(R u82 Z1332 82)⟩⟩,⟨⟨(R u80 Z399 80),(R u98 Z1837 98),(R u127 (R u125 Z3162 125) 127),Z4109⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),Z2112,Z3724,(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111)⟩,⟨(R u82 Z1103 82),Z2358,Z3912,(R u82 Z1103 82)⟩,⟨Z1424,(R u125 Z2744 125),(R Z4021 u23 23),Z1424⟩⟩,⟨⟨Z512,(R u34 Z1924 34),Z3321,Z4126⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2191 u47 47) u59 59),Z3784,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u32 Z1199 32),(R (R Z2482 u111 111) u128 128),Z3931,(R u32 Z1199 32)⟩,⟨Z1519,(R (R Z2880 u55 55) u64 64),(R Z4039 u27 27),Z1519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1546,Z2901,(R Z4045 u27 27)⟩,⟨Z541,Z1955,Z3333,Z4131⟩,⟨(R u82 Z906 82),Z2205,Z3801,(R u82 Z906 82)⟩,⟨Z1215,Z2537,Z3939,Z1215⟩⟩,⟨⟨(R u65 Z128 65),(R u98 Z1732 98),Z2971,(R Z4062 u29 29)⟩,⟨(R Z590 u16 16),Z2020,Z3506,Z4154⟩,⟨(R u18 Z972 18),Z2254,Z3839,(R u18 Z972 18)⟩,⟨Z1286,Z2630,(R Z3981 u23 23),Z1286⟩⟩,⟨⟨(R u65 Z239 65),Z1790,(R (R Z3096 u59 59) u64 64),Z4094⟩,⟨(R u79 Z658 79),Z2064,Z3680,(R u79 Z658 79)⟩,⟨Z1053,Z2329,Z3878,Z1053⟩,⟨(R Z1388 u95 95),Z2682,Z4006,(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z440 65),Z1855,(R u125 Z3175 125),Z4115⟩,⟨(R u80 (R u79 Z810 79) 80),(R u98 Z2145 98),Z3739,(R u80 (R u79 Z810 79) 80)⟩,⟨(R u82 Z1115 82),Z2375,Z3917,(R u82 Z1115 82)⟩,⟨(R Z1441 u96 96),Z2762,(R Z4027 u23 23),(R Z1441 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1659,(R (R Z2909 u119 119) u128 128),(R Z4049 u27 27)⟩,⟨Z546,(R (R Z2005 u111 111) u119 119),Z3385,Z4136⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2222 u111 111) u123 123),Z3809,(R u82 (R Z916 u66 66) 82)⟩,⟨(R Z1232 u96 96),(R u34 (R u18 Z2557 18) 34),(R Z3945 u29 29),(R Z1232 u96 96)⟩⟩,⟨⟨Z159,(R u98 Z1739 98),Z2992,Z4080⟩,⟨Z615,Z2040,Z3555,Z4160⟩,⟨(R u82 Z998 82),Z2259,Z3854,(R u82 Z998 82)⟩,⟨(R u18 Z1308 18),Z2647,(R Z3985 u29 29),(R u18 Z1308 18)⟩⟩,⟨⟨Z276,Z1796,(R (R Z3120 u123 123) u128 128),Z4099⟩,⟨Z671,Z2077,Z3686,Z671⟩,⟨Z1065,Z2333,(R Z3900 u23 23),Z1065⟩,⟨(R (R Z1393 u95 95) u123 123),Z2697,Z4011,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z449 65),Z1882,(R (R Z3200 u61 61) u64 64),Z4119⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2154 98),Z3759,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z3923 u27 27),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1490,Z2782,(R Z4031 u23 23),Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 (R u1 Z1669 1) 34),(R (R Z2934 u59 59) u61 61),(R Z4054 u29 29)⟩,⟨Z554,Z2011,Z3449,Z4140⟩,⟨Z950,Z2229,Z3828,Z950⟩,⟨(R (R Z1256 u27 27) u29 29),(R u98 (R u82 Z2583 82) 98),Z3951,(R (R Z1256 u27 27) u29 29)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1746,Z3007,Z4084⟩,⟨(R (R Z639 u15 15) u29 29),Z2045,Z3615,Z4164⟩,⟨(R u82 Z1009 82),Z2275,Z3861,(R u82 Z1009 82)⟩,⟨(R u82 Z1323 82),Z2655,Z3994,(R u82 Z1323 82)⟩⟩,⟨⟨(R u7 Z307 7),(R u98 Z1828 98),(R u127 (R u125 Z3153 125) 127),Z4104⟩,⟨(R u80 Z711 80),Z2102,Z3719,(R u80 Z711 80)⟩,⟨(R u18 Z1081 18),Z2345,Z3905,(R u18 Z1081 18)⟩,⟨(R u32 Z1413 32),(R (R Z2721 u55 55) u61 61),(R (R Z4017 u23 23) u27 27),(R u32 Z1413 32)⟩⟩,⟨⟨Z471,Z1894,(R Z3229 u128 128),Z4123⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2163 98),Z3763,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u80 Z2474 80),Z3928,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R Z1494 u95 95),Z2804,(R Z4036 u27 27),(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨Z88,(R u98 (R u65 Z1695 65) 98),(R Z2962 u123 123),(R Z4058 u29 29)⟩,⟨Z562,Z2016,Z3489,Z4148⟩,⟨Z962,Z2242,Z3832,Z962⟩,⟨Z1273,(R (R Z2615 u55 55) u59 59),Z3956,Z1273⟩⟩,⟨⟨(R u65 Z225 65),Z1765,Z3071,Z4090⟩,⟨(R u79 Z648 79),Z2054,Z3620,(R u79 Z648 79)⟩,⟨Z1023,(R (R Z2300 u47 47) u61 61),Z3874,Z1023⟩,⟨Z1369,Z2673,Z3998,Z1369⟩⟩,⟨⟨(R Z402 u71 71),(R u98 Z1839 98),(R u127 (R u125 Z3163 125) 127),Z4111⟩,⟨(R u80 (R u79 Z804 79) 80),Z2114,Z3733,(R u80 (R u79 Z804 79) 80)⟩,⟨(R u82 Z1107 82),Z2367,Z3913,(R u82 Z1107 82)⟩,⟨Z1428,(R Z2749 u119 119),(R Z4022 u23 23),Z1428⟩⟩,⟨⟨Z516,(R u98 Z1932 98),Z3323,Z4127⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2193 u47 47) u59 59),Z3786,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u32 Z1202 32),Z2488,Z3934,(R u32 Z1202 32)⟩,⟨Z1520,(R (R Z2883 u55 55) u64 64),(R Z4040 u27 27),Z1520⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1552 u96 96),Z2904,(R Z4046 u27 27)⟩,⟨(R u79 Z543 79),Z1958,Z3335,Z4132⟩,⟨(R u82 Z907 82),(R (R Z2217 u111 111) u123 123),Z3803,(R u82 Z907 82)⟩,⟨Z1218,Z2538,Z3942,Z1218⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1735 98),Z2972,(R Z4063 u29 29)⟩,⟨(R u80 Z597 80),Z2021,Z3517,Z4155⟩,⟨(R u18 Z974 18),Z2255,Z3840,(R u18 Z974 18)⟩,⟨Z1288,(R (R Z2641 u119 119) u123 123),(R Z3982 u23 23),Z1288⟩⟩,⟨⟨(R Z244 u71 71),Z1791,Z3112,Z4095⟩,⟨(R u79 Z659 79),Z2065,Z3682,(R u79 Z659 79)⟩,⟨Z1057,Z2330,Z3879,Z1057⟩,⟨(R (R Z1389 u95 95) u123 123),Z2690,Z4007,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z443 65),Z1866,Z3177,Z4116⟩,⟨(R u80 (R u79 Z812 79) 80),(R u98 Z2148 98),Z3741,(R u80 (R u79 Z812 79) 80)⟩,⟨Z1126,Z2380,Z3918,Z1126⟩,⟨(R Z1446 u96 96),Z2767,(R Z4028 u23 23),(R Z1446 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2910 u119 119) u128 128),(R Z4051 u29 29)⟩,⟨Z548,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3427,Z4137⟩,⟨Z917,Z2223,Z3823,Z917⟩,⟨(R Z1233 u96 96),(R u34 (R u18 Z2560 18) 34),Z3948,(R Z1233 u96 96)⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1740 98),Z2995,Z4081⟩,⟨Z618,Z2041,Z3559,Z4161⟩,⟨(R u82 Z999 82),Z2261,Z3858,(R u82 Z999 82)⟩,⟨(R u82 Z1316 82),Z2652,(R Z3986 u29 29),(R u82 Z1316 82)⟩⟩,⟨⟨Z281,(R u34 Z1811 34),(R (R Z3122 u123 123) u128 128),Z4100⟩,⟨(R Z694 u16 16),Z2080,Z3688,(R Z694 u16 16)⟩,⟨Z1069,Z2336,(R Z3901 u27 27),Z1069⟩,⟨Z1394,Z2699,Z4012,Z1394⟩⟩,⟨⟨(R u65 Z450 65),Z1887,(R (R Z3201 u61 61) u64 64),Z4120⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2157 98),Z3760,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1178 u71 71) u119 119),(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z3924 u29 29),(R (R Z1178 u71 71) u119 119)⟩,⟨(R u125 Z1491 125),Z2793,(R Z4032 u23 23),(R u125 Z1491 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 (R u65 Z1689 65) 98),(R (R Z2935 u59 59) u61 61),(R Z4055 u29 29)⟩,⟨(R u79 Z555 79),Z2013,Z3456,Z4141⟩,⟨Z952,Z2230,Z3829,Z952⟩,⟨Z1262,(R u98 (R u82 Z2586 82) 98),Z3952,Z1262⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1751,Z3015,Z4085⟩,⟨(R u79 Z645 79),Z2046,Z3617,Z4165⟩,⟨(R u82 Z1010 82),Z2276,Z3866,(R u82 Z1010 82)⟩,⟨(R u82 Z1325 82),Z2656,Z3995,(R u82 Z1325 82)⟩⟩,⟨⟨(R (R (R u7 Z321 7) u15 15) u23 23),(R u98 Z1829 98),(R u127 (R u125 Z3154 125) 127),Z4107⟩,⟨Z722,Z2106,Z3721,Z722⟩,⟨(R u18 Z1083 18),Z2356,Z3907,(R u18 Z1083 18)⟩,⟨(R Z1418 u27 27),(R (R Z2722 u55 55) u61 61),(R (R Z4018 u23 23) u29 29),(R Z1418 u27 27)⟩⟩,⟨⟨Z472,Z1899,Z3317,Z4124⟩,⟨(R u82 (R u65 Z862 65) 82),Z2166,Z3764,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1182,(R u80 Z2476 80),Z3929,Z1182⟩,⟨Z1500,Z2805,(R Z4037 u27 27),Z1500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u34 Z1714 34),Z2965,(R Z4059 u29 29)⟩,⟨Z565,Z2017,Z3495,Z4150⟩,⟨Z963,Z2250,Z3833,Z963⟩,⟨Z1274,(R (R Z2616 u55 55) u59 59),Z3958,Z1274⟩⟩,⟨⟨(R u65 Z227 65),Z1777,(R (R Z3092 u59 59) u64 64),Z4091⟩,⟨Z652,Z2059,Z3632,Z652⟩,⟨(R (R Z1044 u23 23) u29 29),(R (R Z2302 u47 47) u61 61),Z3875,(R (R Z1044 u23 23) u29 29)⟩,⟨Z1370,Z2678,Z4000,Z1370⟩⟩,⟨⟨Z406,(R u98 Z1841 98),(R u127 (R u125 Z3164 125) 127),Z4112⟩,⟨(R u80 (R u79 Z805 79) 80),Z2115,Z3735,(R u80 (R u79 Z805 79) 80)⟩,⟨(R u82 Z1108 82),Z2368,Z3914,(R u82 Z1108 82)⟩,⟨Z1429,Z2753,(R Z4023 u23 23),Z1429⟩⟩,⟨⟨Z521,(R u98 Z1936 98),Z3325,Z4128⟩,⟨(R u82 Z901 82),(R (R Z2195 u47 47) u59 59),Z3789,(R u82 Z901 82)⟩,⟨Z1211,Z2499,Z3935,Z1211⟩,⟨Z1532,(R (R Z2884 u55 55) u64 64),(R Z4041 u27 27),Z1532⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 (R u31 Z1607 31) 32),(R (R Z2906 u119 119) u128 128),(R Z4047 u27 27)⟩,⟨(R u79 Z544 79),(R (R Z1979 u47 47) u55 55),Z3339,Z4134⟩,⟨(R u82 Z910 82),(R (R Z2219 u111 111) u123 123),Z3806,(R u82 Z910 82)⟩,⟨Z1224,Z2539,(R Z3943 u23 23),Z1224⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1736 98),Z2984,(R Z4064 u29 29)⟩,⟨(R u80 Z598 80),Z2031,Z3524,Z4157⟩,⟨(R u18 Z985 18),Z2257,Z3841,(R u18 Z985 18)⟩,⟨(R u18 Z1297 18),(R (R Z2642 u119 119) u123 123),(R Z3983 u27 27),(R u18 Z1297 18)⟩⟩,⟨⟨Z249,Z1794,(R (R Z3118 u123 123) u128 128),Z4096⟩,⟨(R u79 Z660 79),Z2074,Z3683,(R u79 Z660 79)⟩,⟨Z1063,Z2331,Z3881,Z1063⟩,⟨(R (R Z1390 u95 95) u123 123),Z2691,Z4008,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z446 65),Z1867,(R (R Z3198 u61 61) u64 64),Z4117⟩,⟨(R (R u80 Z829 80) u96 96),(R u98 Z2151 98),Z3756,(R (R u80 Z829 80) u96 96)⟩,⟨Z1156,Z2435,Z3921,Z1156⟩,⟨(R u125 Z1480 125),Z2768,(R Z4029 u23 23),(R u125 Z1480 125)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u34 (R u1 Z1666 1) 34),Z2912,(R Z4052 u29 29)⟩,⟨(R u79 Z550 79),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3439,Z4138⟩,⟨(R (R Z938 u23 23) u27 27),Z2227,Z3826,(R (R Z938 u23 23) u27 27)⟩,⟨(R Z1234 u96 96),(R u34 (R u18 Z2561 18) 34),Z3949,(R Z1234 u96 96)⟩⟩,⟨⟨(R Z191 u66 66),(R u98 Z1742 98),Z3003,Z4082⟩,⟨Z625,Z2042,Z3582,Z4162⟩,⟨(R u82 Z1000 82),Z2266,Z3859,(R u82 Z1000 82)⟩,⟨(R u82 Z1319 82),Z2653,Z3990,(R u82 Z1319 82)⟩⟩,⟨⟨(R Z299 u66 66),(R u98 Z1826 98),(R u127 (R u125 Z3151 125) 127),Z4102⟩,⟨(R Z695 u16 16),Z2083,Z3716,(R Z695 u16 16)⟩,⟨Z1074,Z2338,(R Z3902 u29 29),Z1074⟩,⟨(R u32 Z1406 32),Z2700,Z4014,(R u32 Z1406 32)⟩⟩,⟨⟨(R u65 Z452 65),Z1892,(R u125 Z3208 125),Z4121⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2158 98),Z3761,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3926,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R u125 Z1492 125),Z2794,(R Z4033 u23 23),(R u125 Z1492 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 (R u65 Z1692 65) 98),(R (R Z2938 u59 59) u61 61),(R Z4056 u29 29)⟩,⟨(R u79 Z556 79),Z2014,Z3458,Z4143⟩,⟨Z960,Z2232,Z3830,Z960⟩,⟨Z1264,(R u98 (R u82 Z2587 82) 98),Z3954,Z1264⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1763,Z3016,Z4086⟩,⟨(R u79 Z646 79),Z2047,Z3618,Z4166⟩,⟨(R u82 Z1011 82),(R (R Z2297 u47 47) u61 61),Z3868,(R u82 Z1011 82)⟩,⟨(R u82 Z1329 82),Z2664,Z3996,(R u82 Z1329 82)⟩⟩,⟨⟨Z353,(R u98 Z1836 98),(R u127 (R u125 Z3161 125) 127),Z4108⟩,⟨(R u80 (R u79 Z751 79) 80),Z2111,Z3722,(R u80 (R u79 Z751 79) 80)⟩,⟨(R u18 Z1095 18),Z2357,Z3908,(R u18 Z1095 18)⟩,⟨Z1423,(R (R Z2726 u55 55) u61 61),(R Z4020 u23 23),Z1423⟩⟩,⟨⟨(R Z510 u66 66),Z1903,Z3318,Z4125⟩,⟨(R u82 (R u65 Z864 65) 82),Z2170,Z3774,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u32 Z1196 32),(R u80 Z2479 80),Z3930,(R u32 Z1196 32)⟩,⟨(R u32 Z1516 32),Z2871,(R Z4038 u27 27),(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u34 (R Z1729 u2 2) 34),Z2966,(R Z4060 u29 29)⟩,⟨Z569,Z2018,Z3496,Z4152⟩,⟨Z966,Z2252,Z3835,Z966⟩,⟨Z1277,(R (R Z2619 u55 55) u59 59),Z3959,Z1277⟩⟩,⟨⟨(R u65 Z237 65),Z1778,(R (R Z3093 u59 59) u64 64),Z4092⟩,⟨(R u79 Z656 79),Z2060,Z3639,(R u79 Z656 79)⟩,⟨Z1051,Z2311,Z3876,Z1051⟩,⟨Z1375,Z2679,Z4004,Z1375⟩⟩,⟨⟨(R u1 Z424 1),Z1852,(R u127 (R u125 Z3165 125) 127),Z4113⟩,⟨(R u80 (R u79 Z807 79) 80),(R u34 Z2125 34),Z3737,(R u80 (R u79 Z807 79) 80)⟩,⟨(R u82 Z1109 82),Z2369,Z3915,(R u82 Z1109 82)⟩,⟨Z1430,Z2755,(R Z4024 u23 23),Z1430⟩⟩,⟨⟨(R (R Z533 u15 15) u27 27),(R u98 Z1937 98),Z3327,Z4129⟩,⟨(R u82 Z902 82),(R (R Z2196 u47 47) u59 59),Z3791,(R u82 Z902 82)⟩,⟨Z1212,Z2511,Z3937,Z1212⟩,⟨Z1534,Z2897,(R Z4043 u27 27),Z1534⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
