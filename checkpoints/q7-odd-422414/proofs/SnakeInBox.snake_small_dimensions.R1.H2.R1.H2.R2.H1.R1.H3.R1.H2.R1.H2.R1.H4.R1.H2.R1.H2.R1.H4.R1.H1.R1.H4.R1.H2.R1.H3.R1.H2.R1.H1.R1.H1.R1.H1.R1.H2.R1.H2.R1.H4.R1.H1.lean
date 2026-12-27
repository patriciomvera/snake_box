import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2521109 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 4362592303) (lf 1056831) (lf 141838208024582)) (node (lf 12550627475) (lf 1695823) (lf 3440993) (lf 12550627475)) (node (lf 102816082665643) (lf 15034163412) (lf 138548935098396) (lf 102816082665643)) (node (lf 102266662445202) (lf 876643) (lf 102266662445202) (lf 102266662445202))) (node (node (lf 1269899) (lf 178126521466952) (lf 3490065) (lf 1269899)) (node (lf 1319063) (lf 62127843434513) (lf 3539307) (lf 1319063)) (node (lf 15906218155) (lf 53332555817037) (lf 131954281152576) (lf 15906218155)) (node (lf 101167016493206) (lf 15839617226) (lf 101167016493206) (lf 101167016493206))) (node (node (lf 1695879) (lf 14027399367) (lf 3440955) (lf 1695879)) (node (lf 12953329809) (lf 8855446076609906966672) (lf 3187075) (lf 12953329809)) (node (lf 35737416622125) (lf 139103053766861) (lf 1835104) (lf 35737416622125)) (node (lf 846779546229620890) (lf 1080994218401956012) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 116560313360530) (lf 120410416439435) (lf 3457359) (lf 116560313360530)) (node (lf 11342766215) (lf 14832804051) (lf 105562780467216) (lf 11342766215)) (node (lf 106114751783057) (lf 6376087631) (lf 106114751783057) (lf 106114751783057)) (node (lf 106115557187765) (lf 203417436438578) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 9799024774) (lf 96716463925156082222497824) (lf 8658067553) (lf 9799024774)) (node (lf 14698373275) (lf 1504253957890457670) (lf 3539297) (lf 14698373275)) (node (lf 129205167055019) (lf 12765570287955625001034) (lf 1425454) (lf 129205167055019)) (node (lf 4094107701) (lf 196819158614054) (lf 4094107701) (lf 4094107701))) (node (node (lf 13624369291) (lf 14228750536) (lf 3227941) (lf 13624369291)) (node (lf 4362346525) (lf 132505178595533) (lf 3408241) (lf 4362346525)) (node (lf 15906349229) (lf 51133398229021) (lf 123159127523406) (lf 15906349229)) (node (lf 12953526453) (lf 1941613) (lf 12953526453) (lf 12953526453))) (node (node (lf 14027071633) (lf 15638077641) (lf 3162431) (lf 14027071633)) (node (lf 123708011454621) (lf 745555) (lf 3416479) (lf 123708011454621)) (node (lf 62126769446959) (lf 139103322218653) (lf 138554169589866) (lf 62126769446959)) (node (lf 102816283967642) (lf 13577380161132188991568) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 1237127) (lf 1053955576194228362) (lf 3408215) (lf 1237127)) (node (lf 3825606697) (lf 16443482325) (lf 128652524994576) (lf 3825606697)) (node (lf 132504104607917) (lf 106390194929471084095537232) (lf 132504104607917) (lf 132504104607917)) (node (lf 139100906021045) (lf 16913440948) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 1368199) (lf 106115557171361) (lf 8657838145) (lf 1368199)) (node (lf 33537051025421) (lf 1712209) (lf 3506535) (lf 33537051025421)) (node (lf 1053944578930204810) (lf 121510733373595) (lf 128655343566906) (lf 1053944578930204810)) (node (lf 16443154611) (lf 1621357445551554600) (lf 16443154611) (lf 16443154611))) (node (node (lf 1187979) (lf 113812943986823) (lf 3359023) (lf 1187979)) (node (lf 53330676293661) (lf 123709085573265) (lf 3359091) (lf 53330676293661)) (node (lf 1360121175547961382) (lf 68725987057741) (lf 138552290541646) (lf 1360121175547961382)) (node (lf 33539064487979) (lf 13429788193594314162220) (lf 33539064487979) (lf 33539064487979))) (node (node (lf 12013723795) (lf 50033081294923) (lf 3547567) (lf 12013723795)) (node (lf 1417385) (lf 119860996235410) (lf 3408255) (lf 1417385)) (node (lf 35737416572945) (lf 9298167940976811344028) (lf 35737416572945) (lf 35737416572945)) (node (lf 35738222026781) (lf 132506990739664) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 32437539397651) (lf 7315529805) (lf 3391835) (lf 32437539397651)) (node (lf 15637815465) (lf 1540282755513466902) (lf 102265050841116) (lf 15637815465)) (node (lf 7084346957107568115856) (lf 106390194929471083827036192) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 139101174472885) (lf 14020102025498824769596) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 109960827576454) (lf 106115490054320) (lf 3482023) (lf 109960827576454)) (node (lf 6936696433977169445004) (lf 62127843434569) (lf 3391851) (lf 6936696433977169445004)) (node (lf 3288702989) (lf 120960977551514) (lf 113262583201856) (lf 3288702989)) (node (lf 1515699) (lf 1630362445917470794) (lf 1515699) (lf 1515699))) (node (node (lf 1695889) (lf 5973286983) (lf 3522863) (lf 1695889)) (node (lf 53330676293649) (lf 123709085524113) (lf 3506547) (lf 53330676293649)) (node (lf 11879702695) (lf 123709890977997) (lf 1785946) (lf 11879702695)) (node (lf 11584834533905444192282) (lf 139104127639725) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 7748434236364146507923) (lf 120410416455883) (lf 3342661) (lf 7748434236364146507923)) (node (lf 1368103) (lf 7852433491) (lf 3539327) (lf 1368103)) (node (lf 106114751783085) (lf 6510338139) (lf 106114751783085) (lf 106114751783085)) (node (lf 68723570860061) (lf 7852548147) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 10537361547) (lf 15906480331) (lf 3539291) (lf 10537361547)) (node (lf 1400875) (lf 6510288969) (lf 123155772080156) (lf 1400875)) (node (lf 1378133375302656018) (lf 123709823844560) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 7084401006900703232156) (lf 139104597409980) (lf 7084401006900703232156) (lf 7084401006900703232156))))) (node (node (node (node (lf 1138823) (lf 4228341807) (lf 778303) (lf 1138823)) (node (lf 14698111123) (lf 12322848423588720623686) (lf 3473761) (lf 14698111123)) (node (lf 102815948431499) (lf 14564360392) (lf 105564793733166) (lf 102815948431499)) (node (lf 1482805) (lf 6644359207) (lf 1482805) (lf 1482805))) (node (node (lf 1400971) (lf 1679561) (lf 3490077) (lf 1400971)) (node (lf 10738679958) (lf 62128917192777) (lf 3244397) (lf 10738679958)) (node (lf 12685025453) (lf 68725987057755) (lf 1572928) (lf 12685025453)) (node (lf 1515577) (lf 15839617194) (lf 1515577) (lf 1515577))) (node (node (lf 1695919) (lf 14564270279) (lf 3473723) (lf 1695919)) (node (lf 15100813457) (lf 8855446076609906933904) (lf 3219847) (lf 15100813457)) (node (lf 26941189365777) (lf 139103053766813) (lf 138553498501216) (lf 26941189365777)) (node (lf 103366643826858) (lf 1135037413930401964) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 1237015) (lf 129207314768011) (lf 3490127) (lf 1237015)) (node (lf 95668787273862) (lf 16443416787) (lf 113259361976336) (lf 95668787273862)) (node (lf 132504104607919) (lf 778319) (lf 132504104607919) (lf 132504104607919)) (node (lf 106115557187757) (lf 203416228479026) (lf 106115557187757) (lf 106115557187757)))) (node (node (node (lf 1122439) (lf 96718788228421268288241696) (lf 8658067521) (lf 1122439)) (node (lf 120409073868947) (lf 14027448523) (lf 3408231) (lf 120409073868947)) (node (lf 129205167022219) (lf 12765570287955625000986) (lf 113262180548666) (lf 129205167022219)) (node (lf 3825639445) (lf 1908841) (lf 3825639445) (lf 3825639445))) (node (node (lf 13624500363) (lf 1630279) (lf 3309861) (lf 13624500363)) (node (lf 6509830173) (lf 123709085573321) (lf 3457393) (lf 6509830173)) (node (lf 1433647) (lf 68725718605853) (lf 128656685744206) (lf 1433647)) (node (lf 12953526441) (lf 68727060930667) (lf 12953526441) (lf 12953526441))) (node (node (lf 14027202705) (lf 15638143177) (lf 3375425) (lf 14027202705)) (node (lf 123708011454609) (lf 6107586579) (lf 3506557) (lf 123708011454609)) (node (lf 62125695688721) (lf 139103053717661) (lf 1966192) (lf 62125695688721)) (node (lf 1548349) (lf 13577380161132188794928) (lf 1548349) (lf 1548349))) (node (node (lf 3825393685) (lf 1053962173263995018) (lf 3424599) (lf 3825393685)) (node (lf 11879653543) (lf 14832803989) (lf 131951059927056) (lf 11879653543)) (node (lf 106114751733905) (lf 106389051217826615441096736) (lf 106114751733905) (lf 106114751733905)) (node (lf 139100906021037) (lf 16443408564) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 1630343) (lf 106115557105825) (lf 3162371) (lf 1630343)) (node (lf 85837127663781805736280084) (lf 53331750412365) (lf 3211625) (lf 85837127663781805736280084)) (node (lf 1053944579064422538) (lf 120960977617098) (lf 131953878499386) (lf 1053944579064422538)) (node (lf 12685090997) (lf 132506789159081) (lf 12685090997) (lf 12685090997))) (node (node (lf 13892722827) (lf 13423403142) (lf 3408175) (lf 13892722827)) (node (lf 4362346513) (lf 132505178595473) (lf 3391859) (lf 4362346513)) (node (lf 1360121175480811558) (lf 53332555702301) (lf 123159932829786) (lf 1360121175480811558)) (node (lf 11584834534455804051498) (lf 139104396091627) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 12013756563) (lf 58829174317131) (lf 3178821) (lf 12013756563)) (node (lf 1482921) (lf 14631461010) (lf 3441023) (lf 1482921)) (node (lf 62126769446953) (lf 9298167940976811278492) (lf 62126769446953) (lf 62126769446953)) (node (lf 68723839311931) (lf 132506990739632) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 32437539397643) (lf 5436448781) (lf 3440987) (lf 32437539397643)) (node (lf 12416524425) (lf 1540282755513368598) (lf 105563585773596) (lf 12416524425)) (node (lf 8855234388183685070992) (lf 106390194929469984315408416) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 106115557073053) (lf 14020102025498287898684) (lf 106115557073053) (lf 106115557073053)))) (node (node (node (lf 2885902347) (lf 106115490054304) (lf 3514795) (lf 2885902347)) (node (lf 8117414157133615939724) (lf 44535523123217) (lf 3441003) (lf 8117414157133615939724)) (node (lf 7315267629) (lf 120410617757850) (lf 119859653066816) (lf 7315267629)) (node (lf 1515687) (lf 1630362445917470762) (lf 1515687) (lf 1515687))) (node (node (lf 1433739) (lf 7047028807) (lf 3309875) (lf 1433739)) (node (lf 10805813393) (lf 132506252353681) (lf 3342709) (lf 10805813393)) (node (lf 11745452199) (lf 139103322218715) (lf 138553095848026) (lf 11745452199)) (node (lf 103916399648939) (lf 130307900154029) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 1946329107) (lf 129206509478091) (lf 3359055) (lf 1946329107)) (node (lf 3154452519) (lf 6241853525) (lf 85771570872336) (lf 3154452519)) (node (lf 132503030849709) (lf 794719) (lf 132503030849709) (lf 132503030849709)) (node (lf 68723839311901) (lf 7852417075) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 12550643867) (lf 14832771277) (lf 3318163) (lf 12550643867)) (node (lf 32438747488267) (lf 794713) (lf 128653330300956) (lf 32438747488267)) (node (lf 12550840499) (lf 123709823844512) (lf 12550840499) (lf 12550840499)) (node (lf 9298010295745849426076) (lf 139104597278908) (lf 9298010295745849426076) (lf 9298010295745849426076))))) (node (node (node (node (lf 1204359) (lf 1432179870104240174) (lf 210015311609918) (lf 1204359)) (node (lf 12550627467) (lf 1504253957957607498) (lf 3490145) (lf 12550627467)) (node (lf 129205167038635) (lf 15034163400) (lf 123156980039726) (lf 129205167038635)) (node (lf 3825639475) (lf 196819561496646) (lf 3825639475) (lf 3825639475))) (node (node (lf 1663115) (lf 1745097) (lf 3522845) (lf 1663115)) (node (lf 1318945) (lf 62128917192721) (lf 3342701) (lf 1318945)) (node (lf 11879686285) (lf 53332555816989) (lf 138551351017536) (lf 11879686285)) (node (lf 4362543157) (lf 129758144315562) (lf 4362543157) (lf 4362543157))) (node (node (lf 927837190414745734) (lf 15638012103) (lf 3506491) (lf 927837190414745734)) (node (lf 15101075617) (lf 1728595) (lf 3375485) (lf 15101075617)) (node (lf 35737416622121) (lf 139103322218709) (lf 131957099724906) (lf 35737416622121)) (node (lf 103366643826842) (lf 1135039063399170220) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 188423) (lf 1053962173398221003) (lf 3539279) (lf 188423)) (node (lf 1384489) (lf 14832836821) (lf 119856431841296) (lf 1384489)) (node (lf 132503030849681) (lf 1843297) (lf 132503030849681) (lf 132503030849681)) (node (lf 106115557187741) (lf 2007157) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 10134560903) (lf 96718788228421268288176160) (lf 8657969249) (lf 10134560903)) (node (lf 120409073868939) (lf 13893198023) (lf 3424615) (lf 120409073868939)) (node (lf 837765199746654346) (lf 12765570287955624935450) (lf 119859250413626) (lf 837765199746654346)) (node (lf 12416622771) (lf 7584161865) (lf 12416622771) (lf 12416622771))) (node (node (lf 15944059559947) (lf 647239) (lf 3326245) (lf 15944059559947)) (node (lf 35736342732817) (lf 132505178595529) (lf 3482023) (lf 35736342732817)) (node (lf 11142112670088899674150) (lf 68725987057749) (lf 131955220676686) (lf 11142112670088899674150)) (node (lf 105565532881064) (lf 62129722712109) (lf 105565532881064) (lf 105565532881064))) (node (node (lf 1204243) (lf 8560262142083443769480) (lf 3473729) (lf 1204243)) (node (lf 1008911880453062800) (lf 120410819158163) (lf 3359103) (lf 1008911880453062800)) (node (lf 35737416605713) (lf 139103053652125) (lf 138554572243056) (lf 35737416605713)) (node (lf 35738222026805) (lf 13577380161131920359472) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 5973155863) (lf 5436448843) (lf 3473751) (lf 5973155863)) (node (lf 15637749927) (lf 9003002018649834406036) (lf 1179664) (lf 15637749927)) (node (lf 132504104607913) (lf 106390194929471084095537184) (lf 132504104607913) (lf 132504104607913)) (node (lf 139100906021021) (lf 2072701) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 1140924423) (lf 106115288670369) (lf 3293443) (lf 1140924423)) (node (lf 85837127663781805736280076) (lf 44535523155985) (lf 3342697) (lf 85837127663781805736280076)) (node (lf 3288703019) (lf 990912328639266970) (lf 1523770) (lf 3288703019)) (node (lf 12685058197) (lf 15638003880) (lf 12685058197) (lf 12685058197))) (node (node (lf 1187975) (lf 13826056326) (lf 3457327) (lf 1187975)) (node (lf 6509830161) (lf 132506252353741) (lf 3424627) (lf 6509830161)) (node (lf 97318524510375) (lf 68725987057693) (lf 128657491050586) (lf 97318524510375)) (node (lf 11584834534455804051482) (lf 132507057873101) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 14161240211) (lf 58829979639883) (lf 3195205) (lf 14161240211)) (node (lf 1482925) (lf 1744981) (lf 3473791) (lf 1482925)) (node (lf 62125695639569) (lf 9298154428528259072156) (lf 62125695639569) (lf 62125695639569)) (node (lf 33539064504349) (lf 132506990543024) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 50031738724379) (lf 14027432139) (lf 3473755) (lf 50031738724379)) (node (lf 15637881001) (lf 1540282755110715414) (lf 113260167282716) (lf 15637881001)) (node (lf 1466419) (lf 123709890961569) (lf 1466419) (lf 1466419)) (node (lf 139101174472877) (lf 139104127525053) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 5033385995) (lf 106115489988768) (lf 3547567) (lf 5033385995)) (node (lf 10805797015) (lf 62128917192783) (lf 3457387) (lf 10805797015)) (node (lf 11879686315) (lf 1810525) (lf 123158187999296) (lf 11879686315)) (node (lf 1466535) (lf 1630361895557480490) (lf 1466535) (lf 1466535))) (node (node (lf 1695883) (lf 5973352521) (lf 3359035) (lf 1695883)) (node (lf 12953329821) (lf 8265082710607389065360) (lf 3252619) (lf 12953329821)) (node (lf 96768768688294) (lf 123709890977949) (lf 128657893703776) (lf 96768768688294)) (node (lf 103916399583387) (lf 139104396091597) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 3557007381) (lf 129207314784459) (lf 3408207) (lf 3557007381)) (node (lf 3154436103) (lf 5973385237) (lf 95667175669776) (lf 3154436103)) (node (lf 106114751783081) (lf 6510338127) (lf 106114751783081) (lf 106114751783081)) (node (lf 68723570810909) (lf 203417436569682) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 14698127515) (lf 15906513101) (lf 3375457) (lf 14698127515)) (node (lf 58827831894059) (lf 6510288981) (lf 131951865233436) (lf 58827831894059)) (node (lf 12148170899) (lf 123709823778976) (lf 12148170899) (lf 12148170899)) (node (lf 9298023808193998979228) (lf 139104060407996) (lf 9298023808193998979228) (lf 9298023808193998979228))))) (node (node (node (node (lf 1204363) (lf 1581121) (lf 8658067569) (lf 1204363)) (node (lf 14698111115) (lf 1504253957957607494) (lf 3514795) (lf 14698111115)) (node (lf 102816082649227) (lf 1794139) (lf 131953073193006) (lf 102816082649227)) (node (lf 7852171315) (lf 196819561496614) (lf 7852171315) (lf 7852171315))) (node (node (lf 11476885643) (lf 1745101) (lf 3178789) (lf 11476885643)) (node (lf 2214830097) (lf 123709085573325) (lf 3375473) (lf 2214830097)) (node (lf 15906250925) (lf 51133398294557) (lf 119860592590926) (lf 15906250925)) (node (lf 4362543145) (lf 15772237994) (lf 4362543145) (lf 4362543145))) (node (node (lf 10035244966473436856328) (lf 14564335817) (lf 3522875) (lf 10035244966473436856328)) (node (lf 106113677893777) (lf 6107603027) (lf 3391869) (lf 106113677893777)) (node (lf 35737416622097) (lf 139103322218701) (lf 1917034) (lf 35737416622097)) (node (lf 103366643761306) (lf 1974385) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 1237139) (lf 981897982156300426) (lf 3359063) (lf 1237139)) (node (lf 7046766631) (lf 16443449557) (lf 123154966773776) (lf 7046766631)) (node (lf 106114751766673) (lf 53332555800657) (lf 106114751766673) (lf 106114751766673)) (node (lf 139101174472891) (lf 1675407238955171892) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 1237127) (lf 96718788228421268019740704) (lf 8657969217) (lf 1237127)) (node (lf 1286173) (lf 114363102478534) (lf 3457383) (lf 1286173)) (node (lf 1053937981860438154) (lf 12765570287405265141786) (lf 123157785346106) (lf 1053937981860438154)) (node (lf 12685058227) (lf 7584161833) (lf 12685058227) (lf 12685058227))) (node (node (lf 24740957921293) (lf 5302181895) (lf 3244331) (lf 24740957921293)) (node (lf 53328528777233) (lf 132506252353743) (lf 3506545) (lf 53328528777233)) (node (lf 1360121175547961386) (lf 53332555767837) (lf 1687630) (lf 1360121175547961386)) (node (lf 1531963) (lf 13429734148749316948012) (lf 1531963) (lf 1531963))) (node (node (lf 1812127763) (lf 1663051) (lf 3522881) (lf 1812127763)) (node (lf 160532187676712) (lf 14228807826) (lf 3383707) (lf 160532187676712)) (node (lf 62126769446957) (lf 8265136760400524181660) (lf 2064508) (lf 62126769446957)) (node (lf 35738222026797) (lf 132507057660081) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 1269787) (lf 7315497035) (lf 3359067) (lf 1269787)) (node (lf 12416589993) (lf 1540282755513466950) (lf 138548129792016) (lf 12416589993)) (node (lf 132504104607889) (lf 106390194929471084095471648) (lf 132504104607889) (lf 132504104607889)) (node (lf 106115557138589) (lf 14020102025498824900668) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 2751602697) (lf 869298094524989600) (lf 3350935) (lf 2751602697)) (node (lf 121506840682651) (lf 53331750412361) (lf 3359083) (lf 121506840682651)) (node (lf 4094009387) (lf 120960977617050) (lf 138550948364346) (lf 4094009387)) (node (lf 16443220149) (lf 1925227) (lf 16443220149) (lf 16443220149))) (node (node (lf 1433745) (lf 5436416071) (lf 3506479) (lf 1433745)) (node (lf 6510092321) (lf 132506252353737) (lf 3473779) (lf 6510092321)) (node (lf 11879702699) (lf 123709890978005) (lf 131956025983066) (lf 11879702699)) (node (lf 11584834534455803985946) (lf 132507057873069) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 14161436819) (lf 50033081278475) (lf 3293509) (lf 14161436819)) (node (lf 12081004712) (lf 5973385299) (lf 3506559) (lf 12081004712)) (node (lf 62126769446929) (lf 9298167940976408625308) (lf 62126769446929) (lf 62126769446929)) (node (lf 33539064438813) (lf 132506722107568) (lf 33539064438813) (lf 33539064438813))) (node (node (lf 10537361555) (lf 14832738507) (lf 3490139) (lf 10537361555)) (node (lf 8560118009301034123400) (lf 1777753) (lf 119857237147676) (lf 8560118009301034123400)) (node (lf 3959857203) (lf 123709890896033) (lf 3959857203) (lf 3959857203)) (node (lf 139101174472861) (lf 139104597410012) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 1155211) (lf 106115221553312) (lf 3383707) (lf 1155211)) (node (lf 1319067) (lf 53331750412305) (lf 3506539) (lf 1319067)) (node (lf 12684992683) (lf 53332555817045) (lf 128655746220096) (lf 12684992683)) (node (lf 1466519) (lf 130307900137643) (lf 1466519) (lf 1466519))) (node (node (lf 1433735) (lf 7047159881) (lf 3391803) (lf 1433735)) (node (lf 15100813469) (lf 8855378520966094717072) (lf 3449251) (lf 15100813469)) (node (lf 1450033) (lf 139103053766869) (lf 131956428636256) (lf 1450033)) (node (lf 102816351084699) (lf 139104396091565) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 98966516703378) (lf 129207314800843) (lf 3440975) (lf 98966516703378)) (node (lf 11745435815) (lf 14564368595) (lf 102264245534736) (lf 11745435815)) (node (lf 132503030849705) (lf 778331) (lf 132503030849705) (lf 132503030849705)) (node (lf 68723570745373) (lf 203417436569650) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 102814874558603) (lf 15906611405) (lf 3408225) (lf 102814874558603)) (node (lf 10994736874783114616842) (lf 6510288969) (lf 1277980) (lf 10994736874783114616842)) (node (lf 12550824083) (lf 123709555343520) (lf 12550824083) (lf 12550824083)) (node (lf 4362592315) (lf 1056863) (lf 4362592315) (lf 4362592315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x55e0a581570a05 0x55c26e814909c1 0xa741ae828282af 0x140e123822889bb) (w 0x113a2a8c4cf0895 0x133c218444f883a 0x120625f84808aa7 0x107e20f84cd0809)) (q (w 0x13322aac4cf08f9 0x155e202847d099e 0x133c21e455986e2 0x123e20c848e887b) (w 0x1544218455b8712 0x157612f83128863 0x129a2afc2750a05 0x10822b0c4cd099e))) (q (q (w 0x5241074421890e 0x14dc19284fc8ac7 0x135e26b84048acb 0xe922b3c0fd025d) (w 0xecc1e84569804a 0xdf416f855e8ad7 0x157e18c831706f6 0x15b626384c908fd)) (q (w 0x8322b7c2af06fd 0x121c242457183fe 0x15d625684608ae7 0xdfa2bbc16d043d) (w 0x121c2314579856e 0x11ba2bdc43708c7 0x15f623e846f899e 0x10fa20dc41b0889)))) (q (q (q (w 0x106c23b457f8992 0x1dc03c80088837 0x88420b84588b03 0xaac1144583885a) (w 0xdec1bf8347068a 0x134e26984048b0b 0x161e1a383450451 0xff42c4c1270439)) (q (w 0x96418c458b83ea 0x106421a458d8682 0x2401e8528886b 0x154e2a984c48b1f) (w 0x141629480430a09 0x222c8c2a70451 0x12fc2354593810e 0x119e26784668b2b))) (q (q (w 0x8a41f5827d07ed 0x10e620e84388b2f 0x87222fc59508bd 0x8a22ccc1f502b2) (w 0x1324263459b8682 0x33c20b842c898f 0x8840c58459082f 0x10b601e80088317)) (q (w 0x2142cec0810011 0x1686084813c8b3f 0xdca2d1c1630431 0x20c051456d8ada) (w 0x20c00445a580ce 0x116e267845a8b4f 0x16ae14385a988fa 0x148a238c4c908e1))))) (q (q (q (q (w 0x103c29145ad8816 0x16c620485408b5f 0x15022d9c40d0a81 0x8722dac5230822) (w 0x16e60fa85b782d2 0x13322ddc2610625 0x1546202820d0aa2 0xb2428d45bd83b6)) (q (w 0xf54090813c8b7f 0x14f22e0c2af02b6 0x9241ca45c38702 0x152a2e2c3d507a6) (w 0x5ec0e145b38b66 0x92c1eb45c783c2 0x106425545c9848e 0x150c19585328833))) (q (q (w 0x9f41e244ab89f2 0x125e26784968b97 0x15022e6c147041d 0x12fc25a45cf86b6) (w 0x12c2220c4410ba3 0x9f41e144b1899e 0x9a2267c3d707a6 0x174e18b831b04ee)) (q (w 0x5c22eac17f0389 0x64c0fd45d781de 0x6340c981c48bb3 0x72408f810e831b) (w 0x1042cf85db838a 0x130420945dd807a 0x33c00084270827 0x167c01a84e48bbf)))) (q (q (q (w 0x132425945e18112 0x17760bf85dc8bc7 0x122e25984c90915 0x74c09784310419) (w 0x10c620183ff028e 0x12ce03480670011 0x43c0f1811d0431 0x131c25441138226)) (q (w 0x179606c81a08953 0x179e21f84c90865 0x8621abc2e106ad 0x34c2f4c16d03f6) (w 0x3f428445eb81a2 0x22418b45ed8a2a 0x17c605e821a8bdf 0x111a2f9c2ad0451))) (q (q (w 0xa41d3441d883a 0x92415e4447804e 0xe9a2fac3d307aa 0xe8a2fbc023004a) (w 0xecc1fb45f98766 0x10c2cf810c8bf7 0x17f605180270082 0xfaa2cdc33f0b35)) (q (w 0xe2c12645ff85ce 0x6460c883fa8c03 0x126224ec4ad0939 0xb8c16744998992) (w 0x18160d582188c07 0x126a303c3cf0781 0xf741cc84b5097e 0x182604481c8896b)))))) (q (q (q (q (q (w 0x28a305c2e907f9 0x169c29c460d818a 0x183e15783788b4f 0x13aa308c0410011) (w 0x13b2309c507028e 0x5243094615828e 0x55c30946178256 0x18661d583f28c27)) (q (w 0x123230dc3ab0795 0xb94114448d897e 0xf540788394897f 0x48c0fc461d87a2) (w 0x188605f837c8c3f 0x16420d6c0d10359 0x154c1f942ab8556 0xffc07e83ab025e))) (q (q (w 0x4a42c445538806 0x64c10e45898b96 0x104c2294591843e 0x8a2209c2210002) (w 0x9ec1bd4453856e 0x88c113830306fe 0x160e2c180ce8b97 0x188e1be824706f5)) (q (w 0xd4a312c2e707ed 0xdc21a8c351044e 0x121c2574353854a 0x189e12f828e895f) (w 0xdb2314c33b07f5 0x11c4268462b8aae 0x18be20283090c5b 0x94612882570825)))) (q (q (q (w 0xc5c189802904d1 0x18c613f83c284af 0x18c2229c2b508a5 0x18c61eb83d1024e) (w 0x15f6185857d06d9 0x11dc1ee84870971 0x12be25784848973 0x11ae235848106d9)) (q (w 0x1012075c0eb01c5 0xc8c315448189a2 0x116622c822089a3 0xda6266855506d1) (w 0x6d2266c013051d 0x1354202455583b2 0x1332256c4ad09ab 0x132c1f94633855e))) (q (q (w 0x8ca242c485090e 0x1012119c28f099a 0x132424044cb8ac2 0x13260db843f887e) (w 0x882266c0bf06f5 0x39c1c8445788ae 0x1012073c3850712 0x16ac1b8436986d2)) (q (w 0x11de24384768ac3 0x99a2d5c08d0635 0x18d61d183a10056 0xdba21fc43f0369) (w 0x12b423045578aae 0x1014316830a88c3 0xdf4172837e895b 0x18de11682828c5b))))) (q (q (q (q (w 0x43231cc22d09b9 0x184a31dc1bb023e 0xf43084613840e 0xd4e20683528c23) (w 0x15f2268c35909a1 0x102c2de457d86b2 0x620a80008c7b 0x33a20ac427019d)) (q (w 0x10ac06744278852 0x8162248204819f 0x1012110c4550441 0x121c211440589b2) (w 0x109622884248847 0x882102c4c10409 0x12f421342218986 0x623d8000884f))) (q (q (w 0x181a214c47b08ad 0x1024268427d84fa 0x112602185dc8857 0x18da228c22b051d) (w 0x11c422e445584aa 0x3441ca83d688af 0x155223dc3c3024e 0x744105448780ea)) (q (w 0x13062388480897b 0x43a261c2550c5d 0x1542ed44d1804e 0x107c22544d9800e) (w 0x132e26583ca8aab 0x8ca000c0010875 0x117c144443b84b2 0x181e1de861c8bbb)))) (q (q (q (w 0xa3c317c02504d5 0xf5c09383c28c6f 0x4a41e0463f87a2 0x7cc10e464187f6) (w 0x118623082848c87 0xff2322c023021d 0xeac265464783ce 0x192611782868997)) (q (w 0xdfa325c2cb04a1 0x11dc248464d818a 0x95411683850612 0x193e2aa820a8923) (w 0xfc424383db0615 0xfc617183fa87b7 0xe9c243c1210789 0x4400446518742))) (q (q (w 0x195614583a08ca7 0xf72327c1cb0c9d 0xecc31a46578bc6 0xe6424e846c8cb3) (w 0x954116838105de 0xa2c1be465b8592 0x5a40f1821c8cbb 0x190632083f68cbf)) (q (w 0x1986127806f0631 0x1542328c25f0ca1 0x1d41ed466383a6 0x65c1fe43db8656) (w 0x65e0cb83ea8ccb 0xff225cc4b90611 0xe820cbc3f7032e 0xa741b4466784ee))))))) (q (q (q (q (q (q (w 0xd2c1a682288cd3 0xd3620b84a48697 0x65c312c2e50c49 0xebe25183ae8cd7) (w 0xf42251c16f0439 0xf4a120c2450482 0x9a2124c3d50492 0xb8c0cb466d84f2)) (q (w 0x5ac06b466f87ee 0x19ce11682868ce3 0xe822f8c1f70be1 0x125233ac3b504ba) (w 0x7ac0874677882e 0x79c0e346798392 0x91c125856a8cf7 0x42c03f81c68cfb))) (q (q (w 0x83e225820e80ff 0x19fe18c8055059d 0x18fa340c45306f9 0xbba341c37f0496) (w 0x15c26c4685845a 0x1a1e1de819689b3 0x154134c2690631 0x1a2612b82cf000e)) (q (w 0x121a345c4170975 0x121e1d083a704fe 0x3fe213842f01fd 0xcd40ec848506dd) (w 0x1a361da83a0885f 0x140e172827b0a05 0x82a33fc67f0625 0x7ac1fe468f83a6)))) (q (q (q (w 0x4740b846918772 0x192e163864a8d27 0xfea342c2c90d09 0xefc1fc46958252) (w 0x1a660f182188d2f 0xf6a228c24f08a1 0x114418443db83b2 0x1146233846f05de)) (q (w 0x194424382270cfd 0x157416f867e8ca3 0xa3c12182328abb 0x1a76090810c8d37) (w 0xf741f1818707cd 0x1a861dc83f88d3f 0x1942351c151082d 0x12bc1e5465184be))) (q (q (w 0x1a3612d868c8d4b 0x1a9e0fa81f101ad 0x105a354c225069d 0x11420a7c14f02a6) (w 0x9dc25f41538592 0x12fe13c83d088a3 0x8a22f9c2a90be5 0x1aae1d9867d0c4a)) (q (w 0x18fa23dc27908f5 0x11ec30e44bf897e 0x18fe166831688f7 0xf02343c2270d0d) (w 0xb2417846ad844e 0x1ac603380a28d5f 0x106c0db46b380ee 0x1ad612186368837))))) (q (q (q (q (w 0x88c121867d0c6d 0x195e32b84688d6f 0xdb235cc12707f1 0x1aee19a8485890a) (w 0x1a9615286a506a5 0x7cc35ec1ab01ad 0x1d418546bf8326 0x1b0e0d480d68d83)) (q (w 0x46413982dd0315 0x46604a809301d2 0x82a0c5c10b0391 0xc6a139c1cd034a) (w 0xd141fe42dd8112 0x1a8e0a686a28d8b 0x15722bec3250af9 0x154189455d84be))) (q (q (w 0x44409e40558632 0xb9416f83168d8f 0x8b42ee86848d93 0xe8c13c82668bbb) (w 0x16a414246cb874e 0xc0411283048b53 0xc160b386428603 0xff2321c1ef0435)) (q (w 0x87a366c123024e 0x14c0e146cf8182 0x48c1ea4053838e 0x1b4e17183ea8da3) (w 0x186236ac59b062d 0xa3a2b6c2a50ada 0x122c1ee46d7855a 0x1b6600780088917)))) (q (q (q (w 0x56c2e246db80a2 0x9d415e415b81a2 0x1b7e0c781fc8dbb 0x6da028c0510011) (w 0x2b42b845e78bce 0x1a741d046e183a2 0x36c2ef469d874e 0x12bc1b940db81ba)) (q (w 0x10e409643738c36 0x1b960b486988dc7 0x10c2373c1290789 0x74c10646e981fa) (w 0x1ba42a641d3828e 0x144c27585070a8a 0x19e633c81c48dd3 0x16ac16782e10631))) (q (q (w 0x1bae17082ce8b57 0x89419f83f10da9 0xfc61af8538867f 0x1bb607e83810735) (w 0x4a406b46ef8a6a 0x161a379c5c50de3 0x60237ac5030d6a 0xbc2ef46f7831e)) (q (w 0xe041ef402d805a 0xe8c13c83a6805f 0x1bee14e84e28df3 0x28a37ec5a906e1) (w 0x2240e346ff80f6 0xe8c37381c68e03 0x116c14346e78df2 0x843294703845a)))))) (q (q (q (q (q (w 0x2140e34653827a 0x71c02986528e0b 0xfaa383c1010ca7 0xff4384c3f905d2) (w 0x1c3601f80088e17 0x10c071470f8076 0x4a40e147118022 0x1c4e08281990746)) (q (w 0x7ac1dc87090d21 0x182e30583ea8e13 0x56a34ac69507ed 0x182c1f44715877e) (w 0xa7c152852c8c17 0xc8c19285008e2f 0xd4c37d83708e33 0x1a9237dc4030802))) (q (q (w 0x1c6e20184010296 0x15822bec4010af9 0x15862018401053e 0x1c76287832509e1) (w 0x72238fc03b0011 0xcd429d47218276 0x71a29dc71909ee 0x71238cc0850046)) (q (w 0x11ac35746db8db6 0x1b6e38c86da88d7 0xf0238cc1e10435 0x7a40e1472384fe) (w 0x158611685608e4b 0xd52393c1090d95 0x12aa1aac223044a 0xd5431144ab8a76)))) (q (q (q (w 0xfe439183fa8a77 0x4f408484ce8e47 0x161c2cd834e8e53 0xd2e174834b04f6) (w 0xb0616082230585 0xa0a161c29d06dd 0x862141c2ef08be 0x19942fd445f83ce)) (q (w 0xd2c1fe46658766 0x954230434b87f2 0x114c1bc446186c2 0x1cb61d983f88e57) (w 0xe12397c2550619 0x3f41cd43858916 0x16c62d8854e8917 0x156e1c0855b09a9))) (q (q (w 0x8b414384570615 0x169c18e852f0592 0xec021829100de 0x1934306837b007e) (w 0xbdc17d85410a46 0x115e101850903fe 0x1c7e03380690e3d 0x150429180c508ae)) (q (w 0x80c284840305f6 0xb24360445783fe 0x10c01b82be8e63 0x1cd609485c48e67) (w 0x87a39bc2fb0a81 0x1cee0ae87398356 0x1cf61128227057d 0x1cfe0ac81f50431))))) (q (q (q (q (w 0x1c823a0c0230279 0xcf42af472182fe 0x1d16061837c8e87 0x186a13ec12704f9) (w 0x101c30c461b880e 0x1d261af86ae8e8f 0x1a1222ac36108a9 0x91c35b468586c2)) (q (w 0x9ce0ff82728d6f 0x1c22161c40d0585 0x8040e9470981aa 0x10ee111843a83a7) (w 0x1a92334c40d0cd1 0x7fc33146a5881a 0x15b6206856c8cc7 0xa0a1b9c40706e5))) (q (q (w 0xd8c248428386c6 0xb0e1ae82c28923 0x19a20e9c40b03a5 0xd84261435d86ba) (w 0x1026204842e8987 0x1772217c2230cb1 0x102c33145dd86c6 0x196e1b1865a8cc7)) (q (w 0x54a334c3630e05 0x7442a8415386be 0x8b414f828686bf 0x74000470386b6) (w 0x13c032818702f2 0xf8c1ee830b0612 0x100c1c082c90e92 0xa4188826a8003)))) (q (q (q (w 0xa619d8054803b 0xc5a027c2c90af9 0x165c0fd4065863a 0xf54069822704f6) (w 0x17140ad85f50492 0x6ac37883d482f3 0xa4410f821d0b22 0x15f6101850884d7)) (q (w 0x1aee20184010d75 0x37c363c03b0d8d 0x6a40f882188de3 0x1bc43a5c0d70e93) (w 0x13ba3a6c3bf0766 0x13d23a7c531053e 0x1aea3a8c4db053e 0x115c3a7875103b2))) (q (q (w 0x1d5609081108ea7 0x1d3402187530a81 0x2f41ea83a90afa 0xa440d780c1018a) (w 0x1d52135c26b014a 0x8623a9c13d0e82 0x1d5e06b87558352 0x1caa3acc1ab0d85)) (q (w 0xf0a1aac62706aa 0xe54094875b8446 0x148a3aec19b0432 0x148a135c1ff04d6) (w 0x1afc10e41ff83fe 0x102429846bf843e 0x11f422d828509ea 0x115c201840106e2)))))))) (q (q (q (q (q (q (q (w 0x141411682828813 0x2402c82c50812 0x115c10183a7049e 0x16601d803f0086) (w 0xea402c875d099d 0x6540d0813b0b8a 0x27c05081f1031e 0x86405280c5017a)) (q (w 0x9ac06a81a90b22 0x656379805983fe 0x56c1db819b0ea5 0x16406b81950432) (w 0x5e202cc1ff035e 0x31405e81fb0e9a 0x3440d5821f0432 0x10c01b805901a6))) (q (q (w 0x80c28481ff035e 0x56e06980e280b3 0x6820bcc0df0b89 0x656002800f0dee) (w 0x13aa135c75b0729 0x10041b886fb0e2e 0x2ac27942838806 0x115c2b0852e8813)) (q (w 0x8b414e82868a0b 0x11f422d850509c6 0x115c20185410506 0x158429f428380b2) (w 0x31414184eb0a5a 0x16422b80370086 0x1660ff821f014a 0x14bc141c56109d9)))) (q (q (q (w 0x29406285410a0b 0x1d622b0c1ff08ae 0x10c2b0821d023e 0x7fc09e8059006e) (w 0x158610f81fe80b3 0x100e20186730a59 0x16602c819b0ac1 0x1412296c32509c9)) (q (w 0x31402185410182 0x164052845703fe 0xb8415f837880b3 0x142222bc225044e) (w 0x43202cc20300b2 0x80e1d183a10056 0x1a9c282c7590435 0x1bce05e86428ac3))) (q (q (w 0x2437bc17d0341 0xf4259804101c6 0x1d3601d857c8df7 0x6823a9c1a90341) (w 0x194429c475b8302 0xe8c37c83c48ebb 0x1d860fc83fa8ebf 0x1b0a3b1c15d01ad)) (q (w 0x1a92077c0ef02b2 0x31410d46c38756 0x1d9e12a830e8ecb 0x1d4a3b4c2550739) (w 0x2403380d702fa 0x5643a6803f0272 0x1642be81ff02ba 0x4e6084865280b3))))) (q (q (q (q (w 0x5f60f181e101ad 0x7120ffc65507a9 0x78406a85c709a2 0x15f607181a089a3) (w 0x1812323c3b30c8d 0x182c34b460582da 0x5ec06b4655877e 0x13fc19585388d2f)) (q (w 0x171c09a82188e9b 0x174016413583c2 0xb604a809300b6 0x5cc02dc0e10341) (w 0x1d1c254861a80bb 0x12a6257861a812b 0xfaa0a7c14f08b1 0x12be391870b0d5a))) (q (q (w 0x186e25781270e15 0x1ab63af81270745 0x192135c26b099d 0xabc1eb4065858a) (w 0x7a60f481c4899f 0x1d4e04380250635 0xc9412a85a906d5 0x13c4287850d0a16)) (q (w 0x14ca1b5c5cf0a22 0x70a288c52904aa 0x7c410d45a983ce 0x4bc2bd82848ed7) (w 0x1b8e37184048af7 0xd94285829f06d5 0x2be27884df015e 0xdae02c840709a9)))) (q (q (q (w 0x10fa278c0c10439 0x55c290443f80b2 0x103c2a541578c2e 0x1db60b3821c8c2f) (w 0xc320d6c0d50359 0x1b6c051441b8836 0xcc419684588db7 0x1dbe24e839a865b)) (q (w 0x125c0db86610739 0x16420f443d887a 0xebe21383ae892f 0xdae1d5876f06d5) (w 0x166a153c2a70875 0xc9436044278492 0xb6616c83e68877 0x18aa1f3c2a50795))) (q (q (w 0xa942ab466180b2 0x16419285568ee3 0x1dd60a486628ee7 0xe1c1c4823b0721) (w 0x172413f82288477 0xb641f1427f87aa 0xecc1ea42d987be 0x30c15d837c870f)) (q (w 0x9fe172827e8723 0x6ca1efc58706f5 0xe041b5477781fa 0x5e60bc813c86d7) (w 0xec23bcc38107c5 0x9bc1d8434d869a 0x10e402c856684df 0x120424c839c8763)))))) (q (q (q (q (q (w 0x1264245477b8702 0x3f42f385668efb 0x72408f81fc8bcf 0x156c2a3477f838a) (w 0xa942a64781845a 0x13fc19a854e8f07 0x138c14e84ea8f0b 0xa942a544eb8e2e)) (q (w 0xa7c293471786de 0x1e260a485508f0f 0x19b6015839f0cd9 0x13be277832309c9) (w 0xcbe199832f08b1 0xc32199c0d90265 0x12042ab847104da 0x1a5c0f4478b8642))) (q (q (w 0xc842c1478d81ae 0x160e2f685468643 0x132a3c4c40f0f11 0x2c42de44cb853a) (w 0xb2425645bd8822 0xe223c7c4ff064a 0xa5c2ac4389845a 0x2c41af42f985f2)) (q (w 0xc8c29a435f8822 0x11040dc47918a92 0xf4a220c40107c6 0x47406b47938252) (w 0x1e04297479581e2 0x1e5e0b680d68f03 0x1952257c1e7095e 0x1c0c26f479983ea)))) (q (q (q (w 0x145407e85468f37 0x34c06a81728f3b 0x1e8613180088f3f 0x15623d1c1690431) (w 0xbec1b647a5853a 0x13c60b384f085f7 0x136a3d3c4eb0ab1 0x13c23d4c0ab016a)) (q (w 0xcd429844f183ea 0xcd427e453189ea 0xc8c2a7454d8a9a 0x59c06b47ab85f6) (w 0x15de0d585768f5b 0x13b42a5856d0a8d 0x152c1b985468adb 0x1ebe05584f486e7))) (q (q (w 0x13ac1b480b509dd 0x13f21b4c3650e6e 0xd763d7835d0156 0x1ebe18682850a4d) (w 0x1823d8c70309d9 0x18604c809b05d6 0x1e4429b814b0d85 0x2661f6832309de)) (q (w 0x80a04dc0d50f31 0x1b0e04d82eb8766 0x14e23c8c7370f49 0x2643c147998f56) (w 0x2661b8836d09de 0x1522182c0c70609 0x152a277c51701fa 0x153c2a3858306d6))))) (q (q (q (q (w 0xc14276436b8a2a 0x1564315829f0f0a 0x5ec26845178a5e 0x1e0e0fa87a289a3) (w 0x1c8a0c8c1f10321 0x7d435046b98d72 0x7d41dc860b0d43 0x1c7638e850c8c17)) (q (w 0x5ca334c66908f9 0x7ec10b4723824e 0x1e143b884ec8f47 0x97c34e47718a96) (w 0x3440b587a28f57 0xa942a647a381a6 0x1536315855909da 0x1a6634c81050d59))) (q (q (w 0x6f418c83570635 0x19fa1abc25f074e 0x976113825d090e 0xf9e27683e70a95) (w 0x1e5a243c0d10bd1 0x1bcc10d821f03e6 0xf43d545e9817a 0x1eae02c85148cff)) (q (w 0xcd63a783350ea1 0xd9439b87850c55 0x17a43a7c7ab0f52 0x136c15284fc8bd3) (w 0x13ac1b485588f67 0x1e6e3cd850a86d3 0x4323dac7a90ee1 0x4ac1b5410d8046)))) (q (q (q (w 0x7cc086875f0f6f 0x17a409580bd0436 0x1ea42f487708f73 0x222f4c7ab0f72) (w 0x1ee635987718062 0x17a406087bb806a 0xd761ae862a8f7b 0x6843dfc0670ee1)) (q (w 0x38c0b381fb031e 0x1ef43d1821b043e 0x4ac2f480c1006a 0x5a43c9821c81c7) (w 0x17a605e874e82cf 0x35a2dbc1f30b6d 0x7c03081f383e6 0x7e359800900f2))) (q (q (w 0x6ac0d485b701ad 0x1d3e3a780e30bd2 0x104051807d06d1 0x1643da801f00d2) (w 0x17a439b874f0a2a 0x38c0d581a906ca 0x1eec39a85d886d3 0x38c0d584a302de)) (q (w 0x7a251c3690182 0xd7200fc0c1006a 0x1ac404184ab0072 0x128c00f87ab0182) (w 0x1cdc0d481ab06d2 0xd43b880e306ca 0x9dc00e401f86d2 0x38e0958156803b))))))) (q (q (q (q (q (q (w 0x6d20abc16b0f59 0x1640db41b580b2 0x6e602c81b8836f 0x8120d9c0590365) (w 0xd8c339420580b2 0xda61ac843a86bb 0x65221dc0d50c15 0x103c2b141958022)) (q (w 0x158e02c85e68947 0x19522e6c2010b99 0xb7c22b45e781aa 0x17a6040872088af) (w 0x132220dc0590835 0xd6c38b44c980b2 0xd661ac846a86b7 0xb21edc05907b5))) (q (q (w 0x164000402d814e 0x11ae10084a28003 0x1dda1b0c3610e5d 0x6a409a44a380b2) (w 0x97633a825c826b 0x14c221ec0590879 0x93c12f83350dfa 0x1a5a298c31d0632)) (q (w 0x1b9410c81c502da 0x19563d8852e8c17 0x1952339c29f0509 0x116c12e860b06ae) (w 0x224298836d08fa 0x1cdc05280bd0182 0xdb212ec365003e 0x16aa19ac371066a)))) (q (q (q (w 0xf0c2fa4357804a 0x1042e982cf044e 0x84c0bf83570012 0x97432281c70392) (w 0x30409583650112 0x68212ec01f0dca 0x1b2c022863b0022 0xea41f9854e8023)) (q (w 0x5fc0d080ed07a6 0x44020800901ae 0x11fc263812b0bee 0x72c1b284ab06da) (w 0x11f422d86548023 0xd94255836d0787 0x19140e4817f0c22 0x182c10981e10022))) (q (q (w 0x97437280a10182 0x7c39b80a5017a 0x35a008c3650256 0x27c008425d8b8e) (w 0x14c60cc81c48023 0x27c0088211003e 0x87c0f087968023 0x197c3ac865f0436)) (q (w 0x4600f801103c3 0xcd2201c3cb0805 0x2f405280410786 0xcd61b287370182) (w 0xea41d0828b02a5 0x11f423f84c707e6 0x12ac0e5836d0a72 0x1140bf8651038a))))) (q (q (q (q (w 0x1b9c08583350012 0x153c095801f017a 0x2941b287370022 0xa941b943358182) (w 0xa94276437389da 0x4fc1b9854a8787 0xfce2b681cb0432 0x11fe2a783650956)) (q (w 0xb3c170822704d1 0x2402082698ba6 0x112402242e186ae 0x11fc1708005000e) (w 0x30405e80a5066a 0x1cdc095801f0022 0xfcc2a7433586ca 0x12ac06080a50e6e))) (q (q (w 0x2f400f83350112 0x8621f9c01106ca 0x6f40df800900ba 0xfcc02ec6990ebe) (w 0xcd404e80850102 0x4ac00f80110182 0x60008544837b 0x72c10c813f06e6)) (q (w 0x119c23784b10ada 0x153c2a6847d0a72 0xd94255873706da 0xdcc0a584ec837f) (w 0x1cdc2a680010a9e 0x12c4237846706ca 0x12ac04c853908fa 0x61b287370112)))) (q (q (q (w 0x30405e80a50a62 0x6f4108801f0022 0x52c38980d68297 0x7c0de81a90356) (w 0x14e423386ae8297 0x18c39b809908fa 0x6fa04cc3650146 0x47432241bd8022)) (q (w 0x1ec0f28217038e 0x22435882e0837f 0x85c3d481bc842f 0x52c00f812b037e) (w 0xd43df80a2837b 0x85e01a859f037f 0x6f60a5801f037a 0x18c39b83590a71))) (q (q (w 0xb861b284ab0146 0x4ac2cf806900b9 0x6f41708081010a 0x17600f80110296) (w 0x6f603d81e50db5 0x1ac400783570011 0x17219ac0890146 0x52c19a81bd0f52)) (q (w 0x52c00f8217003e 0x1ea4000809880bb 0x87409281728003 0x1ec0f286b300c2) (w 0x4030c1a90356 0xcd402e80110256 0x7c10b801f0296 0x180411440018296)))))) (q (q (q (q (q (w 0xe941d483bb0792 0x1ebc06b824f020a 0xb042a5800b0026 0x11bc20c82ed09d6) (w 0xb4c02f804108b6 0x2042cf847d0906 0xd44170836d00de 0x4ac03087a90956)) (q (w 0x1cdc18081ab0022 0x1740d483e906ca 0x7c000814b066a 0x410b801e8003) (w 0x100c09740018296 0x120c21c845b0832 0x13ac1b8848908fa 0x5b41d480090082))) (q (q (w 0x12bc34b870b0216 0x3e408e817b02fe 0x40f3867b038a 0x1cdc09f80c1014a) (w 0x49c257400b86ca 0x460f384d10e16 0x422f809f0015 0x4e09080d68017)) (q (w 0x7e29b804f09f9 0x7e00f871b09d9 0x15943d982a50a59 0x7c027c62b0ab2) (w 0x71c34b806f077e 0xea400981c30e02 0x6ac0d4870b0e6e 0x29405e80c10016)))) (q (q (q (w 0x2e00081e706ca 0x6ac0d4870901ad 0x2c10d821d0022 0x2e000812b03ce) (w 0x1872008c79f0c35 0xba41a7822304f6 0x2ba00fc3fd07f2 0x11f402c850d02a6)) (q (w 0x13ea02ec36d0c56 0xc94377405f8dda 0x120424c805f80be 0x9f402e871d00b2) (w 0x441b2801f0752 0x1eac315401f8256 0x1861fe831d00bb 0x16422d86fb0f35))) (q (q (w 0x4ac1b6862b08fa 0x104033857c8133 0xc5c0c88689059e 0x1841de8099063a) (w 0x5b400f833f01ae 0x29409580110f06 0xd9439b80c1017a 0x7e00580010432)) (q (w 0x18628986a509bd 0xcfc18e83eb07f5 0x16404cc04f0c56 0x1e7c10183a900c2) (w 0x4fc00f843b0d86 0x2c000812b0432 0x1cdc06080bd014a 0x1eac027401f86ca))))) (q (q (q (q (w 0x16341e0866e80c3 0x145402c855909d6 0x18402e831d062e 0xf541d4805e80bb) (w 0x156438e84990522 0x1cdc3d5862b0902 0x18c178405f86ca 0x8a416681810342)) (q (w 0xb141eb80ed0726 0x16541488687062e 0x18ac2698559063a 0x84c02f851500b2) (w 0x7c0f881f500ba 0x2f406083650e6e 0x35c000800b014a 0x400f81f503e2))) (q (q (w 0xc6412f87a6803f 0x1640278661063a 0x409586c30a2a 0x2663d5809880bf) (w 0x84404c85e701ad 0x17c00f81ab0352 0x2f4052800b0002 0x7e1b287370182)) (q (w 0x20c0c0805b0011 0x16e0698061010e 0x68407087a1074d 0x7a04cc0d30302) (w 0x19c4030401f813e 0x7c410f85f10016 0x400f821b03ea 0x16a030c3650e6e)))) (q (q (q (w 0x17404380830db2 0x87c2f8800b02d6 0x18400f821b03ea 0x7d40f880d70002) (w 0x16e000801f0436 0x87c2f8816b0f51 0x1cdc02d805d81ae 0xd9410d81f103ea)) (q (w 0x35a02dc01f0002 0x1eac315831d0b16 0x2be27880d680c3 0x1861b2873700c1) (w 0x1ea40fb80110439 0x6ac0d48061015e 0x2c000812b00b6 0x1a404c4011803e))) (q (q (w 0x13c34e80830f42 0x17c28a844700b2 0x42f8812b02d6 0x4421d810d01ae) (w 0xd9439b821f0016 0x7c10d81f10256 0x86c0f8805d0002 0x4008843b003e)) (q (w 0x4008843b0eb2 0x87c0f887968017 0x35a008c21b0f06 0x6ac0d4804f8b72) (w 0x7c00580118022 0x1e7c3aa40018002 0x5ac39c400b83e2 0x16e0d4876a803f))))))))) (q (q (q (q (q (q (q (q (w 0x31402ec0010a81 0x14cc28885dc80bf 0x1c1ab40618a52 0x12bc0d5845e8133) (w 0x1c2c33d80130242 0x6a438c40af83ce 0x18b20a5c0d7024b 0x151c11480950522)) (q (w 0x17f204ac54b0e9a 0x1d7c31a810b0966 0x14ec1e281cb012a 0x153c19a813f0b96) (w 0x86c10f81e303ca 0x35a04ac05f00ba 0x6640e1415383c6 0x54c10e8173023a))) (q (q (w 0x17c04a81a90356 0x18b418140958256 0x172c15f816b86fe 0x646101836a82f7) (w 0x86c10f8123078a 0x25402f805d0b96 0x2541b541998256 0x47435641bd8256)) (q (w 0x47c1d141f182e6 0x16240f8821d0bb2 0x7c60d5853b02d6 0x5cc391811d0745) (w 0x6f40f881f3043a 0x4ac04a805f00ba 0x6f60cc81a90356 0x98c30686b10db1)))) (q (q (q (w 0x1c8c08e83a50622 0x4a41d1411d82e6 0x47410e85d9023e 0x19440bd8623067a) (w 0x17c02e81bd0f6e 0x6640d580950256 0xb2402c84ac812b 0x47629c874d0a2a)) (q (w 0x5aa0b9c0590981 0x87c0f2853b0096 0x55c10e404b8436 0x7c02581a902a6) (w 0x17404a805f066a 0x12c09581908097 0x86c10f8123078a 0x54e02f805d0b96))) (q (q (w 0x145416481730d81 0x220abc5390e9a 0x64601881738b4a 0x1ac4037811d0a9d) (w 0x35c18280310012 0x7c0a981a9006a 0x12e02f80950096 0x12c08ec0350321)) (q (w 0x35a025c05f012a 0x86c10e81a902d2 0x17c0258577012b 0x86010804482a7) (w 0x87c091857701ad 0x56c0d0412380be 0x55c2a7415b831e 0x48c379815789fe))))) (q (q (q (q (w 0x17c02581e102a6 0x35c2db81568247 0x12c0f085770352 0x22091c12300be) (w 0x54e31682cf0ea6 0x2404380250629 0x961bd830305be 0x940c7c33708a5)) (q (w 0x86c0ca8153056e 0x1cd410e40258b4a 0x6a406b815382d2 0x15dc0f08123004a) (w 0x9602f805d0096 0x80a025c1ef03e5 0x1bd4335412381a2 0xfd432e41918782))) (q (q (w 0x16140c88123074e 0x86c0fa81e7021a 0x86c0f385148247 0x149c39884f48323) (w 0x6f611682f28333 0xd72010c0210c19 0x6f417b837f0522 0xc740cc802100c6)) (q (w 0x4ac091817b0c46 0x6542e5801f03ee 0x157a010c21b03ce 0x8419d85a50b26) (w 0x13542ca84710aea 0x64402c84d30902 0x86c0f3805d032a 0x7d406b805f004a)))) (q (q (q (w 0x17c012805b0436 0x4c34b85a88043 0x4e385861b0772 0x135429e84350acd) (w 0x143c06b80590876 0xdec2ff83fa80bb 0x35c21d86b88247 0x174091834507d6)) (q (w 0x6ac10e813f0026 0x9402d80010042 0x840d586a700be 0x15dc0274001804a) (w 0x17c012805b0002 0xdfc35a816a8003 0x86150835c8027 0x4a012c4ed0a5e))) (q (q (w 0xcec1be40138b96 0x1760ae8508809f 0x6ec02fc0a10341 0x1d0409e81110323) (w 0x864068850901be 0x6660d5800100ba 0x7ea02ec00100b9 0x37c09e8109017a)) (q (w 0x86406880d30a12 0x37c2d041bb8356 0x66400081ba837b 0x5fc004405d80ba) (w 0x27c01f81c10333 0x81420a41bb8076 0x15b40ef81dd02aa 0x13fc27683730a9a)))))) (q (q (q (q (q (w 0x1cdc2a0854f0a96 0x81c05e80c10956 0x12a20aac0a50002 0x151c276835b054a) (w 0x7062a0854f0a96 0x13b41d587370d49 0x15042a7854b0a8e 0x29410c813f02c2)) (q (w 0x1c020eec0010a12 0x31c1e141df8202 0x16431585590f0a 0x152c06b81df0a2a) (w 0x7740d487370a82 0x142402e80a502aa 0x42412e40c78002 0xa9439b855882ab))) (q (q (w 0x15042a584ed00b2 0x5640b081550a2a 0x1d720eec0a50432 0x35c02c85170856) (w 0x4e428a85410a9e 0x7740d482150e6e 0x4284805d014a 0x1aea063c0c5018e)) (q (w 0x151c27f854d0756 0x1cdc2a0854f0a96 0x72c05280bd0182 0x78c084875e8273) (w 0xb0c328852e83bb 0x11f42a5878502ae 0x77e28a8059083e 0x4e40ee85410096)))) (q (q (q (w 0x1740008509014a 0x6ea025c0c5018e 0x6a42e280d70242 0x142430285a302c6) (w 0x1e0202ec0010096 0x4f406c87110f56 0x171406b8121076e 0x14242d181630352)) (q (w 0x4025860500ba 0x37c0c8813c80bb 0x1424109821102fa 0x1712063c05d0002) (w 0x1e14242413984d6 0x2941d485410a9e 0x1cdc10981cb0b8a 0x17410880c70bd6))) (q (q (w 0x12e06280bd0096 0x5740be80ef0435 0x87c0f186bc80bb 0x142402e8591043a) (w 0x70202ec0010096 0x15043c284ff0156 0x15043d481de8157 0x2ae0b0813f0156)) (q (w 0x153c2a387850c31 0x107c2a584c50a82 0x47c09481cb0746 0x164410e81fb0f56) (w 0x7bc06b40ab8156 0x2ac077821b018f 0x2ac35f815902ba 0x12c000850900ba))))) (q (q (q (q (w 0x58600085088157 0x14240ab85a50e1d 0x31c025800100ba 0x5640ae80ef0436) (w 0x31e02580010a12 0x172c1be86230e65 0xe8c2a38747063a 0x145402c841f098a)) (q (w 0x4a408f854f0a96 0x17428480ab0d7a 0x8740e585910002 0x17602580c7043e) (w 0x14240b1859101ad 0x47c0bc40ab8aee 0x5a410e85090252 0x4025805d0156))) (q (q (w 0x12e0d486428003 0x17606981ab090d 0x79c3aa809f015d 0x4d404e81a0815f) (w 0x57430d869703d2 0x79c057821502b2 0x6f204ec1610002 0x2be21d815502ba)) (q (w 0x27410e81250c35 0x40b080af03ce 0x58c38a8756813b 0x79c0b0809d0c0a) (w 0x10c275409d8002 0x1cdc3d585410ab2 0x58405280c50182 0x1d8c10f40af813a)))) (q (q (q (w 0x439f80af00b6 0x166406b40c782c2 0x31c0d481ab015e 0x1bc2057c1610002) (w 0xc9429c40c782ba 0x4d605e84fe81df 0x5562cc873b01ad 0x12413a80c50579)) (q (w 0xe1c0ff83a10492 0x35c05580c70766 0x4ac0b187150e92 0x404e80af02c2) (w 0x79c30d821c8003 0x7dc091409d80b6 0x7d43b640af8692 0x151c1d583e6818f))) (q (q (w 0xd4a091c54b0a9e 0x1d020abc4ed0e6e 0x2d4270416181be 0x9840438318816b) (w 0x6460cf81c882f3 0x5fc03385e90341 0x6ee05d86b0833f 0x6f60e381eb0f19)) (q (w 0x1e320e0c0370199 0x712081c1bd0206 0xc405a41bd8332 0xb241b441dd816e) (w 0x4240bf81c883bf 0x7b60f681bc83cb 0x147c28d87670a31 0x132c019852e83df))))))) (q (q (q (q (q (q (w 0x13fc03f81230a8e 0x1e242de84a70396 0x524100854f083e 0xeb434540338a96) (w 0x151c1c0839b05b2 0x6240ba80f90216 0x72c23581c5038e 0x1e2422584990bc6)) (q (w 0x394100841f0902 0x142401983ed0206 0x72c0de40338a96 0x142410080330f12) (w 0x1dd42a740338a96 0xe3c1c6832080ff 0xd4c1e6855705b6 0x107c253847d054a))) (q (q (w 0x48e01884ec8207 0x7340e785390206 0x8040a485150f12 0x142400085230a96) (w 0xe741c186e283e3 0x14bc2a3858309ba 0xc64127826104c6 0x126427f81f10686)) (q (w 0x135c240835f08c6 0x152c28481490402 0x1fc28a80010a46 0xcc28a854b0a12) (w 0x13b203fc0010a46 0x7340e781030376 0x14541af84ff0f12 0x148c28481490402)))) (q (q (q (w 0x160c3bd41038002 0x18e4297825f0a8e 0x14e41a18055049e 0x118c27f854f0206) (w 0x80426b835f0eea 0x429185090292 0xcc03f80090a2a 0xce00085230a96)) (q (w 0xdc141407f8076 0xd9402187370a5e 0x82c0d1819e8207 0x107c22581bd0396) (w 0x40c00480010a46 0x53a019c03300fe 0x10fc15182d7030a 0xda4105862b0f16))) (q (q (w 0xc941af80750ee6 0x11dc20f844b03a2 0x55a03fc05909ae 0x107c23e83650072) (w 0xcc2a5851500b2 0x53c3c8852e829f 0x145402c854b06ca 0x53e04280338066)) (q (w 0x14e403f807909fd 0xcc0a780870a2a 0x1e62a580010a46 0x13fa0a7c0330b3a) (w 0x14e428a807f00ee 0x2400085230a96 0x20c0a7803300f2 0xce01980790012))))) (q (q (q (q (w 0x2e427f87b909d9 0x148c01980a50162 0x15542e640338002 0x6340ad40798402) (w 0x53e164877880ff 0x220abc1c10145 0x181c114415b83ca 0x5860af8160830b)) (q (w 0xbac2fc811f0bcd 0x88c13c861c8383 0x6120f2c637051e 0x4f20c2c2270552) (w 0x16aa06fc15f01be 0x1c040de802b000e 0x57e1fa84268057 0x13920f8c5f3051d))) (q (q (w 0x77400441f38f0e 0x19520eec0a50d62 0x2426a8575007a 0x142400085230402) (w 0x2401d80090062 0x4cc0d185e483f7 0x7240e580f90416 0x804003817f037a)) (q (w 0x8160e085828267 0x51c0e9812f0a9e 0x84628a85090402 0x2ec27f80750f1d) (w 0x4cc28a821109da 0x107c202844b0872 0x1ac429c81dd0066 0x148c10081fb00ce)))) (q (q (q (w 0x19ca109c5090002 0x151c26b825508c6 0x56e003815b0206 0x1924143823904a1) (w 0x1564231831f0ce6 0x145402c84d70aae 0x13b414f804d02b6 0x84c02180370a5e)) (q (w 0x40ee853903f6 0x15440a3812282b7 0x804004802b0396 0x48e28480010a46) (w 0x10e4018821109d9 0x145424b84050896 0x56c0ee80330246 0x429182010012))) (q (q (w 0x48e004803b0a12 0x101422584390265 0x148c1008067083e 0x18aa099c5090002) (w 0xd9439b82f9065e 0x9cc0a08145082e 0xe427f852f06be 0x10e410884ed0176)) (q (w 0x145424b84050896 0x16940ee80330266 0x148c100812302b6 0x193a099c5090002) (w 0x67c08181bd0346 0x1c00081dd0a46 0x135c231835c8207 0xa7c081851500b2)))))) (q (q (q (q (q (w 0x10c297803709da 0xb3a081c1230266 0xd8c297412388ae 0xe0421e844a8267) (w 0x13b427f81d10dc2 0x104099415b87fe 0x14240a3815a83bb 0x13b428a85470b06)) (q (w 0xc6419b82ce82b7 0x18a20fdc5cf0636 0x19ac06a81290bfe 0x15741e042118676) (w 0xa9c19d866b0422 0x20c31f42138b9e 0xde41558009042b 0xcec0bc81dd0426))) (q (q (w 0x148a109c1330b9e 0x2fc061844902b6 0x20c2d280430c1a 0x7742e7800900ce) (w 0x56e0bc82130ca2 0x13fc28a81db0aa5 0x1ba42a3854f0a12 0x30c29186130892)) (q (w 0x1694021860d014a 0x84c32880670106 0x173c0ad833d063a 0x21c13081fa8107) (w 0x4cc0ee80830012 0x175c0d0408387e2 0x15c18185c901d6 0x28418b86c9059e)))) (q (q (q (w 0x8440628043013e 0xcec307839106fa 0x20c2e782af03ba 0x11ec12584be80af) (w 0x14220adc69b04be 0x13b42a785830862 0x10c00484490a2a 0x15bc06180a503ba)) (q (w 0x56c3268523007a 0x20c2e782af00ae 0xac03f81fc83b7 0x27c050869d020a) (w 0x76c12f8043074e 0x15bc32680bf007a 0x173c15781dd02b6 0x4cc1f880570106))) (q (q (w 0x95c13183128057 0x2a405984da80af 0x416015841e8107 0xd82099c27704c9) (w 0x101c2a541db8982 0x7ee02c868e83bb 0x13020fec02b0cc5 0x76420d42118056)) (q (w 0x76612a802b00ea 0x84e05b80b309cd 0xac29481db0a79 0x85e015849683b7) (w 0x14da11cc02b0aad 0x1482128c527053a 0x92212ec5af0c2e 0x88c354425f8766))))) (q (q (q (q (w 0x99605684e48447 0x9ae20684110a41 0x2d610980b50a39 0x13b213bc1af0b05) (w 0x16b42a742798542 0x7760ee854e84f7 0x134a13ec1070011 0x30c1bf42838056)) (q (w 0xac25642878572 0xecc1a5861c851f 0xa8e01582ee853b 0xdb2152c02b06e1) (w 0xac18642a78056 0xade015830a8553 0xdba15cc02b0611 0xac17a42bd8056))) (q (q (w 0xb0601582f0857f 0xa12161c02b061d 0xac14442858056 0xb36015863c8513) (w 0x1012167c02b0c55 0xac24042d38056 0xb6e01584d685af 0x12e2170c02b09a9)) (q (w 0xac1ed42eb8056 0xbbe015855885db 0x156a178c02b0d81 0xac2bd42f38056) (w 0xbe6015841a85eb 0x1322180c02b0aa1 0xac17d43058056 0xc26015835e85f7)))) (q (q (q (w 0x19ca185c02b0f11 0xac3cc430d8056 0x60158000861f 0x7ba03cc02b00f1) (w 0xac01941ef8056 0xc5601587a48067 0xbe2015c02b0205 0xbfc22c410380ea)) (q (w 0x3f417a42f985fa 0x9fc1bf40fd84aa 0xbf61df86d085eb 0xb4a0c5c0850315) (w 0x80418542ff889e 0xc7e05f86fe8617 0xa3a190c0210a41 0xb24161432f8592))) (q (q (w 0xcd61c084908587 0x9ac29f840f0a39 0x9ec34985f884d7 0xf441c982490086) (w 0x161c19d824103ca 0x9742da82af0c1e 0x1ac15f424184f6 0x10942ca82090126)) (q (w 0xbc423c8473089e 0x100427f81d100ea 0x2941a4831d0a46 0x4fc11585390ade) (w 0xcec31b8245099e 0x9ec3078587068e 0xb2412e85b5055e 0x9ec307833b0a72)))))))) (q (q (q (q (q (q (q (w 0x71a035c25d0b6a 0xfd403585150b3e 0x9041d986370462 0x183c2c383470676) (w 0x9742da82af04f6 0x8c09b810e80d7 0x18dc12284cf00d6 0x161c12083bf0766)) (q (w 0xabc307833b068e 0x1ae13d85b504ba 0xb0a049c0430c25 0x13643b0422b849e) (w 0x5c406980090da6 0x10404f8043062e 0x92c1e883bf0b92 0xdf4121862704ba))) (q (q (w 0x1ac13d833b048e 0x91c130833b0c42 0x1adc2da806b04f6 0x894121825d03e2) (w 0xdf20f8c06b04f6 0x166c2da82af013e 0x96411482df0daa 0x97413d81f100d6)) (q (w 0x5e402a80088463 0x9742da833b0c66 0x8ca0bcc27b0462 0x9742da82af03e2) (w 0x9740c2862e8463 0x96c355825c8467 0x8cc118806b04f6 0x8c40bc81f104f6)))) (q (q (q (w 0x5e62da874500d7 0x1ac15982b104d5 0x161c35b828683e3 0x5e42da833b00d6) (w 0x1ae12e827b03e2 0xea432d41798a5e 0x151c0bc82f70cd6 0xb7c35582570a72)) (q (w 0x9ec03582e5044e 0x7c619d868882f3 0x11c4335831d0571 0x196c16484690752) (w 0x7c429c82550d0a 0x14bc2da82f704f6 0x1a1a0f8c54700d6 0x1aac0f84231868e))) (q (q (w 0x16d40bc827b0462 0x195c151417984ba 0x30c14383de83e3 0x9061a484cc8467) (w 0x1712123c57907bd 0x1b140fc80d10d9a 0x9d412b83b30cca 0xc4c2f7872b06f2)) (q (w 0x16d429c82410676 0x9260bc806b04f6 0x96612e82c50592 0xcd212dc25505d5) (w 0xe641d483d10716 0x11d424e825d0702 0x151c12c82550572 0xc742c38377085e))))) (q (q (q (q (w 0x5e412e824700d6 0x98629c85b504f6 0xe6424f84630509 0x151c1d482550702) (w 0xde42fd83f70522 0x5e412e85b504c2 0x1152130c53904f6 0x12dc1bc85750522)) (q (w 0xe0412d83dd063a 0x5e403586590a8e 0x9742da823104b2 0x9841f2853904f6) (w 0x123c24980e68463 0x8fc12984b70442 0xe140f884b507ba 0xd720f8c381045a))) (q (q (w 0x1a8c10442218aea 0x13b434f806d0976 0xa8c1f181870a46 0x113423684b7057e) (w 0x8b41c081f10442 0x9641e383ed0802 0x97412380a50466 0xea42da827b02f2)) (q (w 0x17ec1fb81cb0a8e 0xa4416a82e30c52 0xcec12483790e56 0x5e412e8231060e) (w 0x1ac29785b504f6 0x1b6082820e80d7 0x8520bcc2c9056d 0x82a0c3c2290b36)))) (q (q (q (w 0x84c28e41f185fe 0x9d431a42098f52 0x1ae410e420b8742 0x12a107c1f50d42) (w 0x1ac18042138192 0x8862ba82e0842b 0x4040f181590ca5 0x56624e82e08203)) (q (w 0x7ba118c3250551 0x1d411841ef8b7e 0x1d40e883048463 0x161c1ba824c8467) (w 0x74410a423f86ee 0x772056c207015a 0x77210ac37d0692 0x158c2a242478676))) (q (q (w 0x144c08680750746 0x72c0f383f5027e 0x35c0d5821b043e 0xdf4107850700b6) (w 0x14dc1bf805b0bfe 0x13f40ee805b02aa 0xa441be8215048e 0x14fc062853f00d6)) (q (w 0x5fc386415580d6 0xfc2cf420f8076 0x152419584fa842b 0x5660ac839c848f) (w 0x92606883bf0b89 0x1c04584d90ba5 0xe1c078856a8117 0x936085870481e3)))))) (q (q (q (q (q (w 0x14aa12cc50304fd 0xb0212dc527029e 0xa0c2ca82cf00ca 0xbe017853480cb) (w 0xb6c100c2010a45 0xb24017425d80d6 0xc9411c402f87c2 0x142c16e852684c3)) (q (w 0x804200800084d7 0x9ee02182758a12 0x19ac1e9873306f1 0x14ba142c227044a) (w 0x1bc406b427b84f6 0x16c06380d6850f 0x16cc0ee80cb003e 0x90c1018636803f))) (q (q (w 0x13c1a3858707ea 0x86c2c282ab06fa 0x17dc145869c818f 0xb9c17281dd0c82) (w 0x1cec06382270c5a 0x16cc0d580d10b0a 0x14bc2d980c503ba 0x31400940c78002)) (q (w 0x16cc1a2833b0556 0x3142c5401383ba 0x16cc0ee843b0026 0x35c062805a8027) (w 0x14bc2d981dd0026 0x16c2009c0c70002 0x12c06b40c7818a 0x9fc22881690a76)))) (q (q (q (w 0x15bc1be869b02b6 0x42d882af018e 0x16c4000404b8026 0x1742bb80c9018f) (w 0x1412025c0130096 0x2f60fb80bd0b72 0x32e008871100bd 0x11c00a80170bbd)) (q (w 0x75c048807100e6 0x32c0ba84a30372 0x10cc21b857f0842 0x5bc2768547025e) (w 0x2943538219027e 0x5606b81830022 0x8ec0a181770ced 0x1074246812d0366))) (q (q (w 0x122c250849b0872 0x36407683d30752 0x5e1c080e5078e 0x64002800d0eb5) (w 0x34c1eb80f7055a 0x11dc0ef400d82da 0x128c0c384450a72 0x17c28a81750302)) (q (w 0x5c0068393030a 0x151c28a86cf09da 0x18140e5816d01a6 0x145427f8205002a) (w 0x4405e81c10a12 0x1a43ad400d8eb2 0x56069800501c2 0x7941de8393030d))))) (q (q (q (q (w 0xa2c14683d507ae 0x660af8054802f 0x5d421a83330341 0xb240db84410886) (w 0x5c00c853300ea 0x170c00a858f0142 0x9ec302816d0396 0x4c28780010022)) (q (w 0x28437b858e802b 0x35c3a4804101d6 0x1d6400684f9002a 0x4413d80bd0a12) (w 0x4c02581c10b06 0x36009804b0136 0x13c1be86b70b0d 0x31400ac2af0b0a))) (q (q (w 0x14bc009804b001a 0x35c0cd85c0801b 0x16c200bc1a90356 0x406b80170136) (w 0x1d2a00bc1a90356 0x5c06380198e7e 0xecc0ff404782c6 0x34414380010b62)) (q (w 0x11e0b1804701a6 0x34c02e83b3050d 0x9141aa404b82c6 0x133c1ca82250b92) (w 0x12c00c8139055e 0xabc06483d50252 0x5c2d1821f008e 0x4c00681630a5e)))) (q (q (q (w 0x4e2d98000801b 0x57434b81370b51 0x40ee810108be 0x5e00681010eb2) (w 0x35c38480c50139 0x77400f800b0356 0x7740f387650002 0x5c009800d0002)) (q (w 0xba4188834e8017 0x1cb41d983a1012e 0x168c08986470d1a 0x71406b80270352) (w 0x26c30286970b52 0x3429780c703ce 0x340f080c50016 0x53c28d400b8016))) (q (q (w 0x7c035400d8a3e 0x661a08686802f 0x7ea00fc0770375 0x4403540278816) (w 0x11e2dd80568023 0x12f202ac32b03b1 0x164184405780b2 0x17e02c80fc80bb)) (q (w 0x12a038c0590159 0x52c035404b81a2 0x246142819680e7 0x26e103806b0419) (w 0xc52046c08d0131 0x8c409a4099881a 0x13b204ec45d08e2 0x27412a830d0182))))))) (q (q (q (q (q (q (w 0x12436e409d84aa 0x12c078825f0742 0x37c22f81f70222 0x35c0d5860502c2) (w 0xa040b187150e92 0x31c00080110016 0xea43be845c8097 0x641c085f50e06)) (q (w 0x151c04e85390502 0x145402585090382 0x406380110a82 0x1c0a00cc4ed0016) (w 0x4fc097843708c6 0x150400584ed0032 0x145413b85090802 0x31c02581c10002))) (q (q (w 0x31c00080110182 0x2760f385e68033 0xe8404b83110445 0x7a433283b3053a) (w 0x27406b869709a2 0x12c00c81e70c0a 0x4c00080c70022 0x4406286828023)) (q (w 0x772009c00103ba 0x63c0094019812a 0x77419c83370452 0x4e00880010676) (w 0xc4400480690c19 0x4342d283a704c6 0x9640be816902c6 0x114c1bf85770032)))) (q (q (q (w 0xcec0ee8013066e 0x4406280110002 0x12e06280108027 0x1f42d385d90329) (w 0xe54364804702ce 0xb7c1138623060e 0xdec2bb801902fa 0x40ee804b0d02)) (q (w 0x552023c0110026 0x1aac12b409584f2 0x13c34082b505be 0x5c39e8596812f) (w 0xdec02d8623012e 0x40058281009e 0x3140098011008e 0xc9c21440138022))) (q (q (w 0x95408140478652 0x13e280854909de 0x13fc2a385ed00a9 0x54a027c12b009e) (w 0x13fa02ac04b0aee 0x13a04bc53900ea 0x82a027c515048e 0x14ec0b583cf0502)) (q (w 0x25c2b1804f0022 0x35c2c8813f0a2a 0x15dc03980190396 0x2ac00080130a72) (w 0x1584005804b00aa 0x6602580550aee 0x4400c821301ad 0x6602a804b0aee))))) (q (q (q (q (w 0x1c2c027c1dd0001 0x640f1821d024e 0x13a02ac04b024a 0x35c0d5821b03ce) (w 0x64025812500aa 0x16c0578010809f 0x12c00c800103ba 0x4c406e802c80ab)) (q (w 0x119418e8439084a 0xa040bd835d0c46 0x13fc03a84ed0802 0x86c0e580e500aa) (w 0xd9400b80950a2a 0x6ac10f813f0022 0x12c39d85090016 0x640098539009e))) (q (q (w 0x10ec2a3402d8002 0x874284813f00be 0xb406b81f50b32 0x77404a805b0a2a) (w 0x13c00080170a72 0xd94009804b0032 0x82000c00b0022 0x8841ae400b8442)) (q (w 0x4e0a384e68023 0xf4200bc5e3005d 0xed410583d50f2a 0xc6a00cc6590df2) (w 0xc02010c3190dd6 0xa5c196402d8c26 0x3fa017c2a7054a 0x6d40d9801b022a)))) (q (q (q (w 0x13e11e81188097 0x156035821103dd 0x7ac1fe81210e01 0x14dc0a7854480b7) (w 0x17c0a483ca80bf 0xa0c17085d10832 0x1c1c28485230402 0x49c1d4800100d6)) (q (w 0x1a4409081c302ea 0xa440f583fd077e 0x35434a85ff06f2 0x27c1bf405b80b6) (w 0x24c1e582910d36 0x1064006805f0072 0x1ac14182e10ba2 0x74140827b0002))) (q (q (w 0x7ac0e381c302ea 0x16c19d83a90242 0x1c240f580d50e16 0x7ac06a870a803b) (w 0x9ec197826a80bf 0x4c406e864a80e7 0x17840a4828f0552 0x17441508299001a)) (q (w 0x142400884770872 0x1ac16d82d30506 0x804284400d80de 0x36000800d0023) (w 0x14dc2838201065d 0x67409e8073001a 0xc740d7800100d6 0x1bc0e181750266)))))) (q (q (q (q (w 0x48402982d1038e 0xd140f5805f024e 0x74384805b0676 0x7ca006c1eb0bce) (w 0xb3c1778751064a 0x13fc05d84ec803b 0x9b4138839880a7 0x17e05484f880b7)) (q (w 0x5c2039c4630511 0x1962049c38701e2 0x104a04ac3b30cce 0xb1c3b4801b045e) (w 0xa2402d82370596 0x1154261838106c2 0xb8424e857504aa 0xb5a00dc2db08ee))) (q (q (w 0x53c2744017802e 0x184c036405b89ca 0x2e433482bc813b 0x9ec2008323053e) (w 0x28605f86b2813f 0x137c004809f0a1e 0x148c02c8037007e 0x1004015409f8076)) (q (w 0x2ae04f807b007e 0x2ac29e873700c1 0xa0405180bf0e4e 0x1ec183803b04f6) (w 0x18601d84b3013e 0x1dfc0c6813b0341 0x1842ce81990392 0xec01f871f07da)))) (q (q (q (w 0x400880590a2a 0x16601985408023 0x1b2030c07d0e85 0xdf2036c145034e) (w 0xbf42f3409f85ea 0x2c413040938126 0x19f431283028157 0x403540ad8766)) (q (w 0xd8423882d700d7 0x2c619d8316815f 0x2e60ea81770369 0x14e205dc06b05a5) (w 0x2f6035854708c2 0x424060c20f0391 0x2fc02c40c5842a 0x166035877f0e52))) (q (q (w 0x14e423182550511 0x19b41cd8029093e 0x55c11f80910752 0x3d4079805903da) (w 0x17540c980a301ae 0x8b407c81370276 0x6b406082350702 0x40bf819f00ce)) (w 0xfc01d82150012 0x3142a3827b0502 0x53 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,193),(5,576522880012501009),(6,139103321940141),(8,8389353535),(9,8264789916149141086255),(10,1139543211977072800),(11,8634058081591366238258),(12,9335137998014477090996),(13,4722848418613416288318),(14,4422075372045669932871609907396640),(15,10537296017),(16,120410080493714),(18,183632267444337),(19,11806479192865622130720),(20,12550791231),(21,84671388975201),(22,594263812443374558039622778912),(23,1010265462251925877840346210336),(25,131950388969569),(35,1824008982483238941),(37,6368939076971017257972522568499240),(39,47189460052425859396275059923991371802),(40,98416425255046),(41,10804756496),(42,70730204155719024734879770),(43,96718788228419618752167965),(45,13651644576714304405520),(46,436884901942657053),(47,1008892084880941089),(48,123709756276893),(50,542264285573855104045215383574),(53,129),(54,4722659250933439209504),(56,292766414593564689),(57,235850546364486),(60,4722659247634904252433),(63,57128644874321996278841478),(65,85771571175457),(69,8634062628076712738963),(70,14698373259),(73,76473450479729097831727248),(74,9335137998014678515918),(75,119857236893723),(76,4169401058206027333664),(77,11806208975238779502624),(78,594263812443374558039622746144),(79,1085491219214500000),(80,15100780691),(85,38689205305889984162021405),(86,139104396075225),(87,3948017612972643303450),(88,1139534415481421978),(90,123158188392481),(92,1414162722144362522),(93,3539006),(94,1053962164941479998),(103,222104838832168),(109,1918673077040152985610),(113,1080969473349263407),(115,13283268083316704215110),(119,119853277749277),(120,1139543212648169641),(130,27717009470),(142,14698152081),(145,8855450581309045489808),(167,203416832532530),(172,4722848421910810181674),(181,123709018407072),(185,120407261790342),(188,190221686366234),(197,129205167079563),(200,102815746965655),(204,102816350814342),(207,102816686661779),(222,846779544618745990),(223,10738679953),(224,1139543212647989422),(233,96718677547955175890878481),(237,4746638506656493238599231621021722),(248,4722659250934311747616),(254,562985691509030944),(260,1008911880117420065),(267,27717009467),(277,190229135450138),(281,4722776346173823598621),(284,4722803382616404246560),(288,139103322177693),(292,139104395591853),(294,129205234262155),(296,8855419053355559501905),(301,13651644576718465384498),(302,28724166703),(306,8043428983966091452445),(308,8634062628074497917066),(311,13429788193594314154028),(313,11806492703664504217632),(314,1425471),(318,842269349062525062),(321,28186771518),(334,1139543212648104124),(338,12987084341976047943712),(339,12987084341976316444704),(350,12987084341976316379168),(353,190221619118106),(358,4611978786491248934941),(359,4722803382616941117472),(364,13726043990878331502642),(365,28723642430),(368,28455206974),(374,940939013525417482114432458781),(375,4722803380417380991008),(377,576519580873637926),(380,224306882355276),(381,1585337444088905760),(384,4722659250934311682080),(389,508942496047685664),(390,1504255607157899281),(391,12987642854852979859488),(399,123707608768662),(400,12323506010706967789585),(422,37480832969660159670714408),(430,22415016015),(452,196819158687782),(456,132506252443793),(471,33853944816841031007174696),(472,1950117466483327023),(516,864776896872185889),(523,224853617901608),(526,3547451),(529,3514653),(534,13892731014),(538,3481903),(540,3547439),(548,128656753516691),(551,3547457),(552,121510599155912),(561,3514703),(571,3514715),(583,3481959),(590,3481963),(597,1135030266030686301),(601,1237130),(648,8265123242997524987979),(692,129758144053387),(695,1085491219751624864),(696,96718788228420168709439520),(697,3514721),(698,3481935),(704,10537361542),(719,12550627462),(722,14698152083),(741,15101173920),(744,3449203),(746,103366643630227),(749,8633918497494601515146),(763,1925259),(765,1139544862318485724),(769,16443400338),(772,120409074057386),(778,79169199677487),(783,7084401006900703273116),(792,9298244509318241820880),(818,1139543212648267957),(828,76473192009122789901680778),(830,1139543212648243401),(831,1058466322848366766),(843,102816351092904),(845,119310971953354),(846,1058456975590146186),(856,10738679955),(857,10738704531),(867,8633913992795529773222),(869,1058465773025312906),(875,1085481323207401670),(879,9298023808193931870364),(903,1433746),(906,139104395583661),(914,1139513522210095274),(917,1085491220020134100),(923,1835097),(951,1914089222441812010),(952,9799082118),(959,76169411027718040785748122),(974,128655343083563),(981,1523775)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2521109,get4 s2521109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2521109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xeba02cc06b05b5 0x1ac15240918236 0x31603582a68183 0xaf2063c06b07dd) (w 0x1ac2b840c980d6 0x34603582ce8197 0xa0a069c06b0209 0x1ac17040d580d6)) (q (w 0x37e03582ec81bb 0x9ca072c06b042d 0x1ac17740eb80d6 0x3ce03582f281db) (w 0xc0207ac06b0471 0x1ac17d40f780d6 0x3fe035830e81fb 0xca03cc06b00f1))) (q (q (w 0x1ac015403380d6 0x15e03580568057 0x192080c06b02b1 0x1ac005406580d6) (w 0x76035801c8017 0x8ca016c06b0059 0x1ac0f8410380d6 0xbe035802e820b)) (q (w 0x76a036c06b00d9 0x1ac04e410980d6 0x6e035801a813b 0x2aa00bc06b002d) (w 0x1dc104406b80d6 0x1de05280a30072 0x2ba055c0ef0a81 0x1dba008c0110656)))) (q (q (q (w 0x182057c0dd0702 0x2a427f4061817e 0x2ac27f40a98a46 0x2dc02f40ab81ea) (w 0x17c204851c80bf 0x2de195817880bf 0x1caa077c02b0a81 0x3d6112833b0cfa)) (q (w 0xd32086c0350ee1 0x44608d8149028a 0x1c002801f0089 0x3b41928250803f) (w 0x25433240ed81a2 0x9d401487aa812b 0x2ea02cc0590053 0x25400c40bb8052))) (q (q (w 0x35c34b87248033 0x34e01480d2812b 0x4c2021c0430a11 0xa409741138052) (w 0x26e014809a8233 0x34208dc0290599 0xa406a40d18052 0x37601480dc81ab)) (q (w 0x3da079c02901e5 0xa404c40f78052 0x40601481008133 0x2a032c02900c9) (w 0xa400e400b8052 0xb6014802c803b 0x1b2082c0290209 0xa4084406d8052))))) (q (q (q (q (w 0x276014809c8213 0x5a00dc0290035 0xa403540178052 0x2f601480bc80d7) (w 0x2ba055c0290155 0xa402a40af8052 0xa601480ec80ab 0x462076c0010a45)) (q (w 0x72c0824121828e 0x49e19d8664824b 0x162079c0d901e5 0x13ca039c22d00e6) (w 0x29e04184e1014e 0x142201bc0370a11 0xcc4064412d82ca 0xbe401740c98526))) (q (q (w 0xbe06481a5082e 0xb0a064c1090a65 0xe22084c5330a22 0x31a06cc1a101b2) (w 0x24602583d90122 0x6c41cd826f0201 0x105c25284bb05b2 0x3542e881cd039e)) (q (w 0x187c12481f8818f 0x3d607a8127053a 0x82080c24b0c61 0x21e003808704c6) (w 0x14542a780df0a71 0xfe01f850881bf 0x43a022c12b0089 0x41c284410f8256)))) (q (q (q (w 0xee01d8508820f 0x19e2093c12b0d39 0x1c54284412f8256 0x4ce38785088263) (w 0x19fa09ac12b0381 0x4ac03f41378256 0x4e60cf850880ff 0x22a09dc12b0bb5)) (q (w 0x4ac016408b8256 0x276095809c805b 0x1422049c12b0125 0x1b1c284413d84fa) (w 0x7e095801e8287 0x13da056c0ad0481 0x30c049412b84ca 0x27a049c2af002a))) (q (q (w 0x36a04fc2bb025a 0x145400480fb009a 0x44c08c8189022e 0xf4071809d005a) (w 0x10e407680410072 0x13602180010176 0x1acc095822b024d 0x28c0378009014a)) (q (w 0x4dc25980390082 0x16423b80a501da 0x13404ec03d0086 0x38c3ce8118809b) (w 0x10e402680010072 0x312026c0430176 0xc9403a806b009e 0x108c0e8805d00ae)))))) (q (q (q (q (q (w 0x34c22580590ae6 0xac29c858109fe 0x3b40218137009f 0x4d42a1405d8a2a) (w 0x153a035c4e703a6 0x1ac04984ed03a6 0x112c28a803900ba 0x134021800101a6)) (q (w 0x484276405d81da 0x10e401c806b8f3a 0x10c02e80ed0176 0x19c03b40438082) (w 0x10a02ec0410012 0x4042284075813a 0x15bc00a837d0d36 0x1d401e805d055e))) (q (q (w 0x40268043014a 0x10e01f8008802b 0x13b2026c07109fd 0x2e00a852f0016) (w 0x47202ec54b006e 0x7c3b840758186 0x13fc01a8077802a 0x3b4185851503a2)) (q (w 0x152a02ec54b00ba 0x150202ec05d0016 0x27601a80338066 0x27402e80010169) (w 0x242d28266813b 0x542e585f7024e 0x27401a805d014a 0xec42a3405d806e)))) (q (q (q (w 0x3b40a480bb0a2a 0x2e005805d006e 0x152a02ec00100bd 0x504017400b8016) (w 0x148a013c1fd004e 0xa7c029402f809e 0x19403180a30a5e 0x11f403e808f0182)) (q (w 0xec0b9404f81a6 0x402780cd007e 0xdc39b8541002a 0x40178514809f) (w 0xbe027803f0a82 0x14bc2a7806d004d 0x15cc013c5150a46 0x34c225800104ba))) (q (q (w 0x150400a800b026a 0x444065404f805e 0x3ac1ce80c704a6 0x1e741c080af00da) (w 0x1454291852f0a8e 0x2c1e3800107da 0x37424e80d30896 0x9742b98027002a)) (q (w 0x54069844b0002 0x40358522804f 0x13c013854080a7 0x1dc04f4027805e) (w 0xbe06180350016 0x145429c809702f1 0xc7402c8477005e 0x9c005839100ea))))) (q (q (q (q (w 0x151c0798142805f 0x2c00080f50262 0x24414a835c809f 0x240ba806701b2) (w 0xe5c01f80870096 0x54297800b078e 0x107428a80e5098a 0x37424785750176)) (q (w 0x39c14d835c8097 0x153c02585470702 0x105c1168495009e 0x5440a681a3034a) (w 0x4142ba848f027e 0x14bc1e380dd00e2 0x74401784ed002a 0x9c005806109fe))) (q (q (w 0x132025c51501da 0x13b40258061028e 0x9c01780ed0a2a 0x13e35981328097) (w 0x11a030c027017e 0x151c05e801b0536 0x4540748019019e 0x40c038805701be)) (q (w 0x131420e84770172 0x16404b84ff0896 0x2c03080d30176 0x14bc00085230a2a) (w 0x13b40258539002a 0x2b4029401b805e 0x2ec0fe84390a9e 0x51c28a80270016)))) (q (q (q (w 0x4291802f09da 0x13b40a3804d0036 0x400d85150a46 0x294027401b805e) (w 0x20a017c05d004f 0x9c076802f013e 0x2e00d80a50016 0x13b2013c10d0169)) (q (w 0x7c07680b3021a 0x2a4005801b002a 0x42c005c0010036 0x6e044800a802b) (w 0x2a017c0850015 0x204005404780f6 0x1360e3800a8097 0x2a027c1c90015))) (q (q (w 0x167c0054053820e 0x176224800a80af 0x2a030c12f0015 0x23400540638baa) (w 0x1ae03f800a80cb 0x2a036c1bd0015 0x1dfc00540718272 0x1de09d800a80eb)) (q (w 0x2a03dc18b0015 0x22c005407d8322 0x206126800a80ff 0x2a006c00d0015) (w 0x4f400540858c12 0x22e18f800a8113 0x2a046c1990015 0x26427a400b812a))))))) (q (q (q (q (q (q (w 0xfc01540298052 0xbc0258042811f 0x232047c08f0087 0x23c2a0403b8076) (w 0x72c07c804c811f 0x13cc00885248123 0x4628f85190a36 0x16423b831d02f1)) (q (w 0x68c0928062812b 0x22c03885230106 0x402984b30112 0x13c01f808f006e) (w 0xde021803f0076 0xee29280b70a35 0xfe06e84350231 0xfa021c04700bd))) (q (q (w 0xd4071802d0122 0xb601b80330a46 0x11c2a087370051 0x1042a5802d0036) (w 0xb4017804b0012 0x29435880268053 0xa601480278086 0x35c03a804901e1)) (q (w 0x214035811f019a 0x1b43588067003e 0x7e01b8009011a 0x14ba016c07309c5) (w 0x164231802d061a 0x1401a8021049e 0x7e0148087003e 0x1642b9801901fd)))) (q (q (q (w 0x7e2a08029003e 0x8603f806504d1 0x1392016c01f006e 0x96c2a3829f029e) (w 0xd742a080d50ba2 0x35423185d104b6 0xd403b817500b2 0xb401b80ef0006)) (q (w 0x14403b401f803e 0xce0a3805a805b 0xfc015801301d9 0x23401c804f01f2) (w 0x10400f8037007a 0x1cdc0684013803e 0xa400c84ab0a82 0x7e009801b008e))) (q (q (w 0x1642b980fd0191 0xd9c01a801c8053 0x42429e401d8156 0x11dc02b8029003a) (w 0x11c037801f00b2 0x15a00ec0130036 0x9c009801d0082 0x30c05140138002)) (q (w 0xdc04384b3008a 0x30c0df401d8026 0xc84270401f8026 0x2040e580f70a32) (w 0x38c02c84630012 0x15a2013c0370032 0x1ec04086df0252 0x7c0138009002a))))) (q (q (q (q (w 0x9c0038044804f 0x7601b801d003e 0x2400ac01500f9 0x7405f808b0d66) (w 0x38c01f401d8026 0x1ac03a8093004f 0x13c050806701f2 0xf4046806d0012)) (q (w 0x4c01b801d0072 0xa60618044803b 0x5d4015c03301ed 0x8c026804f0396) (w 0x3542e885230042 0x46a018c031006e 0xce2a784ff0c2a 0x2600e80310011))) (q (q (w 0x2400380290d61 0x10b4003c013006e 0x1e00e800700ba 0xcec30185fb0245) (w 0x3e436540098162 0x2400c80e3007e 0x7601985228013 0xd400280030012)) (q (w 0x1c034808b0082 0xaa002c0370026 0x5d4291804d0396 0x17440068061021e) (w 0x14010801d01aa 0xd403480410116 0x4c01b80070006 0xdc00a80448007)))) (q (q (q (w 0x29400f80a3001e 0xf42002c0010006 0x90c12586d7073e 0x9c157856f02d6) (w 0xf4028804f01f2 0x3c0098037000a 0x400180a50146 0x8c03e4005803e)) (q (w 0x7c051800f008a 0x40018037014a 0x28c007802c800f 0xc0528007007a) (w 0xe01b80050002 0x1e01a800580ae 0x97423180250a95 0xc00d80370032))) (q (q (w 0xec2794009800e 0x2412e84770066 0x1bc01b8007014e 0x26001801b008e) (w 0xc00d806f00a9 0xfec04a8538801f 0x6840ba801707ca 0x1e404d81a30396)) (q (w 0x113c00784ed028e 0x1a400580e10176 0x4c006810f000a 0x2400d802f00de) (w 0x11c00380a7006e 0xcc008400b8006 0x1bc00d8047014e 0xdc00480070016)))))) (w 0x12000c0010006 0x10082 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h60 h61 h71 h76 h79 h91 h95 h97 h111 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u91 Z3051 91) 123) 127)
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u107 := (R u127 (R u123 (R u91 Z3063 91) 123) 127)
  have u12 := (R (R (R Z3938 u60 60) u76 76) u124 124)
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u43 := (R (R (R Z4122 u60 60) u107 107) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have u51 := (R (R (R Z4156 u60 60) u115 115) u124 124)
  have u57 := (R (R (R Z4165 u60 60) u121 121) u124 124)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2521109 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u63 Z1562 63),(R u63 Z3236 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u79 Z656 79),Z1958,Z3760,(R u79 Z656 79)⟩,⟨Z1051,(R (R (R Z2272 u76 76) u107 107) u124 124),Z3960,Z1051⟩,⟨(R (R Z1286 u81 81) u121 121),(R u57 (R u51 Z2499 51) 57),(R (R Z1286 u81 81) u121 121),(R (R Z1286 u81 81) u121 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3397,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u79 (R u71 Z755 71) 79),Z2021,Z3809,(R u79 (R u71 Z755 71) 79)⟩,⟨(R u82 Z1109 82),Z2331,Z4075,(R u82 Z1109 82)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R (R Z2747 u113 113) u119 119) u125 125),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩⟩,⟨⟨(R u79 (R u71 Z344 71) 79),(R u98 Z1826 98),Z3593,(R u79 (R u71 Z344 71) 79)⟩,⟨(R u79 Z811 79),Z2061,Z3866,(R u79 Z811 79)⟩,⟨Z1184,Z2363,(R (R Z4139 u60 60) u124 124),Z1184⟩,⟨(R Z1494 u95 95),(R Z2802 u114 114),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z1893,Z3684,(R (R Z509 u66 66) u76 76)⟩,⟨(R u91 Z951 91),(R u98 Z2148 98),Z3903,(R u91 Z951 91)⟩,⟨Z1216,(R u63 Z2396 63),Z1216,Z1216⟩,⟨Z1527,(R (R (R u57 Z2935 57) u59 59) u61 61),Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1627,(R u63 Z3267 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u79 Z660 79),(R (R Z1984 u7 7) u55 55),Z3764,(R u79 Z660 79)⟩,⟨Z1064,(R Z2297 u61 61),(R (R Z4032 u60 60) u124 124),Z1064⟩,⟨(R u18 Z1299 18),(R (R (R u51 Z2620 51) u55 55) u59 59),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z238 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3491,(R u65 Z238 65)⟩,⟨(R u12 Z789 12),Z2040,Z3827,(R u12 Z789 12)⟩,⟨(R u82 Z1120 82),Z2338,Z4105,(R u82 Z1120 82)⟩,⟨(R u91 Z1421 91),Z2753,(R u91 Z1421 91),(R u91 Z1421 91)⟩⟩,⟨⟨(R u71 Z388 71),(R u98 Z1837 98),Z3606,(R u71 Z388 71)⟩,⟨Z819,(R u57 (R u43 Z2076 43) 57),Z3875,Z819⟩,⟨Z1191,Z2371,Z4161,Z1191⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z2880 u55 55),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u91 (R u79 Z555 79) 91),(R Z1901 u97 97),Z3718,(R u91 (R u79 Z555 79) 91)⟩,⟨(R u18 Z981 18),(R u98 Z2160 98),Z3913,(R u18 Z981 18)⟩,⟨Z1223,Z2456,Z1223,Z1223⟩,⟨Z1533,(R (R (R Z3013 u114 114) u121 121) u124 124),Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1644,(R u63 Z3274 63),(R u71 (R u65 Z126 65) 71)⟩,⟨Z679,Z2011,Z3791,Z679⟩,⟨(R Z1074 u81 81),Z2311,Z4060,(R Z1074 u81 81)⟩,⟨(R u82 Z1323 82),(R (R Z2673 u50 50) u60 60),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u79 (R u71 Z328 71) 79),Z1779,Z3536,(R u79 (R u71 Z328 71) 79)⟩,⟨Z793,Z2046,Z3833,Z793⟩,⟨(R (R Z1154 u7 7) u55 55),Z2343,Z4113,(R (R Z1154 u7 7) u55 55)⟩,⟨Z1452,(R Z2779 u50 50),Z1452,Z1452⟩⟩,⟨⟨(R u65 Z446 65),Z1854,Z3620,(R u65 Z446 65)⟩,⟨(R u82 Z906 82),(R (R Z2115 u97 97) u121 121),Z3882,(R u82 Z906 82)⟩,⟨Z1199,Z2378,Z1199,Z1199⟩,⟨Z1503,(R (R Z2906 u119 119) u128 128),Z1503,Z1503⟩⟩,⟨⟨Z624,(R u34 Z1917 34),Z3735,Z624⟩,⟨(R u82 Z1009 82),(R (R u43 Z2193 43) u59 59),Z3945,(R u82 Z1009 82)⟩,⟨Z1229,Z2460,Z1229,Z1229⟩,⟨Z1539,(R Z3200 u61 61),Z1539,Z1539⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R (R Z1654 u95 95) u128 128),Z3335,(R (R Z189 u66 66) u76 76)⟩,⟨Z718,Z2017,Z3803,Z718⟩,⟨(R u18 Z1088 18),(R (R Z2326 u111 111) u125 125),Z4067,(R u18 Z1088 18)⟩,⟨(R u123 (R u91 Z1371 91) 123),(R (R Z2721 u55 55) u61 61),(R u123 (R u91 Z1371 91) 123),(R u123 (R u91 Z1371 91) 123)⟩⟩,⟨⟨(R u79 (R u71 Z335 71) 79),(R u34 Z1801 34),Z3543,(R u79 (R u71 Z335 71) 79)⟩,⟨Z797,Z2055,Z3840,Z797⟩,⟨(R u71 Z1161 71),Z2357,(R (R Z4131 u60 60) u124 124),(R u71 Z1161 71)⟩,⟨(R Z1473 u61 61),Z2788,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨Z455,Z1880,Z3641,Z455⟩,⟨Z917,(R u34 Z2125 34),Z3886,Z917⟩,⟨Z1210,(R u63 Z2385 63),Z1210,Z1210⟩,⟨Z1510,(R u57 Z2921 57),Z1510,Z1510⟩⟩,⟨⟨(R u79 Z646 79),(R u98 Z1937 98),Z3741,(R u79 Z646 79)⟩,⟨Z1023,(R u43 Z2228 43),Z3952,Z1023⟩,⟨(R (R Z1256 u17 17) u27 27),(R (R Z2482 u111 111) u128 128),(R (R Z1256 u17 17) u27 27),(R (R Z1256 u17 17) u27 27)⟩,⟨Z1547,(R (R Z3225 u125 125) u128 128),Z1547,Z1547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z1568 63),(R u63 Z3246 63),(R u65 Z24 65)⟩,⟨(R u79 Z657 79),(R Z1979 u55 55),Z3761,(R u79 Z657 79)⟩,⟨Z1057,(R (R (R Z2273 u76 76) u107 107) u124 124),Z4019,Z1057⟩,⟨Z1288,(R u51 Z2610 51),Z1288,Z1288⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u98 Z1735 98),Z3456,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z2028,Z3813,(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),Z2332,(R (R Z4077 u60 60) u124 124),(R u82 Z1113 82)⟩,⟨Z1394,(R (R (R Z2748 u113 113) u119 119) u125 125),Z1394,Z1394⟩⟩,⟨⟨(R u79 (R u71 Z346 71) 79),(R u98 Z1827 98),Z3594,(R u79 (R u71 Z346 71) 79)⟩,⟨(R u79 Z812 79),Z2062,Z3868,(R u79 Z812 79)⟩,⟨Z1185,Z2365,Z4140,Z1185⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z2804 u114 114),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z512,Z1898,Z3686,Z512⟩,⟨(R (R Z966 u81 81) u115 115),(R u98 Z2151 98),Z3906,(R (R Z966 u81 81) u115 115)⟩,⟨Z1217,(R u63 (R u43 Z2399 43) 63),Z1217,Z1217⟩,⟨Z1528,(R (R (R u57 Z2938 57) u59 59) u61 61),Z1528,Z1528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1629,(R u63 Z3268 63),(R u71 (R u65 Z115 65) 71)⟩,⟨Z663,(R u71 Z1988 71),Z3786,Z663⟩,⟨Z1069,(R Z2299 u61 61),Z4053,Z1069⟩,⟨(R u18 Z1302 18),Z2647,(R u18 Z1302 18),(R u18 Z1302 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1746,Z3495,(R u65 Z239 65)⟩,⟨(R u12 Z790 12),Z2042,Z3829,(R u12 Z790 12)⟩,⟨Z1129,Z2339,Z4109,Z1129⟩,⟨(R u91 Z1425 91),Z2755,(R u91 Z1425 91),(R u91 Z1425 91)⟩⟩,⟨⟨(R u71 Z389 71),(R u98 Z1839 98),Z3614,(R u71 Z389 71)⟩,⟨Z823,(R u57 Z2083 57),Z3878,Z823⟩,⟨Z1192,Z2374,(R (R Z4163 u60 60) u124 124),Z1192⟩,⟨Z1500,(R Z2883 u55 55),Z1500,Z1500⟩⟩,⟨⟨(R u12 Z568 12),(R Z1903 u97 97),Z3719,(R u12 Z568 12)⟩,⟨(R u82 Z997 82),(R u98 Z2161 98),Z3914,(R u82 Z997 82)⟩,⟨Z1225,Z2457,Z1225,Z1225⟩,⟨Z1535,(R (R (R Z3015 u114 114) u121 121) u124 124),Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1646,Z3317,(R u71 (R u65 Z127 65) 71)⟩,⟨Z694,Z2013,Z3794,Z694⟩,⟨(R Z1075 u81 81),(R (R Z2323 u111 111) u125 125),Z4061,(R Z1075 u81 81)⟩,⟨(R u82 Z1325 82),Z2692,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1796 u97 97) u107 107) u115 115),Z3538,(R u71 Z330 71)⟩,⟨(R u12 Z794 12),Z2047,Z3835,(R u12 Z794 12)⟩,⟨(R (R Z1155 u7 7) u55 55),Z2344,Z4124,(R (R Z1155 u7 7) u55 55)⟩,⟨(R Z1469 u61 61),Z2781,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨(R u65 Z449 65),Z1855,Z3632,(R u65 Z449 65)⟩,⟨(R u82 Z907 82),(R (R (R Z2116 u97 97) u107 107) u121 121),Z3883,(R u82 Z907 82)⟩,⟨Z1200,Z2379,Z1200,Z1200⟩,⟨Z1504,(R (R Z2907 u119 119) u128 128),Z1504,Z1504⟩⟩,⟨⟨Z626,(R u34 Z1918 34),Z3737,Z626⟩,⟨(R u82 Z1010 82),(R (R u43 Z2195 43) u59 59),Z3946,(R u82 Z1010 82)⟩,⟨Z1231,Z2461,Z1231,Z1231⟩,⟨Z1540,(R Z3201 u61 61),Z1540,Z1540⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z1655 u95 95) u128 128),Z3337,(R u1 Z211 1)⟩,⟨Z721,Z2018,Z3805,Z721⟩,⟨(R u18 Z1089 18),(R (R Z2328 u111 111) u125 125),Z4069,(R u18 Z1089 18)⟩,⟨(R u123 (R u91 Z1376 91) 123),(R (R Z2722 u55 55) u61 61),(R u123 (R u91 Z1376 91) 123),(R u123 (R u91 Z1376 91) 123)⟩⟩,⟨⟨(R u79 (R u71 Z340 71) 79),(R u34 Z1802 34),Z3560,(R u79 (R u71 Z340 71) 79)⟩,⟨(R u79 Z805 79),Z2057,Z3849,(R u79 Z805 79)⟩,⟨(R u71 Z1167 71),Z2358,Z4132,(R u71 Z1167 71)⟩,⟨Z1478,Z2789,Z1478,Z1478⟩⟩,⟨⟨(R u12 Z460 12),Z1881,Z3680,(R u12 Z460 12)⟩,⟨(R u51 Z924 51),(R u34 Z2128 34),Z3896,(R u51 Z924 51)⟩,⟨Z1212,(R u63 (R u43 Z2388 43) 63),Z1212,Z1212⟩,⟨Z1516,(R u57 Z2922 57),Z1516,Z1516⟩⟩,⟨⟨(R u79 Z647 79),(R u98 Z1942 98),Z3756,(R u79 Z647 79)⟩,⟨Z1037,(R u43 (R u12 Z2230 12) 43),Z3956,Z1037⟩,⟨(R u91 Z1262 91),(R (R Z2484 u111 111) u128 128),(R u91 Z1262 91),(R u91 Z1262 91)⟩,⟨Z1551,(R (R Z3226 u125 125) u128 128),Z1551,Z1551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1574 u15 15) u27 27),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u65 Z25 65)⟩,⟨(R u79 Z658 79),(R (R Z1982 u7 7) u55 55),Z3762,(R u79 Z658 79)⟩,⟨Z1058,(R (R (R Z2274 u76 76) u107 107) u124 124),Z4025,Z1058⟩,⟨(R u18 Z1290 18),(R (R (R u51 Z2615 51) u55 55) u59 59),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u98 Z1736 98),Z3458,(R u71 (R u65 Z233 65) 71)⟩,⟨Z777,Z2031,Z3817,Z777⟩,⟨(R u82 Z1114 82),Z2333,Z4078,(R u82 Z1114 82)⟩,⟨(R u12 Z1406 12),(R (R Z2750 u119 119) u125 125),(R u12 Z1406 12),(R u12 Z1406 12)⟩⟩,⟨⟨(R u71 Z349 71),(R u98 Z1828 98),Z3595,(R u71 Z349 71)⟩,⟨(R u79 Z813 79),Z2064,Z3873,(R u79 Z813 79)⟩,⟨Z1187,Z2367,Z4158,Z1187⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z2805 u114 114),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R Z1899 u97 97),Z3688,(R u43 (R u12 Z521 12) 43)⟩,⟨Z970,(R u98 Z2154 98),Z3908,Z970⟩,⟨Z1218,Z2435,Z1218,Z1218⟩,⟨Z1529,Z2965,Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1630,(R u63 Z3272 63),(R u65 Z116 65)⟩,⟨Z664,(R u71 Z1997 71),Z3787,Z664⟩,⟨(R Z1070 u81 81),(R Z2300 u61 61),Z4055,(R Z1070 u81 81)⟩,⟨(R u82 Z1316 82),(R u51 Z2653 51),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z249,(R u51 (R u43 Z1763 43) 51),Z3496,Z249⟩,⟨Z791,Z2043,Z3830,Z791⟩,⟨(R Z1151 u55 55),Z2341,Z4110,(R Z1151 u55 55)⟩,⟨(R (R Z1446 u76 76) u124 124),Z2757,(R (R Z1446 u76 76) u124 124),(R (R Z1446 u76 76) u124 124)⟩⟩,⟨⟨Z406,Z1850,Z3617,Z406⟩,⟨(R Z829 u76 76),Z2097,Z3880,(R Z829 u76 76)⟩,⟨Z1196,Z2375,Z4164,Z1196⟩,⟨Z1501,(R Z2884 u55 55),Z1501,Z1501⟩⟩,⟨⟨(R u12 Z575 12),(R u34 Z1906 34),Z3721,(R u12 Z575 12)⟩,⟨(R u82 Z1000 82),Z2166,(R (R Z3916 u60 60) u124 124),(R u82 Z1000 82)⟩,⟨Z1226,Z2458,Z1226,Z1226⟩,⟨Z1536,Z3177,Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z1649,Z3325,(R u12 Z146 12)⟩,⟨Z695,Z2015,Z3800,Z695⟩,⟨(R u18 Z1077 18),(R Z2324 u111 111),(R (R Z4063 u60 60) u124 124),(R u18 Z1077 18)⟩,⟨(R u82 Z1331 82),(R (R (R Z2697 u114 114) u115 115) u124 124),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u79 (R u71 Z331 71) 79),(R (R (R Z1798 u97 97) u107 107) u115 115),Z3540,(R u79 (R u71 Z331 71) 79)⟩,⟨(R u12 Z795 12),Z2051,Z3837,(R u12 Z795 12)⟩,⟨Z1156,Z2345,Z4128,Z1156⟩,⟨(R Z1470 u61 61),Z2782,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u65 Z450 65),Z1866,Z3633,(R u65 Z450 65)⟩,⟨(R u82 Z910 82),Z2117,Z3884,(R u82 Z910 82)⟩,⟨Z1201,Z2380,Z1201,Z1201⟩,⟨Z1506,(R (R Z2909 u119 119) u128 128),Z1506,Z1506⟩⟩,⟨⟨Z628,(R u98 Z1932 98),Z3738,Z628⟩,⟨(R u82 Z1011 82),(R (R u43 Z2196 43) u59 59),Z3949,(R u82 Z1011 82)⟩,⟨Z1235,Z2474,Z1235,Z1235⟩,⟨Z1541,Z3223,Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z1656 u95 95) u128 128),Z3339,(R u1 Z212 1)⟩,⟨(R u79 Z751 79),Z2019,Z3806,(R u79 Z751 79)⟩,⟨(R u82 Z1103 82),Z2329,Z4070,(R u82 Z1103 82)⟩,⟨(R u123 (R u91 Z1382 91) 123),(R (R Z2726 u55 55) u61 61),(R u123 (R u91 Z1382 91) 123),(R u123 (R u91 Z1382 91) 123)⟩⟩,⟨⟨(R u79 (R u71 Z341 71) 79),(R u34 Z1810 34),Z3589,(R u79 (R u71 Z341 71) 79)⟩,⟨(R u79 Z806 79),Z2059,Z3854,(R u79 Z806 79)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2359,Z4136,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1481,Z2793,Z1481,Z1481⟩⟩,⟨⟨(R u12 Z471 12),Z1886,Z3682,(R u12 Z471 12)⟩,⟨(R u51 Z936 51),(R u34 Z2132 34),Z3900,(R u51 Z936 51)⟩,⟨Z1213,(R u63 Z2390 63),Z1213,Z1213⟩,⟨Z1519,(R (R (R u57 Z2933 57) u59 59) u61 61),Z1519,Z1519⟩⟩,⟨⟨(R u79 Z648 79),(R u98 Z1943 98),Z3758,(R u79 Z648 79)⟩,⟨Z1038,(R u12 Z2236 12),Z3957,Z1038⟩,⟨(R u91 Z1264 91),(R (R Z2485 u111 111) u128 128),(R u91 Z1264 91),(R u91 Z1264 91)⟩,⟨Z1552,(R (R Z3227 u125 125) u128 128),Z1552,Z1552⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1606,(R u63 Z3266 63),(R u65 Z28 65)⟩,⟨(R u79 Z659 79),(R (R Z1983 u7 7) u55 55),Z3763,(R u79 Z659 79)⟩,⟨Z1063,Z2276,Z4030,Z1063⟩,⟨(R u18 Z1297 18),(R (R (R u51 Z2616 51) u55 55) u59 59),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1739 98),Z3488,(R u65 Z237 65)⟩,⟨(R u12 Z788 12),Z2039,Z3826,(R u12 Z788 12)⟩,⟨(R u82 Z1115 82),Z2336,Z4104,(R u82 Z1115 82)⟩,⟨(R u12 Z1411 12),(R (R (R Z2752 u113 113) u119 119) u125 125),(R u12 Z1411 12),(R u12 Z1411 12)⟩⟩,⟨⟨(R Z374 u7 7),(R u98 Z1836 98),Z3596,(R Z374 u7 7)⟩,⟨Z817,(R u57 Z2070 57),Z3874,Z817⟩,⟨Z1190,Z2369,(R (R Z4160 u60 60) u124 124),Z1190⟩,⟨(R (R Z1497 u95 95) u125 125),Z2859,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u91 (R u79 Z550 79) 91),(R Z1900 u97 97),Z3716,(R u91 (R u79 Z550 79) 91)⟩,⟨(R u18 Z974 18),(R u98 Z2157 98),Z3909,(R u18 Z974 18)⟩,⟨Z1222,Z2446,Z1222,Z1222⟩,⟨Z1530,(R (R Z2991 u50 50) u60 60),Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1631,(R u63 Z3273 63),(R u71 (R u65 Z125 65) 71)⟩,⟨Z671,(R (R Z2005 u111 111) u119 119),Z3789,Z671⟩,⟨(R Z1072 u81 81),(R Z2302 u61 61),Z4056,(R Z1072 u81 81)⟩,⟨(R u82 Z1319 82),(R u51 Z2654 51),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z261,(R u51 Z1765 51),Z3521,Z261⟩,⟨Z792,Z2045,Z3831,Z792⟩,⟨(R (R Z1153 u7 7) u55 55),Z2342,(R (R Z4112 u60 60) u124 124),(R (R Z1153 u7 7) u55 55)⟩,⟨Z1447,(R Z2776 u50 50),Z1447,Z1447⟩⟩,⟨⟨(R u1 Z417 1),Z1852,Z3619,(R u1 Z417 1)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R Z2114 u97 97) u107 107) u121 121),Z3881,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1197,Z2377,(R (R Z4167 u60 60) u124 124),Z1197⟩,⟨Z1502,Z2901,Z1502,Z1502⟩⟩,⟨⟨Z618,(R u34 Z1911 34),Z3733,Z618⟩,⟨(R u82 Z1007 82),(R (R u43 Z2191 43) u59 59),Z3917,(R u82 Z1007 82)⟩,⟨Z1228,Z2459,Z1228,Z1228⟩,⟨Z1538,(R Z3199 u61 61),Z1538,Z1538⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z1653 u95 95),Z3328,(R u12 Z158 12)⟩,⟨Z701,Z2016,Z3801,Z701⟩,⟨(R u18 Z1081 18),(R (R Z2325 u111 111) u125 125),Z4064,(R u18 Z1081 18)⟩,⟨(R u82 Z1332 82),Z2700,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),(R u34 Z1800 34),Z3542,(R u79 (R u71 Z334 71) 79)⟩,⟨(R u12 Z796 12),Z2054,Z3839,(R u12 Z796 12)⟩,⟨(R u71 Z1158 71),Z2356,Z4129,(R u71 Z1158 71)⟩,⟨(R Z1471 u61 61),Z2783,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨(R u65 Z452 65),Z1867,Z3639,(R u65 Z452 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2119 34),Z3885,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1202,Z2381,Z1202,Z1202⟩,⟨Z1508,(R (R Z2910 u119 119) u128 128),Z1508,Z1508⟩⟩,⟨⟨(R u79 Z645 79),(R u98 Z1936 98),Z3739,(R u79 Z645 79)⟩,⟨Z1021,Z2223,Z3951,Z1021⟩,⟨(R u57 Z1242 57),Z2476,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1542,(R (R Z3224 u125 125) u128 128),Z1542,Z1542⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z1657 u95 95) u128 128),Z3341,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u79 (R u71 Z752 71) 79),Z2020,Z3808,(R u79 (R u71 Z752 71) 79)⟩,⟨(R u82 Z1107 82),Z2330,Z4074,(R u82 Z1107 82)⟩,⟨(R u123 (R u91 Z1383 91) 123),Z2736,(R u123 (R u91 Z1383 91) 123),(R u123 (R u91 Z1383 91) 123)⟩⟩,⟨⟨(R u79 (R u71 Z343 71) 79),(R u34 Z1813 34),Z3591,(R u79 (R u71 Z343 71) 79)⟩,⟨(R u79 Z807 79),Z2060,Z3861,(R u79 Z807 79)⟩,⟨Z1182,Z2361,Z4137,Z1182⟩,⟨Z1490,Z2794,Z1490,Z1490⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z1892,Z3683,(R (R Z506 u66 66) u76 76)⟩,⟨(R u91 Z948 91),(R u98 Z2145 98),Z3902,(R u91 Z948 91)⟩,⟨Z1215,(R u63 (R u43 Z2394 43) 63),Z1215,Z1215⟩,⟨Z1520,(R (R (R u57 Z2934 57) u59 59) u61 61),Z1520,Z1520⟩⟩,⟨⟨Z652,(R u98 Z1948 98),Z3759,Z652⟩,⟨(R Z1046 u17 17),(R u12 Z2241 12),(R (R Z3959 u60 60) u124 124),(R Z1046 u17 17)⟩,⟨(R u91 Z1273 91),(R (R Z2486 u111 111) u128 128),(R u91 Z1273 91),(R u91 Z1273 91)⟩,⟨(R u63 Z1557 63),(R u63 Z3235 63),(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
