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
private def s2526287 : Store4 := (node (node (node (node (node (lf 548871) (lf 7852204085) (lf 6376087639) (lf 131951059927056)) (node (lf 12013756563) (lf 7084401006900703232156) (lf 9298240007367613317292) (lf 11677646894)) (node (lf 12953329809) (lf 58829979607051) (lf 3326211) (lf 15705350250)) (node (lf 8633913990596238000266) (lf 120410819158163) (lf 3440987) (lf 8633913990596238000266))) (node (node (lf 13356032135) (lf 4362543157) (lf 958565) (lf 15704342552)) (node (lf 31337759301641) (lf 96718788228420168508112928) (lf 1666395641519685682) (lf 128655343566906)) (node (lf 10773348927599370633250) (lf 6241787981) (lf 3326245) (lf 10773348927599370633250)) (node (lf 11142112670088899674150) (lf 48934106587207) (lf 3506539) (lf 11142112670088899674150))) (node (node (lf 15944059559947) (lf 103916399648923) (lf 7584161833) (lf 131951865233436)) (node (lf 120409073885339) (lf 1876181) (lf 7047159865) (lf 704579)) (node (lf 11342766215) (lf 1504253957957607494) (lf 3473723) (lf 11342766215)) (node (lf 35737416572945) (lf 52233044189267) (lf 3408249) (lf 35737416572945))) (node (node (lf 44533509398541) (lf 68723839311925) (lf 62129722712141) (lf 1335397)) (node (lf 8117288054694580748428) (lf 5973352521) (lf 1139544861982818492) (lf 827478)) (node (lf 1400875) (lf 132505178595529) (lf 3375433) (lf 1400875)) (node (lf 7084346957107568115856) (lf 68725718605853) (lf 3441023) (lf 7084346957107568115856)))) (node (node (node (lf 1204359) (lf 12685090997) (lf 14832771233) (lf 286744)) (node (lf 15944596496403) (lf 4362592303) (lf 13577380161132188794928) (lf 11677777966)) (node (lf 10805813393) (lf 129207314800843) (lf 3482023) (lf 16912449637)) (node (lf 4094042157) (lf 1744981) (lf 3244381) (lf 4094042157))) (node (node (lf 109962438189190) (lf 3825541145) (lf 2007269) (lf 10469269532)) (node (lf 84628054252200188107210760) (lf 106115489988768) (lf 7852679253) (lf 12885450816)) (node (lf 1417385) (lf 14832738507) (lf 3195179) (lf 1417385)) (node (lf 1360121175480811558) (lf 12617996333166656798742) (lf 3408241) (lf 1360121175480811558))) (node (node (lf 918828892453707914) (lf 103366643826858) (lf 59930565173323) (lf 11678277678)) (node (lf 14698111115) (lf 56630687948871) (lf 1693423835615526968) (lf 933955)) (node (lf 3825541159) (lf 114363102478534) (lf 3350935) (lf 3825541159)) (node (lf 106114751783081) (lf 12765570287405265141786) (lf 3539321) (lf 106114751783081))) (node (node (lf 10035389090458612408328) (lf 106115557187757) (lf 110016382146554406048989228) (lf 15704342563)) (node (lf 1319067) (lf 15638012103) (lf 778303) (lf 16107044950)) (node (lf 58827831894059) (lf 14027432081) (lf 3457359) (lf 58827831894059)) (node (lf 32439150206995) (lf 14832853205) (lf 9663873040) (lf 32439150206995)))) (node (node (node (lf 1335443) (lf 16443220149) (lf 14765654176) (lf 12885426200)) (node (lf 116560313417877) (lf 35738222010417) (lf 132506990739632) (lf 138550143057966)) (node (lf 319523) (lf 1053962173398221003) (lf 3522833) (lf 933990)) (node (lf 15906218155) (lf 14832804051) (lf 3408231) (lf 15906218155))) (node (node (lf 1155211) (lf 1531963) (lf 1612345848116297766) (lf 105563585773596)) (node (lf 50029725442059) (lf 680003) (lf 7852433461) (lf 12885729344)) (node (lf 1876141) (lf 14027432077) (lf 3457327) (lf 1876141)) (node (lf 96768768688294) (lf 48934106603545) (lf 3539313) (lf 96768768688294))) (node (node (lf 1695889) (lf 102816283967642) (lf 1630361895557480490) (lf 12886237248)) (node (lf 8043618171440365453450) (lf 113812943986823) (lf 14020102025498824900668) (lf 13825253454)) (node (lf 11879653543) (lf 62127843434569) (lf 3473729) (lf 11879653543)) (node (lf 132503030849681) (lf 120960977617098) (lf 3391869) (lf 132503030849681))) (node (node (lf 7674638256168252833928) (lf 139100906021045) (lf 132507057873069) (lf 933923)) (node (lf 1318945) (lf 14564270217) (lf 8658067521) (lf 15369715802)) (node (lf 102816082665643) (lf 8855378520966094717072) (lf 3359063) (lf 102816082665643)) (node (lf 11289920812058490978322) (lf 139103053766869) (lf 102264245534736) (lf 11289920812058490978322)))) (node (node (node (lf 1122439) (lf 1466535) (lf 1876069) (lf 14630469656)) (node (lf 1237139) (lf 96718788228421268288241712) (lf 64329148555315) (lf 119859250413626)) (node (lf 1368227) (lf 1053962173398212746) (lf 3178789) (lf 138554169589866)) (node (lf 12684992653) (lf 14564368533) (lf 3359083) (lf 12684992653))) (node (node (lf 1663115) (lf 11584834534455804051482) (lf 7584161895) (lf 10469810204)) (node (lf 12550643867) (lf 1745097) (lf 8658002009) (lf 131954281152576)) (node (lf 56628003282983) (lf 44535523139655) (lf 3195187) (lf 56628003282983)) (node (lf 62126769446959) (lf 5973385241) (lf 3473779) (lf 62126769446959))) (node (node (lf 1695879) (lf 68723839311931) (lf 129758144315562) (lf 1335382)) (node (lf 85837127663781805736230924) (lf 1646665) (lf 139104597410012) (lf 131955220676686)) (node (lf 15637815465) (lf 62127843385361) (lf 3195205) (lf 15637815465)) (node (lf 106114751733905) (lf 120410617757850) (lf 3539325) (lf 106114751733905))) (node (node (lf 14161191059) (lf 139101174472885) (lf 139104396091565) (lf 102266258800686)) (node (lf 35736342700049) (lf 50033081294923) (lf 3162371) (lf 14630666330)) (node (lf 129204361715851) (lf 63228026216531) (lf 3490135) (lf 129204361715851)) (node (lf 837768498751226002) (lf 16980353229) (lf 119856431841296) (lf 837768498751226002))))) (node (node (node (node (lf 548883) (lf 93091568025198314593337364) (lf 6376087631) (lf 9664610320)) (node (lf 14161240211) (lf 9298010295745849426076) (lf 1974385) (lf 119858445107246)) (node (lf 1319057) (lf 120410416455883) (lf 3350935) (lf 16108003440)) (node (lf 3288703019) (lf 14631469267) (lf 3473755) (lf 3288703019))) (node (node (lf 13745036271623) (lf 3825639449) (lf 1876195) (lf 16107044888)) (node (lf 48929945346057) (lf 106115557171377) (lf 1666395090623021106) (lf 131953878499386)) (node (lf 1384611) (lf 7315529805) (lf 3162407) (lf 1384611)) (node (lf 1360113478899417126) (lf 52232775721031) (lf 3539307) (lf 1360113478899417126))) (node (node (lf 24740957921293) (lf 103916399583387) (lf 132506789159081) (lf 10469916700)) (node (lf 12550627475) (lf 125358554317000) (lf 1693423836420964440) (lf 14630469699)) (node (lf 11745419399) (lf 1504253957890457670) (lf 3506491) (lf 11745419399)) (node (lf 62126769446929) (lf 12765570287955625001034) (lf 3424633) (lf 62126769446929))) (node (node (lf 44533509398537) (lf 68723839311917) (lf 68726792478765) (lf 1876131)) (node (lf 8117414157133615939732) (lf 99135754527527676485877768) (lf 1139544861982818492) (lf 1876054)) (node (lf 32438747504683) (lf 16174948559) (lf 3359055) (lf 32438747504683)) (node (lf 8855234388183685070992) (lf 68725718556701) (lf 3473791) (lf 8855234388183685070992)))) (node (node (node (lf 1335431) (lf 12416622741) (lf 14564335777) (lf 1335320)) (node (lf 46732801122323) (lf 4228341807) (lf 13577380161131920359472) (lf 128654538260526)) (node (lf 12953329821) (lf 120410416439435) (lf 3514795) (lf 16913309820)) (node (lf 7315365933) (lf 6241820755) (lf 3318163) (lf 7315365933))) (node (node (lf 1138699) (lf 12953526453) (lf 57731273482311) (lf 10940022812)) (node (lf 1269787) (lf 106115221553312) (lf 7852679221) (lf 113262583201856)) (node (lf 1482921) (lf 15906480331) (lf 3359023) (lf 1482921)) (node (lf 11879702699) (lf 12617996332616565440534) (lf 3441009) (lf 11879702699))) (node (node (lf 1187979) (lf 103366643826842) (lf 1630362445917470794) (lf 12482723875)) (node (lf 14698373275) (lf 47834057990151) (lf 2072701) (lf 16912449603)) (node (lf 7046766631) (lf 1712209) (lf 3375425) (lf 7046766631)) (node (lf 132503030849705) (lf 121510733439179) (lf 3187075) (lf 132503030849705))) (node (node (lf 82209907429036952849055752) (lf 106115557187741) (lf 110016824868412175078228012) (lf 15704809578)) (node (lf 1319063) (lf 14564335817) (lf 210015311609918) (lf 933974)) (node (lf 58827026554891) (lf 16174948553) (lf 3490127) (lf 58827026554891)) (node (lf 63225878454323) (lf 14832853197) (lf 85771570872336) (lf 63225878454323)))) (node (node (node (lf 89070240874630) (lf 1515699) (lf 14497218720) (lf 548888)) (node (lf 1237015) (lf 35738222010401) (lf 132506990543024) (lf 105565599039546)) (node (lf 352291) (lf 981897982156300426) (lf 3375385) (lf 16912449638)) (node (lf 12685025453) (lf 16443416787) (lf 3424615) (lf 12685025453))) (node (node (lf 10403029131) (lf 33539064487963) (lf 1612345848116068390) (lf 113260167282716)) (node (lf 50031738724379) (lf 811075) (lf 138554908639444) (lf 15369502784)) (node (lf 1876149) (lf 15906611405) (lf 3506479) (lf 1876149)) (node (lf 1450033) (lf 5973401673) (lf 3359091) (lf 1450033))) (node (node (lf 1433739) (lf 1548349) (lf 130307900137643) (lf 13825064995)) (node (lf 51129505521691) (lf 113263121064070) (lf 14020102025498824769596) (lf 15369617486)) (node (lf 12416524455) (lf 44535523123217) (lf 3522881) (lf 12416524455)) (node (lf 106114751766673) (lf 990912328639266970) (lf 3416479) (lf 106114751766673))) (node (node (lf 1204243) (lf 139100906021037) (lf 139104127639757) (lf 1335410)) (node (lf 18143888220177) (lf 15638012041) (lf 1056881) (lf 14630568026)) (node (lf 129205167038635) (lf 1728595) (lf 3408215) (lf 129205167038635)) (node (lf 12550840499) (lf 139103053766861) (lf 105562780467216) (lf 12550840499)))) (node (node (node (lf 1237127) (lf 1466519) (lf 827491) (lf 827416)) (node (lf 1237127) (lf 96718788228421268288241696) (lf 64329148424243) (lf 12483076154)) (node (lf 1400995) (lf 1679437) (lf 3195173) (lf 16107061360)) (node (lf 15906349229) (lf 16443482325) (lf 3391851) (lf 15906349229))) (node (node (lf 11476885643) (lf 11584834534455803985946) (lf 7047274569) (lf 15369207836)) (node (lf 14698127515) (lf 1876169) (lf 7852597337) (lf 12885835840)) (node (lf 56628003266567) (lf 52232104534087) (lf 3391797) (lf 56628003266567)) (node (lf 62125695688721) (lf 5973286937) (lf 3506547) (lf 62125695688721))) (node (node (lf 1695919) (lf 33539064504349) (lf 129207784521898) (lf 14630469667)) (node (lf 121508719763613) (lf 5973286983) (lf 139104597409980) (lf 13825359950)) (node (lf 12416524425) (lf 14027448525) (lf 3227973) (lf 12416524425)) (node (lf 132504104607913) (lf 1810525) (lf 3359103) (lf 132504104607913))) (node (node (lf 10403111059) (lf 106115557073053) (lf 139104127393965) (lf 105564793733166)) (node (lf 10805813393) (lf 58829979639883) (lf 3187075) (lf 138553095848026)) (node (lf 129205167022219) (lf 63227757748243) (lf 3539287) (lf 129205167022219)) (node (lf 1482805) (lf 14832738461) (lf 15369109520) (lf 1482805))))) (node (node (node (node (lf 9518817198302440800262) (lf 12416622771) (lf 6376054863) (lf 138548129792016)) (node (lf 14161436819) (lf 9298023808193998979228) (lf 13577380161132188991568) (lf 11677769774)) (node (lf 1581217) (lf 129206509478091) (lf 3416479) (lf 933989)) (node (lf 4094009387) (lf 14228807826) (lf 3490139) (lf 4094009387))) (node (node (lf 22541666230281) (lf 4362543145) (lf 1908965) (lf 933912)) (node (lf 48932092846089) (lf 106115490054320) (lf 2007157) (lf 12483182650)) (node (lf 1417379) (lf 7315628109) (lf 3211559) (lf 1417379)) (node (lf 1360121175547961386) (lf 12617996333166656897094) (lf 3244397) (lf 1360121175547961386))) (node (node (lf 95118293082253) (lf 102816351084699) (lf 128108407095464) (lf 138548935098396)) (node (lf 14698111123) (lf 1630279) (lf 1693423836420964408) (lf 1876035)) (node (lf 783718705347707014) (lf 14027448523) (lf 3522875) (lf 783718705347707014)) (node (lf 106114751783085) (lf 12765570287955625000986) (lf 3449251) (lf 106114751783085))) (node (node (lf 10035244966473436856328) (lf 68723839311901) (lf 68727060930637) (lf 835619)) (node (lf 8117414157133615939724) (lf 14027399367) (lf 1056863) (lf 835670)) (node (lf 58827831877675) (lf 14027448465) (lf 3408207) (lf 58827831877675)) (node (lf 8855301943827363070096) (lf 68725718491165) (lf 3506559) (lf 8855301943827363070096)))) (node (node (node (lf 1204363) (lf 16443187381) (lf 14765719760) (lf 11677319192)) (node (lf 46731190542357) (lf 1432179870104240174) (lf 132507057660081) (lf 131953073193006)) (node (lf 12953329809) (lf 129206509461643) (lf 3547567) (lf 15704342630)) (node (lf 11879686315) (lf 6241853525) (lf 3514795) (lf 11879686315))) (node (node (lf 2885902347) (lf 12953526441) (lf 57731273482279) (lf 95667980976156)) (node (lf 50029725442067) (lf 581699) (lf 8389566549) (lf 12885606464)) (node (lf 1876137) (lf 14832771277) (lf 3408175) (lf 1876137)) (node (lf 11879702695) (lf 1777753) (lf 3457393) (lf 11879702695))) (node (node (lf 1187975) (lf 103366643761306) (lf 1630362445917470762) (lf 12483584058)) (node (lf 120409073868947) (lf 56630151012359) (lf 68726792364093) (lf 13825130574)) (node (lf 3825606697) (lf 62127843434573) (lf 3408193) (lf 3825606697)) (node (lf 106114751783057) (lf 121510733373595) (lf 3219847) (lf 106114751783057))) (node (node (lf 11879587985) (lf 139101174472891) (lf 139104396091627) (lf 16107044899)) (node (lf 1269911) (lf 15638077641) (lf 1056893) (lf 16912449622)) (node (lf 58827831861259) (lf 14027399313) (lf 3539279) (lf 58827831861259)) (node (lf 63225878437907) (lf 16980353243) (lf 10939924496) (lf 63225878437907)))) (node (node (node (lf 1105927) (lf 1515687) (lf 63229100089443) (lf 13825064984)) (node (lf 47830433718291) (lf 35738221944865) (lf 132506722107568) (lf 113262180548666)) (node (lf 417827) (lf 1053955576194228362) (lf 3522841) (lf 131957099724906)) (node (lf 11879686285) (lf 14832836821) (lf 3457383) (lf 11879686285))) (node (node (lf 1269899) (lf 32439015923739) (lf 1612345298024710182) (lf 10469687324)) (node (lf 10537361555) (lf 11953940565911115726914) (lf 138554908639412) (lf 12885737536)) (node (lf 1026919682631073954) (lf 14832738445) (lf 3522863) (lf 1026919682631073954)) (node (lf 62125695688745) (lf 48934106505241) (lf 3391859) (lf 62125695688745))) (node (node (lf 1695883) (lf 35738222026805) (lf 129758144512202) (lf 13825761358)) (node (lf 51129237069837) (lf 13423403142) (lf 14020102025498287898684) (lf 13825261646)) (node (lf 15637749927) (lf 62127843434513) (lf 3547567) (lf 15637749927)) (node (lf 132504104607917) (lf 120960977617050) (lf 3441021) (lf 132504104607917))) (node (node (lf 5570453523) (lf 139100906021021) (lf 139104127639725) (lf 16912449571)) (node (lf 35736342732825) (lf 8560262142083443769480) (lf 1056833) (lf 128657491050586)) (node (lf 102816082649227) (lf 63227757764691) (lf 3424599) (lf 102816082649227)) (node (lf 12148170899) (lf 16980353237) (lf 113259361976336) (lf 12148170899)))) (node (node (node (lf 1368199) (lf 101167016493206) (lf 860261) (lf 1875992)) (node (lf 13745439023113) (lf 96718788228421268288176160) (lf 1666395641519816786) (lf 15369453626)) (node (lf 1466531) (lf 5436448843) (lf 3227941) (lf 138554572243056)) (node (lf 1433647) (lf 14832803989) (lf 3441003) (lf 1433647))) (node (node (lf 13624369291) (lf 11584834533905444192282) (lf 7047274537) (lf 10469818396)) (node (lf 120407060603027) (lf 1745101) (lf 7852597305) (lf 138551351017536)) (node (lf 10846892702916925472774) (lf 12322848423588720623686) (lf 3359035) (lf 10846892702916925472774)) (node (lf 35737416605713) (lf 14564360392) (lf 3252619) (lf 35737416605713))) (node (node (lf 927837190414745734) (lf 33539064438813) (lf 1941613) (lf 14631067738)) (node (lf 121508719730829) (lf 7047028807) (lf 139104597278908) (lf 138552290541646)) (node (lf 15637881001) (lf 132505178595533) (lf 3293509) (lf 15637881001)) (node (lf 132503030800529) (lf 51133398294557) (lf 3383707) (lf 132503030800529))) (node (node (lf 12013723795) (lf 139101174472877) (lf 8855504637150434525356) (lf 11677491246)) (node (lf 12953329821) (lf 50033081278475) (lf 3195139) (lf 1876070)) (node (lf 6862972516324592599178) (lf 63228026183699) (lf 3359067) (lf 6862972516324592599178)) (node (lf 7852171315) (lf 16980353181) (lf 9664512016) (lf 7852171315))))) (node (node (node (node (lf 1138823) (lf 12685058227) (lf 14832836769) (lf 10469212184)) (node (lf 7748434236364146507923) (lf 4362592315) (lf 13577380161132188991536) (lf 15369355310)) (node (lf 106113677893777) (lf 129207314784459) (lf 3449251) (lf 1876082)) (node (lf 7315234859) (lf 119860996235410) (lf 3539291) (lf 7315234859))) (node (node (lf 40133852274697) (lf 4362543129) (lf 1941733) (lf 16912449560)) (node (lf 84628054252200188107210772) (lf 106115490054304) (lf 8389566579) (lf 138550948364346)) (node (lf 1482915) (lf 14027432139) (lf 3162411) (lf 1482915)) (node (lf 1360121175547961382) (lf 12617996333166656897046) (lf 3375473) (lf 1360121175547961382))) (node (node (lf 918828891648401546) (lf 846779546229620890) (lf 1925227) (lf 11677319203)) (node (lf 12550627467) (lf 56630151028807) (lf 1693423836420833336) (lf 835651)) (node (lf 1384489) (lf 14027448519) (lf 3211583) (lf 1384489)) (node (lf 132503030849709) (lf 12765570287955624935450) (lf 3473785) (lf 132503030849709))) (node (node (lf 10035389081661512712200) (lf 106115557187765) (lf 68727060930605) (lf 1335398)) (node (lf 8117414157133615890572) (lf 14564270279) (lf 1056831) (lf 15704342614)) (node (lf 32438747488267) (lf 16174948557) (lf 3440975) (lf 32438747488267)) (node (lf 1466419) (lf 12839352759550854397980) (lf 3539327) (lf 1466419)))) (node (node (node (lf 1335435) (lf 12685058197) (lf 14765719712) (lf 12482723864)) (node (lf 116560313360530) (lf 1581121) (lf 132506990739664) (lf 11677876270)) (node (lf 1335331) (lf 129207314768011) (lf 3383707) (lf 16107044966)) (node (lf 12684992683) (lf 14564368595) (lf 3359079) (lf 12684992683))) (node (node (lf 5033517067) (lf 105565532881064) (lf 1612345848116297798) (lf 102265050841116)) (node (lf 32437539397643) (lf 614467) (lf 8389566517) (lf 119859653066816)) (node (lf 1482925) (lf 15906513101) (lf 3440943) (lf 1482925)) (node (lf 11745452199) (lf 5973401685) (lf 3482023) (lf 11745452199))) (node (node (lf 1433745) (lf 846779546229620890) (lf 1630362445917274154) (lf 12885426211)) (node (lf 120409073868939) (lf 56630687883271) (lf 14020102025498824900700) (lf 119860592590926)) (node (lf 7046897705) (lf 44535523155985) (lf 3440961) (lf 7046897705)) (node (lf 132504104607919) (lf 120410684874907) (lf 3375485) (lf 132504104607919))) (node (node (lf 14027202705) (lf 103916399665309) (lf 132507057873101) (lf 16107462768)) (node (lf 10738679958) (lf 15638143177) (lf 8658067569) (lf 14630559834)) (node (lf 90067113590792198824411146) (lf 16174948497) (lf 3162451) (lf 90067113590792198824411146)) (node (lf 11289668610479358230546) (lf 14832853149) (lf 95667175669776) (lf 11289668610479358230546)))) (node (node (node (lf 2617434119) (lf 1515671) (lf 15302680738) (lf 704536)) (node (lf 47830433718279) (lf 35737953509409) (lf 1085497268139327664) (lf 12482953274)) (node (lf 811043) (lf 1053962173263995018) (lf 3522845) (lf 15704408170)) (node (lf 15906250925) (lf 16443449557) (lf 3506535) (lf 15906250925))) (node (node (lf 1400971) (lf 11584834534455804051498) (lf 1908841) (lf 119857237147676)) (node (lf 10537361547) (lf 1679561) (lf 134705476960436) (lf 128655746220096)) (node (lf 1368103) (lf 1695823) (lf 3162419) (lf 1368103)) (node (lf 35737416622097) (lf 5973401625) (lf 3424627) (lf 35737416622097))) (node (node (lf 1433735) (lf 35738222026781) (lf 129758144512170) (lf 704547)) (node (lf 85837127663781805736280084) (lf 13826056326) (lf 139104127525053) (lf 128656685744206)) (node (lf 12416589993) (lf 62127843418129) (lf 3178821) (lf 12416589993)) (node (lf 132503030833297) (lf 120960977551514) (lf 3473789) (lf 132503030833297))) (node (node (lf 10134659219) (lf 106115557138589) (lf 139104396091597) (lf 16912769148)) (node (lf 35736342732817) (lf 1663051) (lf 8657969217) (lf 131956025983066)) (node (lf 129205167055019) (lf 63228026200147) (lf 3473751) (lf 129205167055019)) (node (lf 12550824083) (lf 14832803997) (lf 9664380944) (lf 12550824083)))) (node (node (node (lf 1630343) (lf 1515577) (lf 893029) (lf 835608)) (node (lf 31337759301653) (lf 96718788228421268019740704) (lf 1666395641519816754) (lf 12483084346)) (node (lf 1859747) (lf 6241755211) (lf 3309861) (lf 16912449650)) (node (lf 34637770743847) (lf 52232775721043) (lf 3457387) (lf 34637770743847))) (node (node (lf 13624500363) (lf 103916399648939) (lf 7584161865) (lf 128653330300956)) (node (lf 102814874558603) (lf 1876173) (lf 8657903705) (lf 13825065027)) (node (lf 11745435815) (lf 1504253957957607498) (lf 3391803) (lf 11745435815)) (node (lf 62126769446957) (lf 1794139) (lf 3375481) (lf 62126769446957))) (node (node (lf 1187857) (lf 68723570860061) (lf 68727060930667) (lf 1876003)) (node (lf 6936696433977169445004) (lf 4899528713) (lf 139104060407996) (lf 14630469718)) (node (lf 15637749897) (lf 14027448521) (lf 3342661) (lf 15637749897)) (node (lf 132504104607889) (lf 51133398229021) (lf 3408255) (lf 132504104607889))) (node (node (lf 14161207443) (lf 139101174472861) (lf 9298226494919463764140) (lf 113261375242286)) (node (lf 1319069) (lf 58829174300683) (lf 3293443) (lf 15704342629)) (node (lf 8633859947400709554314) (lf 102157552558725185994768402) (lf 3391835) (lf 8633859947400709554314)) (node (lf 4094107701) (lf 9298154428528259072156) (lf 128652524994576) (lf 4094107701))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c860dd81c30cf5 0x1c842f781b90be5 0xab4159842e8e43 0x44408b84308e47) (w 0x1c9617582c2822f 0x163a393c7210915 0x17742a5458f8bba 0x154e28685528e53)) (q (w 0x170a395c0ab0495 0x1cbe2a7872d8b8a 0x1cc62e185c50b55 0x70c14f47338916) (w 0x1cde2ee852a8e6b 0x130a39cc1a50b7e 0x176c275473b8872 0x17742df473d8a1e))) (q (q (w 0x1d062ee85da8e7f 0x1cec217858f0b7d 0x177429e47438872 0x165628485948e8b) (w 0x1d042df4747886a 0x1cec3a4c4eb0e83 0x14ae394852a8e97 0x1c923a6c30907a1)) (q (w 0x17742d3474f864e 0x122c3a9c5db0ea3 0x16f42d2475589d6 0x11ae090846b0a3a) (w 0x187a3abc7330e75 0x17942754759844e 0x1d7612b86408eb7 0x1c9a3afc28b0cf5)))) (q (q (q (w 0x5a40d247278872 0xa2414386788ec3 0x14de2e585368ec7 0x7c609081f10a32) (w 0x121a3b2c2590531 0x121a0dac1b50882 0x10e43b3c4c90e62 0xb0a3b4c4ed08be)) (q (w 0xb4e17282d306ba 0x1caa3b5c03908b1 0x64426d472b84a6 0x1d142a5476d831e) (w 0x1abc1f686bc8edf 0x1dce236848e8ee3 0x103c208838f0e9d 0x156a3bac3d707aa))) (q (q (w 0xf9c15a85890b7a 0x156e1b1841287cf 0xa722c4c6590025 0x16bc2b44777850e) (w 0x1dee0ed82aa8ef3 0x15aa3bec36b0825 0x14ce299856b8b1a 0x1dfe2e885d30a99)) (q (w 0x150a3c0c5dd0af9 0x174c29f450b8a16 0x142e28585848a87 0x173a32ec65d0025) (w 0x100437647838f02 0x19dc00947858df6 0x1e2632880128f0f 0x2dc326c64d0025))))) (q (q (q (q (w 0x140c2af478b816a 0xb0a3c6c521056a 0xfe41fa878f86be 0x1e3a3c8c40f0826) (w 0x1784275478f87d6 0xfe41fa82c28bc3 0x1e560cb82a88f27 0x1b3a3cbc27d09be)) (q (w 0x1b7a3ccc68300b6 0x1b3a3cdc403080a 0x14c23cec65d00aa 0x15440d385318a12) (w 0x1e861ad82c28f3f 0x1bc23d1c6b30d56 0x4a3d2c6e30802 0x32400946638cc6))) (q (q (w 0x196436f87a7818a 0x131a3d4c403080a 0x10a426c47ab8e5e 0x17142ba47ad884e) (w 0x15c62ee85708aeb 0xcbc26c47af8b7e 0x14d23d8c2c3096e 0x15d42b345358a1a)) (q (w 0x1ed61a083a90f67 0x1ede13e81c50551 0x17423dcc3f30585 0xfa416147bb8ba6) (w 0x1a440e281348f7b 0x1dd23dfc70b0cee 0x72434847c18f5a 0x196409a47bf8f7e)))) (q (q (q (w 0x10a426d46598dc6 0x19dc09a47c3884e 0x140c29046778e16 0x1543c445038242) (w 0x154029867e8a43 0x31c061865c8f8b 0x5dc0d847c78196 0x148629086aa8f93)) (q (w 0x1f2e06380c30025 0x1f3604c80c501dd 0x15fa3e7c5dd0ac5 0x1f462b9857f8ba6) (w 0xde41e247d3878a 0x10cc2ca85768fab 0x1f660ea82a88faf 0xca416147db84fa))) (q (q (w 0x1f761ad84110692 0x1f7e38883790de5 0x1f8612c82570c89 0x13ac14e87290bb5) (w 0x18f2394c2650bb7 0x1aea3f1c69f04ae 0x1a423f2c6af06f2 0x10ca3f3c62d04ca)) (q (w 0x192400947e98872 0x31420086ae8c93 0x1ea63d485210d5a 0x1ed635687b50d55) (w 0x125232ac6550025 0x4640a242d385a6 0x12441768444828b 0x16342f247eb8926)))))) (q (q (q (q (q (w 0x99c0f982488bcb 0xbac17784948fdb 0x1fc628485ac8fdf 0x1fce213832f0901) (w 0x16fc2ccc5dd0b31 0x1fde39884c88feb 0x6dc14f47f9890a 0x6dc3cf829e8ff7)) (q (w 0x16da3cfc4e909ca 0x17742d945b78b8a 0x1244197847e8b67 0x1776096815d092a) (w 0xf541ec83290629 0x1ffe0fb824a8ffb 0x942400c15703c1 0x1dfc14d48038426))) (q (q (w 0x824141480589a6 0x20262df84c8900f 0x170c26985070ba9 0x202e213847e8b87) (w 0x203624a849106ba 0x139422f84390ff1 0x814104824a8ff3 0x203e3dd85c0840b)) (q (w 0xa6c3b7c76f0471 0x9440c7817e9023 0x1643e588138496 0x172c27c481580aa) (w 0x4840028519102f 0x206e25484c69033 0x207634a80510be1 0x32c3e3804d0bf1)))) (q (q (q (w 0x208615586ae903f 0x124a411c5d30b69 0x7dc40a48258366 0x16d42e98590902b) (w 0x694295829c8b6b 0x13940db82590a57 0x13e4002482789d2 0x26400944f989f6)) (q (w 0x1eec2d444fb8136 0x20ae09b821c9053 0x14b2416c4a70941 0x20c629f882f8ba6) (w 0xa92419c2270c2d 0xf5241ac1db0506 0x3f415348378196 0x20ee1b082c29073))) (q (q (w 0x134a286c50d0a89 0xc2422a4545894e 0x47c2118416907b 0xec01e845a907f) (w 0xdc01c845a9083 0x202621c88089087 0x115a422c4390991 0x1d442b1484788da)) (q (w 0x212628485508ea3 0x2042425c4a509b1 0x204627484e504ae 0x16b614f88490b59) (w 0x2126252825309b9 0x13623fbc7f70915 0x1f2c0be484d88da 0x3bc01d805900b6))))) (q (q (q (q (w 0x92c0be47cb8236 0xfc61f887b8909f 0x212a3dcc397096d 0x167a425c49d08ba) (w 0x214e2a088518b5e 0x113242ac5d30b35 0xe12429c23b10a6 0x8b415248578726)) (q (w 0x216e20a845090b3 0x2176129845d09bd 0x166a42fc8330535 0x13a422881a5105e) (w 0x21861cd84de905f 0xdfc2ab85cb0add 0x414077437f856a 0x17a43fd86108adf))) (q (q (w 0x1b72431c0f10206 0x3143c34865894e 0xfa43c748678f0a 0x21a620784130f1f) (w 0x1922435c3630819 0x204a436c05900b6 0x1c2409c2510236 0x139439a42f185e2)) (q (w 0x125435c473589d2 0x69426481bb086e 0x18442f9867b076e 0x1394082810300b6) (w 0x21be2e0852d09d2 0x414438c05b0cf5 0x13940d981a5053e 0x3c42a6852d09d2)))) (q (q (q (w 0x1a340db860090e7 0x21de1db84c890eb 0x218e2a685c110c6 0x218c3cc83ed0fcd) (w 0x12543f78437081a 0x40c02d872110ea 0x21bc14d829f01fe 0x13a42728873020a)) (q (w 0x3c42a68401080a 0x6740dc887490c7 0x21ce390887490df 0x1352422c4e51089) (w 0x1dc412f887588be 0x1e2243cc4e507b6 0xf441eb80830192 0xa14427845a90f7))) (q (q (w 0x4a40958085107e 0x1ea4290814507b2 0xfbc1f6805b00aa 0xc24328802110f6) (w 0x100435784050d56 0x1ef443d484f8d5a 0xd2402c835f06b6 0x1aac3598309109e)) (q (w 0x1ab420086af080a 0xb0c1af83488f7b 0x1acc43d83e907d6 0x100435784050d56) (w 0x101435580590d5a 0x1d0c35c484f8d5a 0x203420a84a7076e 0x51409481510d76))))))) (q (q (q (q (q (q (w 0x1ef435b84e500b6 0xba41f68771058a 0xfac16186110d6a 0x843d383d707d2) (w 0x10043578651109e 0x1ab420286ab0d66 0x20bc0dd86b88043 0x5440aa8169092a)) (q (w 0x1ad40a28693082a 0x1adc32888150d76 0x21c402d82f70f7a 0x8402c8521068a) (w 0x101435580510be6 0xcec21a40218d5a 0x141c2cd859308a2 0x6a4296852f0a0a))) (q (q (w 0x556274841502d2 0x164a19dc45f0911 0xd7c3d145078b8a 0xfac161452f8d56) (w 0x17161f583d08b27 0xb0a3a1c25f0c61 0x16429047a3872a 0x1cfc2b145218d56)) (q (w 0x1cfe09781e48ac7 0x123c24981590889 0x1ef61cb82c28f4f 0xa02406c397081d) (w 0x3fc208484f8326 0x1abc20086ac90fb 0x1ae422e882490ff 0x14b443c84d5034a)))) (q (q (q (w 0x14fc28785050b9e 0xf6c27484e50a7a 0x20963b8825f02d2 0x21c048820b0439) (w 0x97c412823703ce 0x1adc01084e902d2 0x1a4a412c6310ee2 0xd143288825102a)) (q (w 0xefc1e683ef0612 0x148402d887107d2 0xf2e19b887f0796 0x87c2cd85d310c5) (w 0x1ad420a821d08a2 0x2141c086bb0586 0x1adc17b802107aa 0xcdc29086ad0612))) (q (q (w 0x1acc43f830301d2 0x166e1a283cb0822 0x1a4c128808507a9 0x3a42cd816102d2) (w 0xf2c20888710a42 0xcdc43f83090d6e 0x4a411743cb868a 0x209620286ac8b37)) (q (w 0x1a4a1e5c3cb0d56 0xe04290486382d2 0xf4435583490a5e 0x21c61e586ad080a) (w 0x21fa297c52f0691 0xfa4297487190e2 0x101420086ab0d5e 0x14be1e588710d5a))))) (q (q (q (q (w 0x121c0d0842d0899 0x14242d3852d0b3e 0x14fc2a0850f0a0a 0x97c22f823b0a7a) (w 0x10b60b484e909ca 0x1a4a284c3e90b25 0x14f6129825f0496 0x123c35b845f0d71)) (q (w 0x131a2c9c45d08aa 0x21e62538871876e 0x14142e0821d043e 0x14f42c984d50ba2) (w 0xb0c35d82e9107e 0xfac3188611010a 0x1dc407f83d907d2 0x1ea420080ef0d5e))) (q (q (w 0x1acc27285210d5a 0x209400f83db0042 0x21ea010c52f0796 0x1ab420086af003e) (w 0x8629783cb0042 0x20c35684050a41 0x21fc1e583d107ae 0x141627488528797)) (q (w 0x1abc20183470d55 0xf2c19682c307d2 0x14bc359802105ca 0x1ad420a86b68043) (w 0xf2e425844a868f 0x84328830b09f5 0x100435784050d56 0x1fc29044fb8d5a)))) (q (q (q (w 0xf6435684050042 0x1004357802101da 0x1e82010c4fb0d5a 0x66c3ca407f86be) (w 0x10042c440ed8fe6 0x182c009435f8cba 0xaac10482a889f7 0x143c2e784d48a5f)) (q (w 0x1440b85568a1f 0x9c011853d856a 0x29c054808d0112 0x48c009402381e6) (w 0x29e1b582c2811b 0x48e209832d081d 0x155e15b82bd077a 0x1e6c36784010d99))) (q (q (w 0x1b8c20286d28b27 0x195420285888c17 0x1e363c681208ca3 0x1e5620882eb081d) (w 0x1b9a3d0c39709b1 0x17d23d4c6d7080a 0x1a023f9c5f7080a 0x1b6240bc67f080a)) (q (w 0x1a62412c6e9080a 0x18d2425c6970802 0x1bca429c6df0166 0x1a0a43dc6e50802) (w 0x186243fc6810802 0x1bda440c6170802 0x1dda441c6e90802 0xc241a4476f8ede)))))) (q (q (q (q (q (w 0x221e1f684dc910b 0x1d062758741098d 0x15fc2ef4889894e 0x223627583c31117) (w 0x9601282290151 0x2a617c82fd0a79 0xf541e8803d0629 0x13c4132829a911f)) (q (w 0x13d43d5829a9123 0x11fe199847e9127 0x128a44ac0cb0495 0x15f211ac451046a) (w 0x112a287c3c30a1e 0x10dc24a457d88be 0x89c14f84c90366 0x29e1b380a6912f))) (q (q (w 0x1254247819708fd 0x167c2d785829133 0xa22cfc4510786 0x16ea014c0710032) (w 0x226e2c2849d0b1a 0x227630682270991 0x1a4244fc47308a9 0x5440a248a188da)) (q (w 0x13ac2f285789147 0x22962ef84ea8bcb 0x13ac2e885d30bbd 0x157e2af82b48ba3) (w 0x15e22efc3b70c19 0x40c1b845798b1a 0x1212453c40f081a 0x1a3421c873b0e62)))) (q (q (q (w 0x97c31648a98d12 0x22b61a584849157 0x8e2457c01f0691 0x178c27548b184be) (w 0x22ba2d7c5af0bc7 0x22bc16a48b386c6 0x41433d48b58692 0x103245cc763116f)) (q (w 0x1d4c27548bb877a 0x22f6113860c8ea7 0x227633d85bf1139 0xaaa45fc439085d) (w 0x20a426748c1891a 0x174c45248c3890a 0x22d229fc23b0a7e 0xc1c2e248c5860a))) (q (q (w 0x231e07f840e8b8b 0x48a2aec55d0569 0x16342c248c9820a 0x163606783d88b0b) (w 0x232e344874b0d19 0x115c22a803f0625 0x233e0658762919b 0x15a2468c4d90d21)) (q (w 0x177c34045698b5e 0x234e1a5848a8b5f 0x222e275888b0789 0x235620883950825) (w 0x124246bc3e90e99 0xb2419e48d9886e 0x22ee19388ba91b7 0x224a46ec7af0749))))) (q (q (q (q (w 0xd9439348df844e 0x4740fc48e18696 0x12ce21484b283f3 0x5f225bc429096d) (w 0x46c0c0417d8236 0x5fe08d817e8303 0x11f225ac4290969 0x109c240447d884e)) (q (w 0x111621284448903 0x21b2439c28f10e5 0x10a43dc486d80aa 0x105e08f84168f73) (w 0x7ba39dc4f30e75 0x44409e41ef822a 0x11a620f8468827b 0x6d20b7c11302dd))) (q (q (w 0xa1c3b241b589e6 0x45608a81f08ecb 0x1f72054c2af0151 0x13c439441f1856e) (w 0x1ca60088814855f 0x1ed23d8c7ad0f61 0x13fc00247b58042 0x1406280800489ff)) (q (w 0x482002c4fd0009 0x146c09044fd8a32 0x146e28e81208a33 0x80a090c51f0241) (w 0x151c14642038a76 0xad62ac82b4851b 0x13aa171c56105c5 0x174c10144eb8bce)))) (q (q (q (w 0x14462aa85108407 0x145a28ac5550a29 0x172c29145178aaa 0x147e2e585268a3b) (w 0x14a2291c5cd0a71 0x173400245278b9a 0x14662e68518800b 0x146a15ac5cd0569)) (q (w 0x162c27f451b8b7a 0x14a62c5855c89ff 0x4a280c5490a01 0x49c00941198232) (w 0x47e08f8012824f 0x4a087c10f0025 0x474009411b8236 0x4960928012823b))) (q (q (w 0x4a29cc6610025 0x19cc009453b8cce 0x152633780128a8f 0x4a2aac62b0025) (w 0x17b400945598cd6 0x2e00581348027 0x4d2007c00f0269 0x13c43b240118022)) (q (w 0x15762798726826b 0x1ca20f8c2bf03e1 0xda42ae456180b6 0x2b4054458b8696) (w 0x172e16283488b7b 0x236a2e6c8dd0e75 0x179e33f85d385f6 0x179a2f6c57f0ac9)))))))) (q (q (q (q (q (q (q (w 0x12522f3c34b06c6 0x202c0cb8129088a 0x22c2330c7a70c57 0x2c08e46678166) (w 0xf6c208466b801e 0x19ce12b829a8cdf 0x2232393c57f1149 0xb843c6472985f6)) (q (w 0x1c84113829e85c3 0x183408281030cf6 0x1f76407873a8ecb 0x205621d843d0f19) (w 0x5fa455c8ab09a5 0x20c40948b18076 0x1cf42a548db801a 0x134c39583c491bb))) (q (q (w 0x1cf445285cf0afe 0x238e3a984888e57 0x221a472c1050821 0xc0c45a48e784da) (w 0x23ae3d9834291d3 0xf22476c4770f4d 0xe418b48ef8fa2 0x202a479c34911e3)) (q (w 0x23d62478495032e 0x137447bc19b08f9 0xd94390848891f3 0x98c28148fb8696) (w 0x140e3c183c684c7 0x23f605b803101c1 0x23fe04d8099023d 0xcfa480c27b0551)))) (q (q (q (w 0x225a481c4110696 0x241633d860d076e 0xef2483c1971001 0x83c0474909857a) (w 0x3bc07080e500ee 0x83e2b4833e81c3 0xda42b4c1090821 0xdc0bf490b87f6)) (q (w 0xa7c39784c8921b 0x123c0d98437121f 0x2c32449118926 0xf1a489c00f0022) (w 0x215422549158e4e 0x238e22f88e2922f 0x103248cc8730bb5 0x30433c49099212))) (q (q (w 0x224414d862d04b2 0x3d405d862c8183 0x30611380c11237 0x40c07f87e71231) (w 0xd8c208491981e2 0x11541a288cc923b 0x1a2c204883f01da 0xfa41a588c308be)) (q (w 0xfd4348868d07b6 0x134a48fc6870586 0x23843f385a90f76 0x247c22e88cd0cf6) (w 0x10e4461845f0d16 0xfa41fb83db0d1a 0xfd4348868f094e 0x20fc34486870586))))) (q (q (q (q (w 0xb341a048c38696 0xdf61be80a8923f 0x87c39685af098d 0x123426782ab0baa) (w 0x1a3c25388cd08ba 0xf0a490c363107e 0xde42f389238bda 0xd8c33f82fb0806)) (q (w 0xf6c490868b0d02 0x10241fa86910d1e 0xfa434188c30d12 0x14f2490c6870586) (w 0xbf417c80ad0766 0xb241e183c5074a 0x1e0448f868106f2 0x134c2e787cf0ae2))) (q (q (w 0x100c490867b0fce 0xd2c46183630cfe 0xe24323867d0d0a 0x1a0c1fb862d07b6) (w 0x1a4434784a707d2 0x1a2434382c307ea 0x16463dd85909187 0x175439688bd0989)) (q (w 0x41433d87e709a6 0xfdc1ca83db0826 0xfd4348868f094e 0x1a3421c86870586) (w 0x1e0c1e2491f8d12 0x248608284128f07 0x183416483b70749 0xf0c17b88b50cfe)))) (q (q (q (w 0x1a24347868106f2 0x133c2e785710f02 0x1a0c1ed87a708ba 0x1a4434784a707d2) (w 0x247c34382c307ea 0x1dfc44849259186 0x19ec22e8227099e 0x3c408287a70c1a)) (q (w 0x247c49284e90826 0x18b41ca83db1186 0x1a4434784a707ee 0x1dfe34382c307ea) (w 0x1592448c5d109a5 0x117c2e982fb122e 0x19fc466868b082a 0x16142cb48c38d06))) (q (q (w 0xbec164842f0786 0x247e46e829a922f 0x97c059878309a5 0x224612f8890924b) (w 0x133a493c3550bdd 0x1eec1e1849d0892 0x16fc2e087810b66 0x24a647888b48893)) (q (w 0x134c333849b0789 0x208c0f384a08937 0x1922333c8a50e56 0xa7a395c09b0132) (w 0x1dfc453492b917a 0x24b60c88480914f 0x103a497c45508b6 0x1cc42ae49318efe)))))) (q (q (q (q (q (w 0x19ec11381030992 0x1a041db8439020a 0x23ea499c60d0d12 0x152c2d3829d10ba) (w 0x21761b287210e7a 0x103c346834b1265 0x121247dc77f081a 0x1a443f884d908ba)) (q (w 0x17341d284a70aee 0x22a2499c4390592 0x46249ac4a708be 0x89c4444937803a) (w 0x1a2c1a284549273 0x1a2445488c308be 0x132c25380ed082e 0x230e1a5868d0d0e))) (q (q (w 0x24c17b87cb08b5 0x15c43c083a70792 0x24cc242867f0b4e 0x19e434480b30872) (w 0x9b422e84170c5a 0x137426c847d04fe 0x1a1c46186910f2e 0xd2c1bc868d077e)) (q (w 0x171c3f888e09187 0x10e449984c90cfe 0x230c33d82270d12 0x23541a583790d1a) (w 0x18341cb83ad0efe 0x1a1c16188fb0d02 0x170c26348c38d1e 0x129c1f082650b87)))) (q (q (q (w 0x1374129891e9267 0x154c12982a09277 0x132434885c909ba 0x40c21c89330e42) (w 0x41433d8689044e 0x230c07f862d01e2 0x23ec1d683970c1a 0x1dfc34382c30d1a)) (q (w 0x208c24e48c38d1e 0x87c46088cc91f7 0x16fc2f384c70d16 0xe942bb85710ef2) (w 0x1a1c20b86890592 0x23061b1867f077e 0x8b4007800b00b9 0x137424682790556))) (q (q (w 0x129c348879709b2 0x23541b1836f1182 0xde41cb83ad0efe 0x1a3c34382c30d02) (w 0x129c45088cc9183 0x16fc2f384c70d16 0xe942bb85710ef2 0x105c33f86890592)) (q (w 0x19ec113841106c6 0xeb41df877f1182 0x1a1c34083790c1a 0x213434845e78d1e) (w 0x24ec34848a1894e 0x230c2f389309183 0x3fc499862c8bcf 0xedc082867b044e))))) (q (q (q (q (w 0x1ecc1d249318c1a 0x24f623688cc9277 0x15dc3bc85d30d16 0x105c34482c9074a) (w 0x24c4348840d0696 0xefc343860d076e 0x24fe1bc886b0cfe 0x1a024a0c2c90d11)) (q (w 0x24fe347877f127e 0xe9422588510aed 0xde417d82c9082a 0x250c494867e9287) (w 0x1174236868b0d12 0x1dfc498869109b2 0xe5c1d683bf0d1e 0xb0c49f86810816))) (q (q (w 0x24e446049298d0e 0x24a42f348c1844e 0x24d434645e79186 0x1a2c22e883c9187) (w 0x129c20b88c31152 0x18341db834b0d0e 0x11f418483d6907b 0x221c26c819b0196)) (q (w 0x20dc1c9883d0d22 0x40c20683710d02 0xb0c347840f1172 0xcf241ec77f0d0e) (w 0x1a24164873b0ac6 0x158e1e882f70cfe 0x158c3a688c30d15 0x22a61a5868d094e)))) (q (q (q (w 0x192446b804d06e1 0x13643cb80c508fa 0x1a3c20888a90d22 0xf43408397075a) (w 0xf54467867b07a2 0x1a1c161883d071e 0xd542b148a98efe 0x1fd42be45638cfe)) (q (w 0x15f625384150e76 0x158c3a6868b0d12 0xbdc346868f094e 0x239c348456387a2) (w 0x22e408185ef0ac6 0xf54467867b1152 0xeb41c783970d02 0x1dfc34382c3107a))) (q (q (w 0xf5a2b1c5e70d06 0xcf417b87f58196 0xdcc1d285770ef2 0x1a041db82c9106e) (w 0x19fc45c834b0c1a 0x1a24435840f081a 0xaac0d98068907b 0x131a454c21f0142)) (q (w 0xea407988a91142 0x14442ba872d0c5a 0xcf42b685670176 0x19fc44785ef0592) (w 0x10441a5836306de 0x19ec1e882f70d12 0x19ec08283d5119e 0x1a041ea860d119e))))))) (q (q (q (q (q (q (w 0x20f41d6838f072e 0x1dfc34382c30ac6 0x158e2f386830d1e 0x246241ec8dd0181) (w 0x1a34082867b10ba 0x103c20688a701e2 0x22bc324485d8efe 0x21721e7c3cf006a)) (q (w 0xedc46f485d8ac6 0x3fc3f388a18c1a 0x229e07884cb094e 0x136412984a51141) (w 0x229c348846d09be 0x1a3c44781050cf6 0x1dfc20780f110d6 0x18341db88c09143))) (q (q (w 0x22841c981050cf6 0x3c434786870586 0x2174340877f081e 0x21762b185e70d06) (w 0x247a450c4a71195 0x1a4444382531236 0x104241ec227107a 0x19fc10788a78696)) (q (w 0x1042454c3d105ee 0xf4445488af868a 0x434493820e9153 0xbdc33f883d0cf6) (w 0x22a434683d507a2 0x22a441e88b6841f 0x250419e483d87aa 0x23941a5875b0ad6)))) (q (q (q (w 0x89c3d580c09153 0x1a4425388a90cf6 0xf5433f888f109a 0x1832060c3d105ee) (w 0x21741c78397107a 0xb0c2f386830ac6 0x103a2b1c77f0d0e 0x238434445e7820a)) (q (w 0x89c39a85510fe2 0x17bc2f3867b0c1a 0x205c43583650d1a 0x1eae206840f01e2) (w 0x205c1ea80c510d9 0x158c3d5838f10fe 0x158e3bf86870586 0x19ec12c88bd0535))) (q (q (w 0x3c439e854b020a 0x1eae1f089248eff 0x20f62c18779067d 0x1e3242ec4a70d21) (w 0x122a232c46708ca 0x87c25e82ab0366 0xa9c0c981e288cf 0x119c26444bd8556)) (q (w 0x16fc26185a70b7e 0x1e3613288de88cf 0x22a60ea82690551 0x136245ec907091d) (w 0xc2449748c391f2 0x235e12c85da919f 0x126e1f080b30935 0x234625284a711a1))))) (q (q (q (q (w 0x137a46fc7211255 0x84425b48e18422 0xcbc46884c691cf 0x15c4113840d0b7e) (w 0x1a441d2867b07f2 0xde449882c9020a 0x18343408689076e 0x19fc34785630246)) (q (w 0x79c12541238d06 0x226c1e148d18156 0x23e62ab85629137 0x123c21b87490985) (w 0x137a483c4a708de 0x1152473c4d911ce 0xb2c29e49198652 0x244e34389129237))) (q (q (w 0x239c3d0c3950f41 0x249622f84ce923f 0x11a2493c27f0551 0x77c15444698b4a) (w 0x24a617d868a8b4b 0xb9617482e5091d 0xbb624982ed0921 0x24be2368477111d)) (q (w 0xd02498c32b0629 0x9fc41c49358592 0x11bc18384549073 0xc9418f844a927f) (w 0x24962538924863f 0x2506128827302fd 0x251617582ef0ee5 0x2fe0bd80bf0499)))) (q (q (q (w 0xe124a3c54b053d 0x17144a4c3d70106 0x171615e83eb060e 0x10341d680c10c19) (w 0x30615c8687014e 0x158c060820f0c19 0x18b2107c3370d02 0x129c1ed83ef1122)) (q (w 0x183449c88b69123 0x29c3ba840d075a 0x232a49cc2b90d0e 0xe1404189390bbe) (w 0xae42598891041e 0x129c34085c50ac6 0x241a107c6910d1e 0xcdc1b38123075a))) (q (q (w 0x3fc47c41238ac6 0x224605384108bbf 0x18b407f87950bbd 0xde434884a70f56) (w 0x134a2efc6810d06 0x1eec25083c50466 0x178445285b70afe 0x1a0c1bc85df07b6)) (q (w 0x1a3c2538681041e 0x1dfc448420f8d22 0x24e22efc687057a 0xae43bfc3850106) (w 0xcdc2ef8563111e 0xe141e845df8d1e 0x158c19380bd057a 0x42c3ca84110eea)))))) (q (q (q (q (q (w 0x97c12c862d0cf6 0x177c346845f09a2 0x1eec34784a70d0e 0x22aa05ec68b114a) (w 0x129c05e83db07de 0x2f645287bb0d1e 0xf6c31680ff1205 0xde417d87290f56)) (q (w 0x1d6c2b580bd0d06 0x129c340820f0d16 0x23d205ec6910d1e 0x2f433c420f85de) (w 0x83e1078412817b 0x158c34785c50245 0x158c1b389088247 0x1a0c1bc87288b8b))) (q (q (w 0x1a2c2e283db07d6 0x1a3c34085630246 0xcdc3bf80c08247 0xae415b868f0d02) (w 0x92c0f989128183 0xbb40ea81db079a 0x1f9c22e867b08aa 0x1eec26984cf04a6)) (q (w 0xf6c1f7883f114a 0x12cc34784a70182 0x2f434881230572 0x19ec460860c8b8b) (w 0x10340788105075a 0xdac15c86871122 0x177c1ed86668bbf 0x1a042e2868306f2)))) (q (q (q (w 0xae4259868f094e 0x2f634880bd0246 0xa9c1d6821f0e81 0x1f9c33d81050826) (w 0xf6c1f784d304a6 0xdac34784a70182 0x1a4409182b90966 0x177a060c8a50f76)) (q (w 0x1a0c1bc872907b6 0x12cc05e868b0182 0x1a0434881230572 0xb241d240bd8d1e) (w 0x48e08289048183 0x1a4430683b71141 0x171604288da8967 0x1a3c259c4b30d01))) (q (q (w 0x6fc09040bd817a 0xdac1b38562837f 0xaf447345df881a 0x1e542088563065e) (w 0xb2e16580a88ccf 0x24c1d383ab075e 0xf0c05580ad01de 0x22942ba857f078a)) (q (w 0x191c34283790bc2 0x18b4341868105b2 0xf6c3c983fd07da 0x1a3c05e86870cce) (w 0x14a425581be8ccf 0x10fc40d8741053e 0x19ec44e82270882 0x3c4323867d0d0a))))) (q (q (q (q (w 0x154c2f0872d0e7a 0xeb4306810509d6 0x1dfe23b88e6837f 0xf5a40dc5531255) (w 0x34041889d862a 0x221a450c88f070a 0x1d0414d84a504a6 0x22dc2758553044e)) (q (w 0x89c25287409157 0x177c1d6860d1182 0x177e082867b01e2 0x13ac2a9810311bd) (w 0x41433d85df0d1a 0x177e33380f10d1e 0x2306236883f1199 0xf6c39483790d01))) (q (q (w 0x2f42ef83ed0d06 0x3c43b248cb8d1e 0x1a343b2c4eb0aa6 0xfb4465868b1182) (w 0xcdc33385df07f2 0x154c09140bd817a 0x212414d41238e5a 0xccc49645df8e82)) (q (w 0xf2a333c45508b6 0xf541eb837305ee 0xe5419687248797 0x21264a483d08e4b) (w 0x1dda465c2590535 0xc1c44f48db84b2 0x11d413984de860f 0x13f428f816e913f)))) (q (q (q (w 0x17842db849c8a3f 0x23e60c681e091bf 0x240e15c82bd0ac5 0xdf2482c0a70ee5) (w 0xd2c24a437d86ee 0x3061bc80c0920f 0x66c26e49098bca 0x24b623c84da9257)) (q (w 0x126a2e5c2f70b95 0x172c1e1449b84be 0x172e2b88781074a 0x233c33382bd1091) (w 0x1d341c788488ccf 0x24e623782c2919f 0x25261a482e71169 0x13624a5c38f0e99))) (q (q (w 0xc0c424494d8656 0x25460c8817c929f 0x199a4a9c47509b5 0x11cc47346678612) (w 0xdc22d44738586 0xe544a5430d861a 0xf5c04183ce9297 0x244a1e7c3090e9a)) (q (w 0x172a3a6c27d04f2 0xca43d1495586f2 0x255e195848e8f47 0x231241dc35d1075) (w 0x1e8416148c5856e 0x18aa4acc46d128a 0x255c47a462b8656 0x18ae31587a692af))))))))) (q (q (q (q (q (q (q (q (w 0xf523a4c7490991 0xaf43bf495b8702 0x136419788f68eff 0xaf423e48f789ba) (w 0x257e1bc83a692bb 0x122a4b0c3790749 0x129c44949638872 0x259e04c80ee92cb)) (q (w 0x259a404c73d1011 0x19fc4368969816a 0x1f441d5496b817a 0x3fc4b5496d8786) (w 0x1a042f2896092d7 0xeb41ff81f1058a 0x240c03f84130822 0x1a0c34380bd0cfe))) (q (q (w 0x14443941f192d6 0x13540d9845d0926 0x152c2e787e7053a 0xde408285cb0cf6) (w 0x240c03f83ad0d02 0xf8434380bd0cfe 0x25ac31686910d06 0x8ea0f8c1f101e2)) (q (w 0xadc45a450b8a16 0x7c420683ff0652 0x19fc343890300fe 0xef20f8c96b017a) (w 0x221447a45cb856e 0x1fc2b182ef05ce 0x7824b5c6871206 0xfac4a7496f820a)))) (q (q (q (w 0x19fc48184b312d6 0x17524a7c1f1017a 0x117426785d90246 0x1fc184834905ca) (w 0x129c07886871206 0x12741d084c28247 0x141c2db872d085e 0x1a2421b84150bc2)) (q (w 0x129c091868b1132 0xfac2b184b30d02 0x253c209840d07b6 0x19fc481807f03e2) (w 0x1a3c3488687017a 0x7c63c984728247 0x1fc34687650821 0x1a1c05e867f1206))) (q (q (w 0xe841ed888c8743 0x1a041a4837905ee 0x240c03f81f105ce 0x48c34380bd0cfe) (w 0xc6c0df43a18d1e 0x48c3c984110ac6 0x19fc343890300fe 0x23ca0dfc68d017a)) (q (w 0x6fc15b831b85ce 0x19fc481807f0742 0x1a3c3418687017a 0x158c3c9877e837f) (w 0x23ca1d0c1230d0e 0x11ce15b82e7128a 0x240c03f81bf0742 0x48c34380bd0cfe))))) (q (q (q (q (w 0x3c440d84ea837f 0x6fc3b284128743 0x19fc343890300fe 0x25ba259c68d017a) (w 0x20fc22b806d031a 0x241423684430926 0x6fc20687930826 0x1a1c091890300fe)) (q (w 0x1b605e867f0966 0x4140d983a10cf5 0x1b447982e9092a 0x10343c983f90966) (w 0x240c03f81bf0826 0x48c34380bd0cfe 0xeb4455860c80db 0xfb420880f1081a))) (q (q (w 0x240c03f812300da 0x1b605e867f0d0e 0xa9a05ec4a5110d 0x13b434841238e9a) (w 0x13cc34641bf80da 0x2392259c06d0743 0x19ec34382ef0f26 0x19ea3b2c06d09ea)) (q (w 0x206e03684f511ca 0x101c446c22b054d 0x76c3a689131036 0x1d94247849508f2) (w 0x248403684f50cf6 0x6fc03684f50cf6 0x20f41e4474d8966 0x18b433c82fb0166)))) (q (q (q (w 0x256413f826d0d16 0x13d41bc867b09ba 0x19fc03683970d02 0x29c1fa83670696) (w 0x16823b2c68f0d0e 0x13d445b481b8ad6 0xfd43b2840f1157 0x6fc259874d014e)) (q (w 0x12ce03686830d0e 0x23923b2c8fb0ae5 0x13cc34688b786c6 0x1b427a867b0966) (w 0x1a341b184730f26 0x12cc036868709e6 0x22ac03648e5837e 0x6fc34388e50f22))) (q (q (w 0xe3c44741bf8966 0x11dc23682c30967 0xe841f68687123e 0x13b4348874d05d6) (w 0x22da1d0c1bf00da 0x1a4433d868d07da 0xe8427684f509e6 0x179a1d0c1bf00da)) (q (w 0x6fc276869107da 0x1b427a867b0742 0x6fe0cb84da80db 0x170a1d0c4390ead) (w 0x1a3c2e1c4e7094e 0x110411484c88e9b 0x2cc1e2475789ce 0x22de11589129157)))))) (q (q (q (q (q (w 0x68a472c1750499 0x5dc12841a3826e 0x253e12f84d491f7 0x110621f844108c9) (w 0xb0a4b5c17b04a1 0xf621fdc3fb07ee 0x25c61b9896f8196 0x1f4a4b9c3f509bd)) (q (w 0x4523e9c96106f2 0xc24467411580ea 0xf5c04183d0919f 0x25d60c081b08107) (w 0x25de1ca838f07a9 0x3024bcc7950779 0x302475c2c911d6 0xe92477c37911de))) (q (q (w 0xef23e8c3c90fa2 0xcac189497b872e 0x24024bec45b08ae 0x9dc153490183a6) (w 0x6e421c890e92ff 0x57c1798028921f 0x65c26f407180e2 0x204124415f8326)) (q (w 0x64c24942f3849a 0x260e1c984b69303 0xd224c2c3f107a9 0x16d424e498786c2) (w 0x262600d811c8b6b 0x71c3f5498b80fa 0x81c142498d8252 0x264603e811c931f)))) (q (q (q (w 0x11c424688070551 0x20c411d499381da 0x95c07b87769063 0x116c4a88454932b) (w 0x4ec09c881892a3 0x266620a849c932f 0x122a4cdc1bb0be1 0x208c250499d9052)) (q (w 0x26860cd8480933f 0x209a4d1c4a7099d 0x96414e482782d2 0x209c38e49a5836e) (w 0x1a8c300868d0e2a 0x26c04c8588904f 0x25064a0824a934f 0x26a61c2839107ad))) (q (q (w 0x59c40c458d8b1a 0x203c26849ab82c6 0x11ee23d84de901f 0xcac3c28773062d) (w 0x132448884a7086e 0x1cb41b188b3098e 0xa7c487854f1106 0x1be443d8227076e)) (q (w 0x3c42c984e909ca 0x41401081b71102 0x26b620081030bf2 0x87411381370f3d) (w 0x84078809903ee 0x100408185f9020a 0x105422649af9102 0x1dcc22e86f502d2))))) (q (q (q (q (w 0x1e1421b83631222 0x243c4b284c91106 0x1be443d8227076e 0x10042c984e909ca) (w 0x152c2a785990e5a 0x26bc4258257132a 0x22040db89ad06be 0x40c31b80210bf2)) (q (w 0x139407880ff020a 0x441af49118802 0x824d6c7a50016 0x1cdc155854b132a) (w 0x4dc0a281a702a2 0x2043e3821d1096 0x1643ce89670132 0x164c3cd84e909ca))) (q (q (w 0x2641af49af833a 0x6dc41049b18136 0x2d431b89af0366 0x26c407780590f3a) (w 0x1e6c48880510bf2 0x26b2410c4010b26 0xaa411587eb0336 0x6ec3578883045a)) (q (w 0x17e43d281b3036e 0x1bd2488c59300a2 0x115c37d88830ed2 0x63c0cd827d0fd6) (w 0x26be43d87a50552 0x1bd442281690e71 0x65c0ea84571106 0x26b41db89af031a)))) (q (q (q (w 0x13a4116822b1102 0x3bc3e3884b043e 0x21ec2c989b100b2 0x208448887a5082e) (w 0x4e44d547398802 0x1e7c0f5852b0276 0x8407b881104ae 0x139437c89110e72)) (q (w 0x1b0c32d86ef09d2 0x17e40558821043e 0x1f1c425807300a2 0x1e6c3ce80b50c6e) (w 0x26c4077859300b2 0x1e4a09cc87b0802 0x24e2361c7250636 0x125239cc4930fde))) (q (q (w 0x21ea3cec363117a 0x10dc3ce8883121e 0x153c39683b70992 0x17e444081b7053e) (w 0x3c408281030042 0x1394410821f0272 0x674200859309d2 0x1e7627288768273)) (q (w 0x13423cfc2e905a9 0x81c0fc482188be 0x164c02a81389097 0x21de17382d48273) (w 0x4e43cd84010f31 0xa7c39788448273 0x13a42728227076e 0x10402188188e5f))))))) (q (q (q (q (q (q (w 0x2b404480d68083 0x22620a849e8087 0x1e6622b832b08b5 0x3ba3cdc3550915) (w 0x11c422b48198172 0x22f6065824c908b 0x1e6422b89a10499 0x24e63e783409223)) (q (w 0x2c2a349a18592 0x2a4d5c707001e 0x19324d6c1c9038a 0x26be34e800f0016) (w 0x20f6274883d078d 0x2c08d81190361 0xd449b49b1801e 0x444d749378362))) (q (q (w 0x26ce063824c935f 0x26c24dac2f3126d 0x26d412649b18022 0x12da4dbc171136b) (w 0x137c1cdc4db0736 0xbec28188749373 0x1e22281c4e909ce 0x1acc005800f0022)) (q (w 0x26f602b87889377 0x124424a832f1015 0x14c02b8126865f 0x26f602989bc937f) (w 0x270606180c70f11 0x9223afc75f0d25 0x105c10984570336 0xb2435649c382e6)))) (q (q (q (w 0x105c4be49c58d6a 0x271e1bc87aa882f 0x54e0ab81530361 0x9cc23a839b113d) (w 0x218643084b68737 0xd02495c92b09b1 0x11e44c6493b9276 0x12d643084b49393)) (q (w 0x218609884710fd5 0x12523afc7630ebd 0x11b424849cb814e 0x273e17d833c939b) (w 0x15c02780530025 0x274e0d7825093a3 0x27564dd82891225 0x248e27489230685))) (q (q (w 0x180a432c8650db5 0x9324ebc605094e 0x92a4ecc0c7006e 0x1f3c171498b9316) (w 0xd4c013843b0682 0x27644c5402789d2 0x262e13382a685c7 0x9224edc33308f9)) (q (w 0x47412849dd84e2 0x27860bb897c93bf 0x1e5415b82b907fd 0x136c4ed84dc93c7) (w 0xf6c1d6840e93b7 0xda41b682c293cb 0x7fc19082e086d3 0x133c2428189029a))))) (q (q (q (q (w 0x536277848709a2 0x8a411183bb08c9 0x8a61a584128313 0x6e4170c439090d) (w 0xe943d9833c8643 0x11b4470884c93cf 0x27a63c984de91c3 0xf1a4f5c0a70819)) (q (w 0x16d421749ed85f6 0x27be0b4844c8b6b 0x178a29bc53709f9 0x25b23a3c4150e8e) (w 0x2cc48a496d86f2 0xedc30749158516 0xde42f688aa93e3 0xf6c30c86070682))) (q (q (w 0x31405a82c90696 0x13ec30a8921081e 0x15c02d861f0c4a 0xedc30880ef006a) (w 0xa2c2d78287075a 0xaa426b89928bdb 0x116c0d781ab043a 0x20f417d86e7119a)) (q (w 0x31405a83130dbe 0x2ac2c486cd0102 0x15bc02b805300b6 0x20f61ed834b020a) (w 0x103c41e8053134d 0x20fc46481051242 0xedc41ec3ad0d5a 0x8c4143828b0b5e)))) (q (q (q (w 0x26c02984fa9193 0x184408285ed0132 0x13a4118883d1192 0x17b614585af050e) (w 0xdc241ec3791155 0x13ea464c05b009e 0x66c3f54993876e 0x8b415549f38262)) (q (w 0xdc24fbc1c913eb 0x4624fcc2b9057a 0x10c24fdc0c50192 0x9f415245918b22) (w 0xdc0d849fd838a 0xfd423e84e293ff 0x5e43b54a01857a 0x274e0fb89d29407))) (q (q (w 0x46606380c30231 0x78a502c3ef0ee9 0x1042503c0a706d2 0x109c23f4a098206) (w 0x236e27888da88ff 0x19aa19dc4ef0675 0x13b42a2466b8022 0x21d627788748a8b)) (q (w 0x27224afc40112bd 0x100c2e949c98262 0x30620180c08ba7 0x270a239c2eb08e5) (w 0x4bc1cd49c38262 0xc8627983208737 0x2422499c4ed1265 0xa244d249098806)))))) (q (q (q (q (q (w 0x21860948860934b 0x22223a5c4f30e95 0xadc474488989da 0x2016278880491d3) (w 0x23ba232c41f08c9 0x10043e848ef8806 0x110620e84408fa3 0x235a295c2890a55)) (q (w 0x4444cb48d7850e 0x205620e8814932f 0x9a4f3c40513cd 0xa244874027858e) (w 0x243e2028916858f 0x225a233c4f308cd 0x10044b0489789ea 0x24962798924922f))) (q (q (w 0x26324b0c4f11349 0x100c394498d8262 0x230615b88c08e53 0x23aa3e9c4010fa5) (w 0x13c446b48eb880a 0x25b6200896c91af 0x250a013c3bb004d 0x13dc16343bb880a)) (q (w 0x250e20289a0858f 0xc5a4d0c40112a9 0x26ba01ec03d079a 0x99440243178d3a) (w 0x20a4d7c6a7134b 0xf842a24a0b87da 0x283e20a8430941b 0x10940cd89b11225)))) (q (q (q (w 0x8b4508c4950926 0xa2c15582a90a5e 0x14c4ba4a138696 0x60250ac13f12eb) (w 0x4145094a178322 0x6c44ff8a169427 0x286611582a4942f 0x286e116822b1361)) (q (w 0x1ab250ec2b71015 0xa1c2f686bb0776 0x1abc3b883d6943f 0x1adc18a80e9143e) (w 0x287e14386ab0996 0x288611880530ebd 0x125420987ef0889 0x288c5108a1e9447))) (q (q (w 0x1ad402d845d08ee 0xd2c2498a17027e 0xa1c50982310ebe 0x1d7c09f8444943f) (w 0x16442a24a218462 0x18c435d825f082a 0x104c4f580ff07b6 0x1ad451082b905de)) (q (w 0x124c21b8a17026e 0x1d7c359834b092a 0x287c35e86b70462 0xf9a2c8ca13050e) (w 0x1344267837504be 0x15c43dd83a50182 0xb2426185bf0b82 0x1ad435d86ad094e))))) (q (q (q (q (w 0x13c2f9834f06a6 0x1aa42f684e909ce 0x16c355845d0d62 0xd2c249846d0d7a) (w 0xa1c2c882310ebe 0xf9e48384371426 0x129c26189390b7d 0x1ad435d86ad0592)) (q (w 0x16c23686ab0d7a 0x139c24a8493086e 0xf9c14385ed09d2 0xf522c8c2310ebe) (w 0x1abc06289670812 0xd042b385750182 0x13a402d86ab0592 0x8c43af83e70bda))) (q (q (w 0x1ab435d86b50b22 0xb2449d4591850e 0x24e61b9805b0d56 0x13a435a86ad0b22) (w 0x1d7c1f382870bda 0x13a449c45918462 0x1ad4118875f0bda 0x23aa49cc2870d5a)) (q (w 0x1ff4357893b85f6 0x284e35b805b0d56 0x1abc02d893b0d55 0x1ab449c8a13018a) (w 0xf9c2f686b50d76 0x1adc00682310ebe 0x1d7c4de82870b22 0x13221f3c2870462)))) (q (q (q (w 0x8b445b4591843e 0x10942138490916f 0xf9c082852e9273 0x124417684449427) (w 0x284c4f989b0943f 0xb243894a219272 0x85450b4a238dba 0x2884152898d08e2)) (q (w 0x24e41188a131362 0x41415542a587ce 0xf9c152822d08e3 0x155c1b58562854b) (w 0xaa4297822d1422 0xa2c27381050556 0x512152c2a507ce 0x4fc3f543e78256))) (q (q (w 0x6c425821c931b 0x2874222484b8012 0x284e04089bc9423 0x1f5e16487d70181) (w 0x1f5c50bc05b0d55 0x4dc0a189fb0d5e 0x8c43af86ad0bda 0x1ae435a84390d76)) (q (w 0x3023ebc287054a 0x1aac26486af0f5e 0x26f402d821f018a 0x1aec21c87d7043a) (w 0x284c2f684e70d6a 0x1d7c15286b90d5a 0x24da3d7c2870462 0x26c04c87890076)))))))) (q (q (q (q (q (q (q (w 0xa1c118875f0f5e 0x1d7c04c89bc8077 0x19a3d7c2870462 0x25c10080a10082) (w 0x184426184c90eae 0x3fc288872d0c62 0xd043da856d0ace 0x1ad421c86ad0592)) (q (w 0x193c2f684e909ce 0x1aac1aa86b10d52 0xa1c118875f00b6 0x1cc2f980ef01e2) (w 0xec3d789bd009e 0xa1c11886b90ebe 0x26408d403b854a 0x286c02b86628eaf))) (q (q (w 0xea416486548cc7 0x1ebe0498099134e 0x23323dac4710075 0x198c15f8427018a) (w 0x3bc0c78a1b0302 0x85c082805b0552 0x6c44ff883f0f6a 0x229a331c03b0462)) (q (w 0x10e438947b587b6 0x854155803a8faf 0x14c2a442158cc6 0x854082803a8cc7) (w 0xe441b8840c842b 0x1a3a49bc2b9057a 0x158c3ca83db0a8a 0x41415482530aae)))) (q (q (q (w 0x13242e087bb0076 0x854152868d0872 0x1a242f684e70516 0x22da152c28b042a) (w 0x22e415582a904fa 0x8c401d82a50d22 0x1aa10ac28b042a 0xfc0be406b8082)) (q (w 0x11c2152c45708aa 0xee01d8215043e 0x25fa10ac8b7054d 0x139c2c840fd81fa) (w 0xf6c44844718bda 0x1a1c44845918d0e 0x10406c48b99206 0xea404a809f012e))) (q (q (w 0x2214079867f0592 0x158c1ff82e70c1a 0x2484247889908de 0x10dc21e88b9140e) (w 0x145c2b8872d0986 0x170c2ec85cf0baa 0x1a04253859109a6 0xa9c34882530d1e)) (q (w 0x139c08289030246 0x191c34385ed09d2 0x17bc344867d0d0a 0x3f431681fb03be) (w 0x75445b81db1226 0xa2c143867b0076 0x2040a8821c8083 0x11c404c8967097a))))) (q (q (q (q (w 0x25542df886d00a2 0x19ec01d85ed09d2 0x1a043478683050e 0x10434686890872) (w 0x1a4204fc3db0516 0x76425384710246 0x15c42f785cd0b7e 0x19fc06083550592)) (q (w 0x13a41a58411013e 0x1a3c1bc803b0bda 0x1a2421c86810d06 0x19ec08280410d1a) (w 0x268204fc28b050e 0x30433f807f0cde 0x240c04f84670ae2 0x19ec2f684e7020a))) (q (q (w 0x1a3c3418687050e 0x1a3434484390d02 0x1ec204fc28b0082 0xfb413c84110f2a) (w 0x212c018805c81b3 0x2ec4b380e110da 0xa0c0ec815107de 0x48e0c981051226)) (q (w 0xf6c25387dd0a89 0x4ac50384110d1e 0x64c06c86910246 0x1a2434382a704a6) (w 0x1d3206cc1050d1a 0xfb4316869104be 0x158c3ca83db07de 0x240c06c821f0aae)))) (q (q (q (w 0x139c020809f020a 0x19ec118803b0bda 0x14c020c28b050e 0x2ac3e985f8813f) (w 0x180c4b380c50592 0xd5400985f70bfa 0x48e115821c81b3 0x2644b380110102)) (q (w 0x6b406c86d30caa 0x16c20883db00ae 0x27c1a585ed020a 0x1040e481c5039a) (w 0xde43e840d98076 0x16460fc821c88e3 0x13c2f98355142d 0x366020828701b2))) (q (q (w 0x12022e6c25f0a89 0x6ac3a6c4570f32 0x10e438847d1907e 0x255621c870c9173) (w 0x122c3eb833b0fa2 0x10401d81b309ce 0x8723e8c0d90906 0x15c02d81ad0f5e)) (q (w 0xec2f684e900a6 0x26410e47af8082 0x15c0d687af0a76 0x1f442d3857100a6) (w 0x4141538279040e 0x1f4609780410076 0x4bc3e8804f03c9 0x120c020803b0256)))))) (q (q (q (q (q (w 0xf6c41e877083cb 0x27ee14084dc8fa3 0x1af431887d102be 0x1cb439d84a701fe) (w 0x122c2d385ab0f02 0x1ad435d86ad0872 0x17b411884e909ce 0x36401d81b3050e)) (q (w 0x119a503c1e5020a 0x14ec3d784390ae2 0x26b4007866b0022 0x281c0f280d90bda) (w 0xec02081c9038a 0xfb441e86f08f5f 0x1eb441c83db0c76 0x1cb439d84a70f7e))) (q (q (w 0x119c24587810b56 0x1ebc37e87070872 0x139c0e281c90cb2 0x6cc2f6828b09d2) (w 0x79406c80410076 0x20410e41e5940e 0x26f40d6809912ce 0xec1438a0703ca)) (q (w 0xe8435a41e58082 0x6cc14385ed09ce 0xe82145c0d90076 0xec0d985ed09ce) (w 0x4429d43a181b2 0x7240e289ad001e 0x20e608282a68f5f 0x10a41d087af0422)))) (q (q (q (w 0x1040f284a50516 0x139c3fb41e58076 0x36401d81b30bda 0x1ad411587ae81b3) (w 0x10e406c428b8dfa 0x1040f2828b043e 0xf2206cc2870076 0x129c37641e585f6)) (q (w 0xbec22843a18dd6 0x1fde1a585d288a3 0xf8435b88e10d79 0x11c43e982fb07b6) (w 0x72c0e389bb0bda 0xec02080d90d72 0x1abc31882c9050e 0xa1c05580c5016a))) (q (q (w 0x1af43e884dc88e3 0x16fc31884c7094e 0x15cc2b880ff0afe 0x259c0438373074a) (w 0x82c16486bb08e2 0x1ab410f8209041a 0x2640fa86ab043a 0x139c4de805b035a)) (q (w 0x26ec35a85ed09d2 0x36435c81cb038e 0x82e143803b0082 0x26400881f50245) (w 0x27c02b81ad0a92 0x73c38181c9038a 0x36401d80410416 0x1060bb89b48077))))) (q (q (q (q (w 0x92a04fc07b0495 0x51410e40d99162 0x87203dc00900f6 0x76c42c41238346) (w 0x68e1bc849c828b 0x7d623c84b51259 0x622105c7b50915 0x108c50d41898772)) (q (w 0x1c1c253870a841b 0x1e1c25389aa850f 0xa1c005800f0022 0x3c008811e850f) (w 0x19aa1dcc4230016 0xd5436d447183e6 0x129c38d45ed8c06 0x105445f47d18e3a))) (q (q (w 0x102e205894890b3 0xcea458c4390989 0x21d643a88299052 0x257a281c3e10a05) (w 0x257425b492d876e 0x15124aec9db1372 0xde427483e10f06 0x25740cb89b88f07)) (q (w 0x1d340cb8456935b 0x26f61bc890e936b 0x24b2197ca11065d 0x2840354a078ae2) (w 0x1cb426184c90956 0x122c2d885ab0a22 0x2861db874a80d7 0x284627685d10a89)))) (q (q (q (w 0x92a509c3630929 0x15ac1a14a1784e2 0x259c27d4a1b8eb6 0x25241e6830b00b2) (w 0x287630b84050c2a 0x183c0b082531179 0x1eec3b081a509aa 0x121c2d885a90a6a)) (q (w 0x139421c845f0376 0x158430745a989d2 0x9940db852b02d2 0x1df407881050c22) (w 0x13ec2f485a90c46 0x16c02c80510c1a 0x1874161861f09ca 0xc2418586210c4e))) (q (q (w 0xfa41f7860707b6 0x18822d4c3ed07d6 0x123c22c862308be 0x15343dd84d508ba) (w 0x6dc295829d02c2 0x3c4082861104ca 0xba402885e90826 0x16a402d83490c1a)) (q (w 0x181c27484e507b6 0x18741f482c307de 0x13561f6862707d6 0x220426a84071439) (w 0x13543c7888089ab 0xe41ec44d58c3a 0x101430b45a98192 0x13ea26ac4d50c2a))))))) (q (q (q (q (q (q (w 0x13ea3c7c0990136 0x2c30e800f0022 0x2c2ac4a1d8c3a 0x28863808011001e) (w 0x46a512c17105e5 0x1952513c0110016 0x1b4c008800f0016 0x1b401d86789453)) (q (w 0x26f620a89bc9457 0x1a7c34c893b0d2d 0x922516c6a10d4a 0x24e44d84a2f84da) (w 0x38c01980469463 0x2154227403381ce 0x44005853a808f 0xa9a519c6fd001e))) (q (q (w 0x444d54a3584f2 0x694299833e9357 0xec27785e28a67 0x40608082a8946f) (w 0x16b60dc85ad0641 0x10840a482010241 0xb2417d870c8403 0x1ae251cc341067e)) (q (w 0x1ada437c86f0e42 0xaa251dc719026a 0x4bc2cd4a3d83a6 0x142e28583c68b37) (w 0x98a51fc9a701dd 0xb8c077426184c2 0xa7a171c0b904c7 0x16c42a98a419066)))) (q (q (q (w 0xf041c5837e9487 0xf0629b81ee86ff 0x162229bc8510899 0xec39e4a4580ae) (w 0x11a628d8468948f 0x104c20783f706d1 0x29260e1879a8a37 0x17dc525c0f90c2d)) (q (w 0x185a527c04f149b 0x294e31a8a5181ea 0x23a252ac27b0cb1 0x9dc52a435b86b6) (w 0x2956523869691d3 0x25e607f8979081d 0x295e07780b51489 0x295c05a807701c5))) (q (q (w 0x1de02b80530b12 0x22c2071c39901cd 0x9f432c40e789e6 0x29660dc88d694af) (w 0xdbc46a87390825 0x6dc37485f70206 0x1ce637181b30372 0x124c3f783330585)) (q (w 0x2354448841314b7 0x29762fb810306de 0x15ba038c071092d 0x295a24bc0ab0126) (w 0x11b42494a5784f2 0x40c1b7841094bf 0x164c07f891c94c3 0x296e1ca8a5a923b))))) (q (q (q (q (w 0x1e6a531c1d50dd1 0x1e4c2074a658b4e 0x7740eb865894cf 0x7764c681b083af) (w 0x241a534c4150945 0x20cc2d649078366 0x1b9421c87549067 0x1d823aac6970076)) (q (w 0x29b629a8a6b8076 0x1a5c520c03b1481 0x1cf42a5885e94df 0x1a5c12c84f10076) (w 0x1242538c6ed0d5a 0x6ac10e87eb02ba 0x8dc4d381e7035e 0x1b8c22b816102f2))) (q (q (w 0x1ab434b82590076 0x1eec268845d107e 0x13c42a5854d0e8a 0x217c356869704b2) (w 0x1a5c12c84f10076 0x62430b41798d5a 0x1cb4268873b098a 0x1b042a6854f0f76)) (q (w 0x62621c86570dc2 0xe840bc86e910be 0x1bb412c84f10076 0x5e637286ad0d2e) (w 0xdfc21782db0985 0x7ac18f8463102a 0x1514268838b00ea 0x1eec39689990112)))) (q (q (q (w 0x153c2c785990b66 0x217c20a854b0a9a 0x1b0437583a100eb 0x13c401d86570dc2) (w 0x1ab434b86ed04b2 0x5e437386e514e2 0xef44f541798d02 0xb6e1f78568846f)) (q (w 0xa9422b818d10c1 0x154c39c88da863f 0xc7c22e84d10bb2 0x1ab434b825909e2) (w 0x236a1bfc83f033a 0xdfc37481b90312 0x1bb412c84f10dca 0xe840bc86ad0d2e))) (q (q (w 0x1b84360807482f3 0x964278803b0cae 0xe840bc86e70dca 0x1ab43768a710dd6) (w 0x14c51f40758d2e 0x1a5c055885301fe 0x62627a8a4082f3 0x280c1b183670625)) (q (w 0xdfe236849308aa 0xe2e0e1804f0bed 0x6cc1bf84638dd2 0xec39e854b0312) (w 0x20fc34b86ad09ea 0x3fc140437f80ea 0x23844ac84df081e 0x118c2b4c46d1392)))))) (q (q (q (w 0xc1c39e854b0312 0x1b8c41f837f07da 0x1d435684f50076 0x3fc03b437f8d2e) (w 0x94c12b863507fa 0x1b34166874680ef 0x6c427c805b026e 0x5b40b281ed09fa)) (q (w 0x8e4112822102c2 0x6cc03b829b0476 0x1b0445285430312 0x13d401d86570dc2) (w 0x29542a586e500ef 0x1bac35684f502f2 0x1d41bf86e70d2e 0xf2c055807682cb))) (q (w 0x152c45288551046 0xfb4372873d082a 0x1bac1bf86e702ca 0x13d403a86970076) (w 0x778d5a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14499438098204019736582),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(16,12885680192),(17,3122240455364105195389349438561857214248787978),(18,84628054184646193696653329),(19,3800385103691132379153),(20,62871522110316105037914252),(25,544755279439118145865691332752),(29,516155),(30,1053963822531436699),(32,1058449279075877039),(33,703177750965524787600633831443),(35,1878060425422651434),(53,431406460605570783159866799496143165898429933866845034012235192737798),(54,95663820357678),(56,72846488431829688939323532),(58,1135012671696584736),(59,7084387490048735100960),(61,6789203555527574118547),(63,125358554357967),(65,120960977551507),(68,13651113095330943262770),(70,92918531571846),(79,846779546229465235),(80,35063018196907348929789977),(83,132506453704913),(84,2028466290842674116885172300431366),(94,139102919295093),(95,1058449279075721355),(96,103367400792108542938767439),(108,70729097265498520043225259),(112,8117522243524672831628),(113,66498926925102680015872140),(115,1693417239149862968),(118,9298240007366338158752),(126,106115221594269),(128,106115489988753),(135,80273610948643),(138,34458075581659033186435112),(139,196819561537571),(140,102815545647238),(141,94018043199622),(142,98416089710726),(143,124804368777350),(144,14905419600110310195234),(145,91280688584446828070953002),(146,95117554827398),(147,99515601338502),(154,11806479192865622130736),(156,14630510679),(158,1324083581899038726),(162,132504104698025),(166,34714767393885933500583382057903757640672481845282),(169,101716571013289),(170,284758551601769319140658896934),(175,139102986313901),(183,10994520702001000833034),(190,837765199746654346),(191,1053937981860438154),(192,1053944578930204810),(209,13651113095330339184727),(218,1657386792527454249),(223,1139544858761240749),(235,1085466478122246230),(238,8892393618396201476266),(242,104576031423285595711594522),(247,1378133375302656018),(248,1139539913643557064),(250,1139543209493823661),(252,102266662445202),(256,14905496164052754554914),(257,126034796609696959604080660),(258,102816753819802),(261,111227078939172352819961904),(262,8375691105908857102508),(263,76171219020321841716207776),(266,7121289984850888228910),(276,14496825425),(282,7505387856700126030729720984199195),(283,1085492869287542984),(304,123617277192009961460531234),(305,103366643679386),(323,1135006073687965813),(325,833263249587486784),(326,1765446242529656878),(338,8707921672960638042284),(343,37782400143611082966302749),(346,14499591248083033849922),(355,34155954829744963448070176),(357,16617195862012337906097615703833329682),(361,72846340947968885637120134),(365,120410483171473),(368,13577380161132188983344),(369,103366643679389),(370,132506990485703),(374,132506990485680),(376,65591900464948588764602508),(377,103366643761299),(387,1139539913509396685),(390,129207784562827),(395,837768498281513018),(397,70730204205267426326708425),(399,8892393622247847706798),(400,13577312604388663500847),(407,76171219033846932370194600),(413,13577366650333239574576),(419,1053947873639292992),(429,14698537165),(431,981864992377716831),(436,125358554357905),(446,2332724719933924086383570313297926),(453,788192062968700977),(461,139103993028781),(464,16912392278),(476,124806650757288),(477,284758853980834210783664201807),(480,247605539200151558541587791890),(487,71032509456154577713086510),(499,99517480624262),(504,1139536064883155144),(509,125359158263965),(517,119310904803489),(523,8670996655219122978954),(534,20771479611374824904953459660200058906),(544,309519165997612314212440637474),(546,15638003880),(548,62642465759313500837753139731270164562),(552,13355924648408021327914),(562,2535581007851665260734022372622370),(563,124526480584157326647951440),(564,2271899778577775211286597128749090),(565,2515288693821595256373964144181282),(568,1026923531391565992),(569,9335137988668561154249),(573,1139531665762648237),(574,1080994218401956012),(575,1135037413930541228),(576,1135039063399170220),(587,12952231959),(589,517286693199637728055689100903967705489437),(601,70730278001255868624650444),(602,134706013634740),(603,16443408564),(606,72542670448848202592682128),(618,14831837208),(629,237503102304318),(637,80273610948632),(638,14315123789751604543522),(639,14942159955973048975366),(640,15089733908562725388294),(641,2535581007247460636867288379924506),(642,267427390867306544109615136794),(643,3449191),(644,125359158419656),(645,1906774311216278323433512003518490),(646,3547451),(647,2596457946921700691196017059119164),(648,3547409),(650,3547417),(651,3547421),(652,14499591230488700059682),(653,1026939473034977425),(654,3186983),(655,2028384577127457100133599765872650),(656,105562914799680),(657,3219763),(659,3219755),(660,14942313105852063088706),(661,38688024574640084908064800),(663,106115020226720),(664,3481903),(665,232756908816962648371146121258),(666,3547439),(667,1914089222441812010),(668,80273610948709),(669,80273610948710),(670,2028448957264014187361744988487686),(671,38689094494810157191872538),(673,3416379),(674,1711436585595797564),(675,80273610948722),(676,1080944184179867760),(681,3547457),(682,702641815480746012),(683,1679520),(684,1053922586415644778),(685,132505648357536),(686,111228259737975696124600400),(687,15052993570294320398402),(688,128656753516691),(689,918844286824349742),(692,5132046387855612779112312616730799),(693,3514703),(695,12953272470),(696,3383639),(698,3449175),(700,3514711),(702,37783175123059703584325706),(703,3416411),(706,3514715),(708,80273610948694),(709,111228887066912183070629991),(710,8080583734224185606283),(711,3383655),(712,6863017556718577172626),(713,14631419999),(714,3481959),(716,3383659),(717,12886417581),(719,264948790558054204299589271594),(722,1085473625686147217),(724,14698561675),(726,2596428236361089761849611649409056),(727,11677671470),(729,3383667),(730,35063091988392191936053318),(731,3449203),(734,16617195854583186365523331485872119814),(737,37783175028473663364497464),(738,1053958323832209555),(741,14564360397),(742,14020088509200773636125),(744,209465555796030),(745,100949254004974105169363023),(749,38689094508322055652769824),(750,76171219020309195453202601),(751,53174251825758665168948768517887819808),(752,230906032537662),(753,233105055793214),(754,188574834868286),(755,14765719745),(758,927820695726858321),(773,15369617503),(789,76171219020332837100937416),(804,783706608773414958),(806,837749804301860922),(808,927821796849270879),(810,927821796849270862),(812,98967590600790),(814,981864992377716826),(816,76171219020332837100945608),(817,1080960127635341424),(819,9298240006267967594703),(821,1026919683100868776),(823,13959954525),(825,792320313167227029267520159773),(827,1135006073687965820),(865,626468390451560587896213332172),(912,864786795631353905),(913,196819561537603),(914,125359158403281),(915,190773858123838),(916,38689574245281106435366974),(917,95667646185518),(918,3449209),(919,279805582223624241738196189209),(920,3088753),(921,13909421554458692288560),(922,96718234961208694821617681),(923,3383599),(925,1693417239149863000),(926,227057741840446),(927,8855301946026721869968),(928,4722888952109372784696),(929,7084252354570109820987),(930,3383611),(931,316947410622438425180156444710),(932,4722834908913844338744),(933,4280153588489666625598),(934,9298240006267967209642),(935,1026940026280878283),(936,3023183),(937,202868486029374),(938,56219773487521566980440112),(939,94018378743942),(940,6845636665),(941,235304079048766),(942,8855139778499468304443),(943,105565599940671),(944,11142315339769518096431),(945,102266258858047),(946,1544798451580813394),(947,38689795678274732215959600),(948,37783101309059610951745584),(949,129758144053387),(950,139104596893867),(951,2596309380213084992756451431940122),(952,995401079087382592),(953,1139543212648366288),(954,1026941676017680538),(955,96718788228420168709439520),(956,3481935),(957,1085473625417785504),(958,132505648308384),(959,139104395952333),(960,3383643),(961,309519769796358258534916530202),(962,138553095848031),(963,1134987379708313724),(964,864771402066083904),(965,837755852756664378),(966,309520071917033618006515884057),(967,10134568984),(968,1139536064547512480),(969,139103523545288),(970,14765596832),(971,1139531664957218976),(972,129207784546474),(973,111225898279992691517685777),(974,13872419970023470596121),(975,15637995654),(976,139104060383445),(977,1026942225639629000),(978,15369715807),(979,1085497267870892232),(980,128656685744223),(981,316950433268988321034756644893),(982,16980418780),(983,8412584591307564245094),(984,9335043409777314562228),(985,2810191),(986,10738180177),(987,1139516820342284448),(988,16443449524),(989,3416445),(990,1103507267595632840),(991,9298028306845622304814),(992,1139531666701942938),(993,16980418748),(994,9328771118),(995,102814740168794),(996,1058448728581857446),(997,932339692342608022),(998,14698152083),(999,3383631),(1000,138554572185712),(1001,34760011924706101771681818),(1002,104576326571191325424279578),(1003,138546787524713),(1004,1085473625686253728),(1005,1139543209829310624),(1006,1715935237286715480),(1007,119853613244499),(1008,1134992872366907451),(1009,837755299443515453),(1010,981890277722185792),(1011,9297942725251046023214),(1012,1612350795918393382),(1014,106115422920874),(1015,132505715417264),(1016,3481969),(1017,113259362115600),(1018,120960977551547),(1019,100953017158786137765634127),(1020,309519165923816336767138267192),(1021,792320313167227027617648738321),(1022,8634062630277010899082),(1023,103366643630227),(1024,7084382987553988771984),(1025,102816753729690),(1026,309520072064607570598071566368),(1027,9298010295746184970396),(1028,38689795655751236521017400),(1029,1135037413930401964),(1030,134704940097696),(1031,13909421561056567590972),(1032,235228254685759019721720832026),(1033,8633918497494601515146),(1034,259998541189180248672323338274),(1035,113261375381550),(1036,102815075901590),(1037,2974031),(1038,102259816349712),(1039,102814739808272),(1040,114852675792886373922201660),(1041,3416435),(1042,131955220676703),(1043,41875550224941886253657236224845815840),(1044,14056981996249687916592),(1045,101167016362023),(1046,1666400589322010674),(1047,32342381664412427247542314),(1048,11179006164834193850394),(1049,2596428236361089856426853494284320),(1050,5111763965556690314089785361506460),(1051,120960977617083),(1052,12953551032),(1053,1085492868750647503),(1054,856689267271199337875698573341),(1055,227),(1056,129207784136843),(1057,15772434571),(1058,1085496717980573866),(1059,1139543212648317098),(1060,120960977633482),(1061,851282596503797895),(1062,1139544862318485724),(1063,7084401006900703273116),(1064,3481963),(1065,981870486445580315),(1066,3416427),(1067,16443400338),(1068,13208386732862775025734),(1069,13355960682153647882282),(1070,1135002771461660718),(1071,96718788322998509864714272),(1073,7084387452663326171179),(1074,138552290484302),(1075,9297857146967152361567),(1076,1026941126060925088),(1077,132505916866767),(1078,13892730926),(1079,8855301942176215605295),(1080,13872528067959399579673),(1081,1080959577744744497),(1082,37783101309053563100954672),(1083,14564253830),(1084,113643749973271193246433305),(1085,14630568031),(1086,14765654173),(1087,119858445148206),(1088,14630510616),(1089,131956025983071),(1090,1058466322915647686),(1091,139104597270716),(1092,4612203984067488104504),(1093,38689094629935189986885658),(1094,106115490029728),(1095,8634067138824709456076),(1096,1085492869287542944),(1097,35062095688549283614097440),(1098,120409141239986),(1099,7626978365443625596448678370082841),(1100,76171219020335037466517712),(1101,287236849347507371761057022026),(1102,70730278001249820706291850),(1103,1139539913106481325),(1104,8634067138824843673804),(1105,97318457368710),(1106,228707009282110),(1107,14765260881),(1108,1085473625619144864),(1109,104575551798932480008347677),(1110,13577744960948678787176),(1111,120960172253344),(1112,13872528067961144795192),(1113,132505044336775),(1114,114363102478536),(1115,869296444586426414),(1116,7651336297),(1117,990908480013033672),(1118,120409141239978),(1119,1612350795918622790),(1120,9335137998014477091017),(1121,9335151511563212128460),(1122,129206576603341),(1123,14765719709),(1124,1080978823225868463),(1125,792320315380849830561017430048),(1126,8707921672962785788108),(1127,1058466873409741007),(1128,103366642786331),(1129,13577744960948678754352),(1130,14295892128),(1131,4612109392530448449568),(1132,132506990280809),(1134,176480206962750),(1135,38689906390261073732845630),(1136,1139543212648267957),(1137,316950433158366405036788400176),(1138,846779546028163211),(1139,139104060408020),(1140,869298643206905942),(1141,34760417753075723381891146),(1142,9335137994165515296968),(1143,284757342233196325944452268058),(1144,128657491853515),(1145,8634058125577939419334),(1146,9298244509318241714380),(1147,9335151511563212128465),(1148,7084346957107501006992),(1149,1058448728716075162),(1150,990879889489035403),(1151,15234949258),(1152,869289846577012881),(1153,117109666349102),(1154,9335137998015416795348),(1155,132506721067057),(1156,316947410474810426097557692478),(1157,13758603409),(1158,128654538801323),(1159,2170475350252355925755882562535503),(1160,76171182131347188388020378),(1161,810743601982406702),(1162,316941063208429071974319644701),(1163,12618090910408166268998),(1164,1062978719844114637),(1165,136127403826747570550662301185919206703114),(1166,1085488471106363487),(1167,139104060408025),(1168,14497218753),(1169,27808651527896491276943423),(1170,14020088509202183315548),(1171,1139516820409286813),(1172,8633859902864313901102),(1173,139104597278893),(1174,12618090910408098652182),(1175,76473450488742895968469198),(1176,1067481768373346442),(1177,37783175023970063871311901),(1178,12322888963682485272655),(1179,8855410050012246818960),(1180,16175112368),(1181,34760565381073157921366095),(1182,76473450479738995181469900),(1183,1085496717980950733),(1184,76473192009122789901680778),(1185,1860043276791971919),(1186,1139543212648243401),(1187,124524082079557739037982752),(1188,119310971953354),(1189,1058466323519676623),(1190,1139544860908953803),(1191,114852675792881974466011165),(1192,8670987639222433071242),(1193,1139544861915447469),(1194,128650444619881),(1195,9298244509318241714379),(1196,9335137998015148269772),(1197,990912328840200339),(1198,9335133493863080427692),(1199,12618090910408166268950),(1200,96718677547955175890878481),(1201,13577380161131853250608),(1202,309519769685578714351101476896),(1203,10738679955),(1204,10738704531),(1205,1058448728715903115),(1206,34760011924705551143452694),(1207,120410617757883),(1208,120410080763987),(1209,139104060350652),(1210,8633913992795529773222),(1211,120411087610010),(1212,14765686941),(1213,16443449544),(1214,8670987648019868237962),(1215,869295895300276381),(1216,1085497266528559277),(1217,16443400372),(1218,9335079442422691332250),(1219,1085481323207401670),(1220,98416425320586),(1221,869297544769216672),(1222,8892393618396201476263),(1223,9298023808193931870364),(1224,98416425255046),(1225,657601420891725911),(1226,96718788228419618215272465),(1227,2089335797133173826439968242941962),(1229,6862837375892594237487),(1230,14056995507048368701488),(1231,1878064824006098994),(1232,1022601344229814078840305811543),(1233,14020102025498757791836),(1234,309520072064607570597802934301),(1235,10134569046),(1236,986404330428121234),(1237,1026919682631073906),(1238,9335133493863080427697),(1239,41874454682641026013584121483919360029),(1240,8412526042313250930856),(1241,103366643761291),(1242,9298240006267967250602),(1243,846779546095444141),(1244,139104060145844),(1245,864790096045736000),(1246,284758551638698843234070356047),(1247,12148138130),(1248,864793943195304000),(1249,129205167136941),(1250,105558418448448),(1251,2596457949340327102683570799861789),(1252,139104395583661),(1253,1085495068847669424),(1254,1139543212648366256),(1255,100949253964441708053258310),(1256,11745247248),(1257,842269348794155155),(1258,7084360467906450227263),(1259,138548129734672),(1260,12617998475),(1261,9335151511563211866284),(1262,1139513522210095274),(1263,6899847980176219652230),(1264,71032730812578761746538634),(1265,1135026966354985116),(1266,10738180185),(1267,26599578134329822517215302),(1268,1139540463399272636),(1269,1085492869287575764),(1270,104576031423286146071388186),(1271,13355929156955920621615),(1272,102260554784826),(1273,1085471425857691816),(1274,106114684625056),(1275,106114617516192),(1276,1080981022584717456),(1277,626471412470831097305934168220),(1278,1139516820946280621),(1279,96768768655499),(1280,76473561182725833286451372),(1282,1026941122302419098),(1283,15237528568874854981654),(1284,14765654161),(1285,139102919409811),(1286,14020088509200706535453),(1287,13208386729564038815782),(1288,4612203984067756539964),(1289,132506722099376),(1290,8633913992795529773225),(1291,1139513522210095258),(1292,106115490029744),(1293,4722789864670293966910),(1294,98967590600728),(1295,132506990280872),(1296,1053941280395296874),(1297,1135020364117237831),(1298,846779546028318867),(1299,8412526040113959207050),(1300,927840490828922958),(1301,102266259095598),(1302,8634058113475324534842),(1303,1139516821147631786),(1304,8892141388229699272872),(1305,98967590600806),(1306,1139516820946329760),(1307,1909594969065898043),(1308,100953939437436430749139023),(1309,792357796103220073476047437872),(1310,869298093786661009),(1313,111528129613277717254766624),(1314,96217066455126),(1315,227057741840443),(1316,111225898279992691517825041),(1317,47283362340881),(1318,79170609094689),(1319,96213039325217),(1320,47283362340893),(1321,85767678861345),(1323,1139516821281767510),(1324,37783101250491923128770592),(1325,8892357585753643548848),(1326,1085492866333720592),(1327,1139543212648169648),(1328,16175038609),(1329,869292046472314966),(1330,124524082295753612439453713),(1331,1139536064547455136),(1332,13651108587333000773682),(1333,1360145915297792047),(1334,1950117466483327023),(1335,96720928334473789595582496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526287,get4 s2526287 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526287 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x59634b84f5148d 0x29ba0b6c4430585 0x1ba20bcc6ad09ea 0x6cc0dc81b714ba) (w 0x1b8c0b2854b02f2 0x1de03b86810d5a 0x164c1f683070ad1 0x59641f86e300b6)) (q (w 0x223a0bcc05b0b25 0x1dfc473886b0726 0x5e41f6891f09b2 0x2034271416582ca) (w 0x18d41fe80ff12f2 0x1da0c4c25304ae 0xd144fc417982f2 0x10341c983d1009e))) (q (q (w 0xfb448f84d911ce 0x1dc03a816502f2 0x5a4272852a82cb 0x1b9c41f831e859b) (w 0xd8c24981b3059a 0x6242c981650d02 0x1a5c356807500ee 0x63c25a876c860f)) (q (w 0x20fc1528457025e 0x1ba40dc82cd0dce 0x1ab434b8189060e 0x594340807700ea) (w 0x21ac18f888e8313 0x247c3bf883f1306 0xfb426f84d90422 0xd2c081855c8423)))) (q (q (q (w 0x247c206840f0dca 0x6e43bb85510fe2 0x137c12982110dd2 0x594340818907da) (w 0x139403a86ad0d2e 0x1442fb416580ee 0x224c24c85048313 0x214c1d682571022)) (q (w 0xec48e886b0c6a 0x6cc16642118b26 0x164174825705a6 0xff43c983f50c6a) (w 0x1b9c47981690422 0x1b8c236847706c6 0x185c113859308ba 0x1ba42d686e48423))) (q (q (w 0x89c0bc86810422 0x1a5c01d86170dd6 0x1dc27280750d5a 0x225a0bcc16508ba) (w 0x168c2ce85530e5a 0x252417b86170896 0x8461b1886b075a 0x103c07f89bf0501)) (q (w 0xe041c9838f110e 0x1054108888f1142 0x11b423b84790dce 0x117435686970076) (w 0x1b9437583ed02ca 0x1032166c07502f2 0x290c17042d3868a 0x1b9416686e90716))))) (q (q (q (q (w 0x139435686970076 0xb360b2845d00ee 0x84637284150421 0x221c2a9825310bd) (w 0x22844f783930b46 0x1b941088415111e 0x11b423b86e70dd6 0x139435686970076)) (q (w 0xfb40b2845d00ee 0xb34340807502f2 0x1ba441986e480eb 0x1174166868100ea) (w 0x1ab434b803b02ca 0x293203ac07709ca 0x2844375407794c2 0x1ab434b82590076))) (q (q (w 0x1bb403a807707b6 0x20c43b041658d5a 0xfbc529417982d2 0xb361fe8a528423) (w 0x1d4356816500ee 0x89c44486ea80ef 0x1bb434b803b0c2e 0x1d4078840f075a)) (q (w 0x292c35641658d5a 0x1eec2a286ea860f 0x185c11381350a9a 0xf6c356869704b2) (w 0x6e45278680863f 0x1d43568165063e 0x59637680770dd2 0xd2c34081b90ea9)))) (q (q (q (w 0x1d40788411149e 0x1ab403b86e909ee 0x1d43568165059a 0x164c05d80ee80ef) (w 0x18d447e8365134e 0x3e407a83990bee 0x1e542078617077a 0x6220b2c0f10822)) (q (w 0x8442c9861701f2 0x1d4356807702ca 0x196452b8a3c80eb 0x1de03a822b045a) (w 0xa9c15581d914ad 0xa1203bc07500ee 0x5961258251031e 0x62615682b10755))) (q (q (w 0xa12108c1c1053d 0xa2430642cd8336 0x6e42ed431f8c22 0xe2e0078a2686ff) (w 0x26aa06cc0d90491 0x114c49843cb8e0e 0x1e2223bc03f08c7 0x1a2224cc6490512)) (q (w 0x1a0c33f868f0182 0x1b3c059863289c7 0x108420e84c289f3 0xdfe27b837e8a9b) (w 0x3c00580110aa9 0x2c00885488ad3 0xdd429e45ad801e 0x19260cd84908bb3)))))) (q (q (q (q (q (w 0x1ce60ac818d0715 0x1d5636b80c10e19 0x1c523b0c27d03e9 0x18123b6c6a302d2) (w 0x4bc0f147778376 0x266c35147eb8256 0x1b640dd85f4901b 0x20c61348a3c9023)) (q (w 0x44007800b0cb9 0x16b638185ac9067 0x20ca429c2c90e1d 0x74c08048338de2) (w 0x11c41c58a2e8203 0x77c2d6485f8f86 0x8b43bd486183a6 0x1bb41d084d28ef7))) (q (q (w 0x3941ce808e91b7 0x4bc3b0408f81be 0x39623682a481bf 0x240206fc0df107e) (w 0x222438d4107820e 0x5a438c439d8e3a 0x6fc4ed47618d4e 0x240613e8952837f)) (q (w 0x12d613e8475096a 0x1e6a498c19703c5 0x25423a9c1bb0ea6 0x129c41049538612) (w 0x1c3c38987110e1a 0x15a631d85689043 0x254a41ac1291069 0xdc0be495380aa)))) (q (q (q (w 0x75432482a882fb 0x25e601d87488c93 0x19342a489998872 0xec444499b8a76) (w 0x26ae2a3864d0f0e 0xf23ecc27b0fb1 0x674437403d8652 0x806088820090df)) (q (w 0x8e2430c1d910c1 0xec11d42398076 0x8f601d823c8477 0x1eba146c03b0519) (w 0x101449a47af8dfa 0x26fe20189ce926b 0x12d24e7c4f71491 0x7442544b5825e))) (q (q (w 0x27e03e809e9097 0x5e2170c4f305c1 0xa243fd41798076 0x7d609781f48ff7) (w 0x147a49bc38f126d 0x30c4e9451f8226 0x1ee040807a93a7 0x11a2040c03b0a15)) (q (w 0x100451c4469883e 0x142e01d853e8803 0x286a24dc03b0935 0x100c4f6453f8806) (w 0x238e27788e28807 0x1aa4edc93914b5 0xe42c6406b89e6 0x924213866a93db))))) (q (q (q (q (w 0x1d5a3f6c7ed08ae 0x219439d47578136 0x22724f7c6d90daa 0x1ff41c28391057a) (w 0x1b2448b86c08723 0x1f44438489d855a 0x98a3e8c6230dd2 0x277a501c0b904d6)) (q (w 0x259c00d89ed0eae 0x78a50dc0cb01de 0x25a404782a9032a 0x8ac11680b904d6) (w 0x289e0c8838a832b 0x9e613c87eb1431 0x1b9c37481bb14d5 0x7660ec89f49433))) (q (q (w 0x249a4fac22b1469 0x110426849278366 0x1cb43dd83e30986 0x17844528a110446) (w 0x129c01d825f1112 0x28d600689ec87c7 0x10ae261842b0939 0x1f4c2c0872d0b6e)) (q (w 0x245a51cc379078a 0x15c42d9872d0856 0x10ae1bc85cf0baa 0x196032890700cd) (w 0x10c22d9c9c70c31 0x67e20a844d033e 0x5a43b681bb0bfd 0x16640cf873c8edb)))) (q (q (q (w 0x117c17085a70b1e 0x241e115898a833f 0x1eec31f8a0d0de9 0x1cec21c85c1033e) (w 0x10ac2a2498b894e 0x262c32086f707c2 0x268436a498b894e 0x173c43a834b06aa)) (q (w 0x1c34379882107c2 0x262c2fe863d0e1e 0x271e21c819e9043 0x187c3118a0d8c42) (w 0x1f2a410c821076e 0x23340bd87cb8eae 0x94c41f88210e9a 0x210c3e54a3f8902))) (q (q (w 0xdc443a8717136a 0xb0c1f088d50696 0x28fc321871b0df2 0x6cc1298557107e) (w 0x1aa3e5ca1b13c6 0x245c4af82cf012a 0x23541a584670ae2 0x1c4c07982c3076e)) (q (w 0x189c38e86fb0fae 0x19d4384871f0c0a 0x278c3e586cb0c8a 0x9ac0d9812d028e) (w 0xa9c15584bd04d2 0x4142ab819d1436 0x13341a589a080d7 0xb8424586f50eaa))))))) (q (q (q (q (q (q (w 0x13362b884390ed2 0x1c3437983e11249 0x1eec3f884cd0c7a 0x131c2df85c10b8e) (w 0x283430f44cd894e 0x1122266c4cd076e 0x1bdc3e8837907c2 0x208426687150c82)) (q (w 0x170c4444449894e 0x15a441983b707c2 0x13361298269143a 0x78c0c682130491) (w 0x87c50d84cd0552 0x1ac0ca822b045a 0x1cca109c19d020a 0x1b2e46a84c90696))) (q (q (w 0x1f5c16181bb076e 0x1c2c30286270e3a 0x6ec45c86ca8e67 0x180c38d82c3076e) (w 0x1ccc10987070c4a 0x1ac10f819513c6 0x4142ab819d1436 0x236c1a5899c80d7)) (q (w 0x18d416183e111aa 0xa9c501825313c6 0x1b7c37486e30dda 0x8ac4e186588427) (w 0x67c3738213045a 0x1b9437481bb0872 0x1ac37686eb0bee 0x1ae0828a1b0aae)))) (q (q (q (w 0x67e20988d50779 0x84e29d89c70ab1 0x1b2e2ab8371033d 0x173c3078a070d31) (w 0x1cce50885450076 0xef41cc88fd0119 0x17923aac40f0f2a 0x1a9c37d892d0076)) (q (w 0x1f2e39985e58c4e 0x1c5c51b853114d5 0x2086352871f0e36 0x1b9437489c70dcd) (w 0xfbc3e548758dda 0x1d541ed882110ea 0xa9410e80930136 0x1204141896903f2))) (q (q (w 0x6cc0c987eb02a2 0xa9c15584bd04a6 0x20fc03581050aae 0x20a44924151833a) (w 0x1bd41db8a3883f3 0x129c0fc870d0c42 0x16ac19d86a083f3 0x2224263872d0076)) (q (w 0x7e41ed840f075a 0x279444441f9894e 0xaa401d82531422 0x1a5225ec1b3101a) (w 0xeb4444803b145a 0x7e41a580590826 0x16fa0fcc1050426 0x1d5635187d1148e))))) (q (q (q (q (w 0x25a405580b703f1 0x85c2b740b7820a 0x12f443a8449016e 0x4140a8821f0eaa) (w 0xedc4bc40b780d6 0x7e631386a70fae 0x87c3aa80b70dda 0x26d205bc06b02a2)) (q (w 0x115a10bc1e3031a 0x85c1548807031e 0x8b44f1819f01da 0x24c40c6845681db) (w 0x19da10bc2a903c6 0x287401d83b71112 0x85c13d88e9062e 0x1ac08280b701da))) (q (q (w 0x8b410f819d107e 0x1a8205bc1510456 0xcea076c69f138e 0xeb41db86210452) (w 0xec51b87410fe2 0x21d40fc84a701da 0x3b425e877681db 0x6c09240ed8eaa)) (q (w 0xf34187856f12ce 0x78c498818d08b2 0x7e64f88696831b 0x85e508803b0b86) (w 0x201c0c7819b08ad 0x1e541f7818d0552 0x2dc07686670d96 0x20fc035819d020a)))) (q (q (q (w 0x2de0a8822d043e 0xedc01d88b90e91 0x189437586a50e36 0x1ac0a8821f016e) (w 0x2de4c989aa80d7 0xedc4f885b30c0d 0x1e041f087d481db 0xec2df862f0d32)) (q (w 0x5462538889098e 0x544076c4a701d9 0x6361f08a1082a3 0x632114c03b0e4d) (w 0x23a40c6c6350076 0x94c37686970dbe 0x278c037819e8893 0x12f615382ab04d6))) (q (q (w 0x1bf400780110425 0x196451083b70ed2 0x6cc4308677143a 0x19622d9c2a90202) (w 0x9a41358677099a 0x115c061811a899b 0x16cc24089d904c6 0x98e41f84cd0202)) (q (w 0xf2a266c2690201 0x12f410f822b04c6 0x286c0ec804d0aae 0x98e03584cd020a) (w 0x259c02582130a91 0x12c10944bd809a 0x140c47142138b5a 0x1c3c38686f30c7a)))))) (q (q (q (q (q (w 0x1544c5834b0daa 0x278c06880ed033e 0x2ac03d821301fa 0x94c026819d097a) (w 0x112415581930366 0x1ee08281d9054e 0x142c109c0b30c89 0x1bec33b876101fa)) (q (w 0x98c0ec807b0d4e 0xaac0c9825300d6 0xa9203dc105054e 0x1fc417044bd907e) (w 0x1c4438b8a3708be 0x1ec352871f0e36 0x6cc131819d097a 0xa9c15581930902))) (q (q (w 0x18ba03dc1050aae 0x22aa240c69907c2 0x1d2c29d42298452 0x19344c984a70076) (w 0x151c2c485490f0e 0x13403d804b0f9a 0x1ee082806b04c6 0x196401d83b70e81)) (q (w 0x133618b8a1d050e 0xb2c19f41018202 0x1d243bc843f0682 0x1b741db803b0bc6) (w 0x189c353871d0df6 0xe240a886750e12 0x1cc4b382c30156 0x12c028834b016e)))) (q (q (q (w 0x41c0cc89e30052 0x155c02684cd0262 0x8ac08084490546 0x98c0ec807b043e) (w 0x1622080c10500d6 0x13402587cd016e 0x12bc220894e816f 0x1cf43a087490b9e)) (q (w 0xedc01d83e10712 0x1c6c37c86430586 0x189437586a50e3e 0x278c08086c90ce2) (w 0x13340988107016e 0x98c03d821f0456 0x41403581d90aae 0xf141f0856880d7))) (q (q (w 0x24c2b780ab0172 0x16fc2b88781125a 0x20cc32c887106f2 0xf2c33b8a1d050e) (w 0xf1203dc21f0456 0x15c43c0892d092e 0xf841bc85450b9e 0x19dc50e88330cb2)) (q (w 0x9ac13385690796 0x286c03d82a704a6 0x133203dc77b1152 0xaa410f822b03aa) (w 0x1ac03d877b054e 0xd402e40b7820a 0xd8c2b7884b0203 0xf6c49684110126))))) (q (q (q (q (w 0x94c3ad8a110af2 0x20cc32c83170076 0x1dec0ce8677143a 0x41e08282ab0326) (w 0x196c367837b1235 0xea401582dd064a 0x13444af8189074e 0x15d409384c30a9a)) (q (w 0x17841c485bf0b9e 0x103c01d83bd0e7a 0x26439983db0902 0xae07684a70126) (w 0x54610383e70439 0x24c4f1802b0bc9 0xae0ce825302a2 0x1bb434b818d0dbd))) (q (q (w 0x278c0cf83630056 0x212c129810701fa 0x414035807b016e 0x94234894e8057) (w 0x58c28985cf05f2 0x5e4285873d122a 0xf8407983630db6 0x190c049819f0166)) (q (w 0x7ec07e815113c6 0xf2c37c83b70076 0x1bac30186a50e3e 0x212c01586710c4a) (w 0x67415581b30326 0x1ac03d877b0906 0x9605b8253020a 0x85c3a0803b0901)))) (q (q (q (w 0x1d22015c4a701da 0x1a9c1db803b11b2 0x1f640cd802b0c4e 0x85a015c253099a) (w 0x1b7c474863507c2 0xae129802b0dda 0x5a417b84590e2d 0x2cc1f0850b122a)) (q (w 0x1f640c7819b0c86 0x1a9438f83cb0df2 0x87c11582a30056 0x414035807b0ef6) (w 0x92015c0b704a6 0x41401582ab03be 0x23f402e402580d6 0x1e541b183bd0732))) (q (q (w 0xae1f78411081e 0x23541c285a9024d 0x32401c83d2816f 0x103c1de838f024e) (w 0x3f61f480a681db 0x4cc05b836b01da 0x64c0ef802b0506 0x67415382ab1096)) (q (w 0x27cc154402b8f9a 0x8ac26680b783aa 0x1ec012802b043e 0x96082806b0ef6) (w 0xae3a488890fad 0x1ae1fb80e3081d 0x1ee10f822d0999 0x38e208874f1091)))))))) (q (q (q (q (q (q (q (w 0x247a083c1290979 0x22ba0c4c47d0d86 0x624083845b09ae 0x5f441f812d0f22) (w 0x636153827d04da 0x10e41aa894308cd 0x1f3402a864c840f 0x27c41038695031a)) (q (w 0x1a5c2f886a30d3e 0x212c2ab819d03b2 0x18ca103c2a704da 0x85e36786cd107a) (w 0xea44af82c90de5 0x187c3fb861884c7 0xeb41db84130c42 0x406080856e8547))) (q (q (w 0x17da151c2a304c5 0x40404982a31432 0xf6c26b8107042e 0x6740c686cb0f2a) (w 0x212c2ab81d904fe 0x232080c2a704da 0xfb43e687750192 0x14c43bc8101020f)) (q (w 0x22942f185750afe 0x4b4103803b0bc2 0x94153826d1096 0x299436d4101820a) (w 0xaac0d9818d0e7a 0x1a9401d81d90c06 0xa9c136871b1172 0x6744258101020e)))) (q (q (q (w 0xa9c1368557025a 0x1222080c105004a 0x41e22e84d7114e 0x22ac1ed806f0821) (w 0x247c207406f86f2 0x81a10bc3ed040f 0x20cc1bc88ab07b6 0x169c2bf8107042e)) (q (w 0x15a401d873d114a 0x295c18b83cb0b5a 0x9f413f81b30202 0x27d415382ab04da) (w 0x28ba080c105004a 0x26b423a8a2708e2 0x15a2083c7c31372 0x129403784dd07fa))) (q (q (w 0xec3ad87410b0a 0x287418b8833076e 0x1be0f183cb0cb2 0x78e20787b909b9) (w 0x1e4c3c8807f0635 0x6fa103c3f507da 0xfb40ce806f096a 0x41c0f183f5096e)) (q (w 0x40410f822d0552 0x1be082802513ea 0xf7c01781130a79 0xf2404a80970a16) (w 0x24b4059889d1156 0x17842ba83b706f2 0x85e01d88a50afe 0x2c00780111335))))) (q (q (q (q (w 0x85c41983ed0f5a 0x1d0420e843f0952 0x15a41db803b0e92 0xf2c2d68a1d062e) (w 0x9b413e827f14ae 0x87c116806f04a6 0x41401289f50202 0x217c1148316801f)) (q (w 0xff4419856906f2 0xf2c0f183db07da 0x1be4fa877b0fb6 0x2cc41983ed0f81) (w 0x28840b4850b0156 0x9fc06f83170ad2 0x1964037825304da 0x67400787db0ef6))) (q (q (w 0x3e082802513ea 0x24d2012c45f05c1 0xbc4014406f86aa 0xedc31040298826) (w 0xfb420840df8dce 0xb84398873a8203 0x8a6407873a842f 0x1a242d784a708be)) (q (w 0x1a3c346868b0d22 0xb2e09f87c88547 0x85a16ec1f70239 0x1fb2178c45f094e) (w 0xedc31142f982ee 0x1d2401588b88637 0x1b941db861e8057 0x1a7c1db82f0864b)))) (q (q (q (w 0x1a5c35386a50d46 0x102178c6a10c1e 0x189a17cc2f9038a 0xdae30386250b9a) (w 0x1bb431a825f11b5 0x10341ed836b076e 0x169c2e7848b0696 0xeb401d84390e7a)) (q (w 0x9a40bb874c8713 0x1cb439d8a32874f 0x117c1db84d10baa 0xa1c33b85ad143a) (w 0x99c1348a210cb2 0x129c11443d384a6 0x1a8c34f845f13e2 0x1a8434b86a70d4a))) (q (q (w 0x99c13489128453 0xcbc50f43e79456 0xe9e1d383d2865f 0x72410f822b0999) (w 0xac1ce43d3838a 0x158c50d89e28057 0xe760828557001e 0x16b432c83b70ed1)) (q (w 0xa2c51087bf143a 0xa9c17c821f0456 0x7140e481b3051e 0xe740e483a70517) (w 0xbe6082800f107e 0x8ac48981d30329 0x20fc145419582ae 0xbe413582a7032a)))))) (q (q (q (q (q (w 0xe9a0cac105001e 0x9a411688b7041a 0x3c0ca82a90556 0x16c4f74195820a) (w 0x16fc2d384390f36 0x1c741ed854483a7 0xeb41c4840f0e36 0x1fc41058544841b)) (q (w 0x1cec2e085c70f76 0x1a7c4f884a70872 0x1a5c35386a50d46 0x74c4eb420b8076) (w 0x3b20e9c73d0e96 0xf6c37b87950f9a 0x190435185450936 0x15fc0e9871b0e3a))) (q (q (w 0x1cf445285cf0a86 0x82c0e28283039a 0xa9c42581b304a6 0x3c515810507a6) (w 0xf8c34f40ed832a 0x1c44387861f0c7a 0x3b433286c70e26 0x27c446d40ed832a)) (q (w 0xeb420783db041a 0x82c07683250ba2 0xf4c15382530366 0x41400781951456) (w 0xa1c01d80a081db 0xc5c3d78a1d0b5a 0xa9c076827711d2 0x28ac0e281c907a6)))) (q (q (q (w 0x286082800f032a 0x20fc01d84570451 0x27c41db836a81db 0x103c1ed85d111b6) (w 0x63c076802b075a 0x9ec14182530336 0xaa4297819500f6 0x41405082ab043e)) (q (w 0x1ee1f382148057 0x1ec0e7852f1461 0x63c0ee407b8ef6 0x22a41548a2b0336) (w 0xac03d813103aa 0x130a015c00f020a 0x1cb403484c5014a 0x1e6c2d885ab0a22))) (q (q (w 0xbc28f40a186aa 0x296232814c805f 0x1732076c22b12fd 0x8b441a414d87c2) (w 0x8b408341958256 0x4141548907054e 0x27d2083c02b04da 0x7d442f81c5820a)) (q (w 0xac083826d028a 0x41c0078a2a820f 0xb2402d8a28801f 0xec2f08507117e) (w 0x288418b85ad082a 0x1ebc0e483cb0cb2 0x41c08289f50556 0x516007802b13fa))))) (q (q (q (q (w 0xb8422e81ab08ad 0x16b401d85e30fe2 0x1ebc0d981c9062e 0x51408289f50556) (w 0xac4fe8107107e 0xedc4cc4145801e 0x196418b85ad1466 0x8b408287b7143a)) (q (w 0xac0a2821f0456 0x16b2083c00f020e 0x1ea0a2c7b713ee 0x3c0ce89c9020a) (w 0xaa2007c02b020e 0x41e4fa826d135a 0x7261fe827f03c5 0x27fa0e6c27d1479))) (q (q (w 0x46c3a641d3827e 0x13ec11382c683bb 0x82e29d87890a92 0x8363c4822709f5) (w 0x85618580c907ad 0x87210dc21b04a1 0x8a60fb809913a6 0x198a135c0fb12cd)) (q (w 0xa24346427b8452 0x12c2a442838d72 0xb1e02587888517 0x138217cc0510d55) (w 0x94c295436b88ba 0xe26128824b02c2 0x93412581f70235 0x31c0618548873b)))) (q (q (q (w 0x5dc0fb8250874f 0x1abc0f286aa87a7 0xb2436d41e58d6e 0xa2446e87fa87c7) (w 0x546102815087cf 0x277a1fbc37914d1 0x1c42220c3d302ee 0xf8e4af83a907c6)) (q (w 0x29aa108c2250421 0x23b41614449836e 0x74e0e581d288b3 0x112631084490bd1) (w 0x394423818f03e9 0xafc19587a688cb 0x23cc1a482b708cf 0xaf41ae845888eb))) (q (q (w 0x72c09f81b086bb 0x1cf42a585de88b3 0xfc006858c892f 0xe7201fc8bd073a) (w 0xae431544af91ca 0x216c38c44bd8582 0x1316389871f0ec2 0x13360d9845d143d)) (q (w 0x1386029805b0629 0xd22281c9c50d55 0x171404343499076 0x1054228451383ee) (w 0x1abc35b851f8d56 0x87c415454d8d76 0xdee1bd85d88b1b 0x16ae27484e50edd))))))) (q (q (q (q (q (q (w 0x16ce00480070721 0xe122e0c72f0c29 0xe8c21945cd926e 0x48421e82250992) (w 0x59c0b184ff132e 0x1d142c7872d0476 0x152c2a781eb03da 0x13940db89950b56)) (q (w 0x205a090c0f704ae 0x1b54319812100ae 0x1afc34a86530db6 0x8403a84050da2) (w 0x48602687f3002a 0xa94005848d0a5d 0x11940ca84450c92 0xf3420887950d96))) (q (q (w 0x182c026800712a2 0x48402b8105107e 0x1b72219c0ab0176 0x1b2c216879507da) (w 0x78a216c8251022 0xa9c36e822b07da 0x14120f1c25304be 0x1dec0f18179099a)) (q (w 0x18cc0b48415085a 0x78e34a86db0daa 0x150c4cb81ed0479 0xbfc296825d04b6) (w 0x10544178a6b02f2 0x14120aac15502d2 0x8b41298a1f08ba 0x6ec15582a9104a)))) (q (q (q (w 0x10540b481550366 0x1b0437086970c6a 0x78c20286eb0dca 0x15c40b84330f52) (w 0x2ac05d8121020a 0x2192090c04d0fe6 0x1cbc449882508ca 0x6dc12b8227076e)) (q (w 0x1a5436a86330c2a 0x1d402b8405102e 0x16cc07880ff0042 0x13a409080ef0ade) (w 0x20fc02687f30136 0x58442388648243 0x1cdc39681a510e2 0x20943fd854b0a9e))) (q (q (w 0x1b5430a872f044e 0x6dc27484e5080a 0xa14236882482ab 0x115c22e819b05c2) (w 0x1fc40d28161117a 0x1fec2a585510e6e 0x55430b86e5044e 0x205c0db838903e6)) (q (w 0x15c07880ff0042 0x32c50d856f0b66 0x13943f9883f0242 0x486026809b09d2) (w 0x1c34310872f0e29 0x48602c812082ab 0x78e1cf83a30b69 0x25920f6c26512c9))))) (q (q (q (q (w 0x8f634786910fce 0x48609080590b25 0x96e27489af0c5d 0x201212ec17504a1) (w 0x103212dc25b0fc2 0x26a41ec42ff8f26 0x13a4113825a873f 0x25243f888ac84b7)) (q (w 0x15f439d82f70b8e 0x10e422f84e5075a 0xf6612c85f08747 0x4bc0cd87b9110d) (w 0x11f2216c3ed123e 0xfb448f842d119e 0x154c4ca443386b6 0x16c4303860f0bd2))) (q (q (w 0x1394390855d0e5e 0x3c403a805b0042 0x21a4081810501fe 0x10cc206834b0f5a) (w 0xd141eb44cd87da 0x13fe1f6840d0196 0x14ea282c0c512b5 0x48427f84cd00aa)) (q (w 0x10cc206807f0a0a 0x14142a483ed0f5a 0x484219840d00fe 0x10ce1f682150f5a) (w 0x133615e832b1091 0x20c1cf80c90ca1 0x10142e086d489ff 0x11040e180750a9f)))) (q (q (q (w 0x40c02e80210fe6 0x3143e6856f01e2 0x11f418786510132 0x209448f842d099a) (w 0x4841f6843309fe 0x1d420286148aa3 0x17439a8441044e 0x19442d880c50aa6)) (q (w 0x228422e830f0912 0x1fcc4fc81c311ce 0x3c408281030042 0x1034207834b064e) (w 0x13fc41284e50aa2 0x10ce09083ed0866 0x14ec2a384a70745 0xe8e3c385490ab2))) (q (q (w 0xa8c295c1690a55 0x1d417881550fc2 0x158401088270e42 0x15bc07880ff0206) (w 0x26406287cd00b6 0x199c09084e50746 0xa8e10a883f0866 0x14ec10689930ff1)) (q (w 0x1e1c2a485890ab2 0xe8c1a280828747 0x1034207834b020a 0x199c09082150546) (w 0x1f72151c83f0866 0x133c21c841503c6 0x14ec2a384a708be 0x1e1c2a485890ab2)))))) (q (q (q (q (q (w 0x1f8429541e389ca 0xedc11382f1047a 0x1d40aa84e909ca 0x8426a88730ac2) (w 0x16c2b780f10206 0x199c04c80c50f9a 0xa8c1f7883f0866 0x324185839e82ab)) (q (w 0x199c090815503c6 0xa8c1ed883f0866 0x78e15b88ba82ab 0x185c21c83a10141) (w 0x70c2a786e50d9a 0x3c408180210fe6 0x26406287cd0ade 0x554412843309ca))) (q (q (w 0x32401c839e8547 0x55409082a30ca2 0x1d40fb838882ab 0x21fc39080f10042) (w 0x16c4b3856f00a2 0x622151c13909ca 0x10443cb834512a2 0x8b40c641898f22)) (q (w 0x62410384b50cb2 0x4143d289f50aae 0xa8c061807500b6 0x269c09085891106) (w 0x6ec46941898272 0x175c2fb819f0fe2 0x219c0a6805113c6 0x41402d887f0312)))) (q (q (q (w 0x30c31a80750d2e 0x1b7c27282a3016a 0x4842c486eb1106 0x15421c8139134e) (w 0x55441f887b1106 0x255a0aac1550b26 0x19820c4c62b084a 0x8720c6c8f5084a)) (q (w 0xef43f788a31002 0xf544bb8385010a 0x41402d80e901d6 0x21ac5308411085a) (w 0x5541b1812107da 0x62417789568377 0x96a0c4c9490612 0x151c08d8251094e))) (q (q (w 0x1312103c11d0f0e 0x166414d87fb07b2 0x8f42e485bf0aa6 0x139411383b70f3a) (w 0x81c2b0807509d2 0x261c02d80e905ee 0x22640c684370f3e 0x3fc078835b0242)) (q (w 0x135402a855b0206 0x2484010886b07b6 0x5541b181bb0312 0xfc0a88284831b) (w 0x3a4075895102e6 0x20fc184805b08b6 0x23d4212818c81d7 0x248407f805501d6))))) (q (q (q (q (w 0xd8c09081890ab6 0x3ae0dd815506b6 0x21dc1ae895908e9 0x3a4126418d88e6) (w 0x152c2cc844d02c2 0x117426b81b3053e 0x1e7c17284151396 0x13a427284750dce)) (q (w 0x156c07882ff10f6 0x89c03a886b07ea 0x1e940c689210042 0x6ee09c888106c6) (w 0xe6c0ac817703c1 0x6ec52f8905108e 0x248408183f500ea 0x4840c6855b10d6))) (q (q (w 0x1bac3d2815506c6 0x636075883f0272 0x1e7c16a82b711e9 0x89c49941bb88ea) (w 0x41431a8021040f 0x4e436f8411123a 0xe544b483fe847b 0xeb4440823d080e)) (q (w 0x89c4d2423d8f0a 0x22041ed80210c6a 0x21ac49080f101fe 0xc341af823d0ab6) (w 0x13a41d081bb118a 0x1bac0aa83630242 0x6343c2883f0272 0x109c24740eb81d6)))) (q (q (q (w 0xe3c4504139884a 0xfb43bf8959111e 0x3ac305859302aa 0x6ee25e88a0831b) (w 0x1b6c36e81ed0c65 0x87403a821f080a 0x2143f781ad07a6 0x14141ea82c300ba)) (q (w 0xc3c3288099018a 0xeb430584e90376 0x164c27f8a61031a 0x8407f80f10242) (w 0x3ac0aa8411020a 0x21415e81e2810b 0x3ac2c9812109fe 0x19441c285a8810b))) (q (q (w 0x2141f484070f9a 0x21607585930242 0x185431984a70f19 0x1d420286db0dba) (w 0x3c407f81050042 0xedc03a402189d2 0x124a010c1050042 0x5c40d583d308fe)) (q (w 0x19440fb825100ba 0x48408180210196 0x104c20683ed09aa 0x3ac2c98155010a) (w 0x135401080cb146a 0x214206841307da 0x1942010c0eb0b26 0xfa428284ff0072))))))))) (q (q (q (q (q (q (q (q (w 0x4843058021014e 0x8607581550b26 0x1852042c0f70bd1 0x3e42f540eb876e) (w 0x214303412181ea 0x180407c8622810b 0x63609281dc82ab 0x6320d6c85d0d1d)) (q (w 0x273c2ff418d823e 0x77619383148377 0x18ba042c1210109 0x1cf2090c60f01ea) (w 0x13b438e41e38042 0x84c37d41ed89e6 0x8f619483108427 0x235a12dc03b1195))) (q (q (w 0x84393429f8042 0x186407a86368547 0xfec07f877c85ab 0xbfe113861485e3) (w 0xc2619683330f4d 0x273a186c021148d 0x13d435543118872 0xcb627a86ae8653)) (q (w 0xd7e27984f50d71 0x17e21c4c22109f9 0x13cc36c43a181ee 0xf6627987148747) (w 0x1c3a202c4f30ded 0x1d7435c442d89e6 0x13b427a86bc8867 0x12f60ba811a88ff)))) (q (q (q (w 0x104a262c0210bc1 0xb8a1b6c36d0206 0x8444542e381e2 0x1f0c23689e889ab) (w 0xe9601083a489cb 0xf121e3c021078d 0x841e143c58042 0xea601083a88787)) (q (w 0xf221d5c0210755 0x8419f43c98042 0xd060108340867f 0xd0a19ec0210679) (w 0x8415743438042 0x13a6010850e855f 0x1eaa27ec0211111 0x843a044ff8042))) (q (q (w 0x13ae01084ea8a1f 0x1d6a295c0211149 0x842f1454f8042 0x15f6010889a8aa3) (w 0x1b224dc0210935 0x842cf406d8042 0x164e01088aa8b1f 0x237a2ccc0210e8d)) (q (w 0x843a5459f8042 0x14ce01085328b53 0x28422d5c0211455 0x8404045b38042) (w 0x17060108a588103 0x142a2e3c0210bb5 0x841bf450b8042 0x1726010880886ff))))) (q (q (q (q (w 0x1d4a2e8c0211471 0x8413145d58042 0x1ee010807a84c7 0xaa007c021001d) (w 0x841f3402b8042 0x79601081e487cf 0x125a1f1c02107c5 0x7dc4c440218042)) (q (w 0x175e2bc83a8892f 0x2022ecc0ff0c61 0x100437340818166 0x24d436f440185f6) (w 0x5a429945db8de6 0x276c209453385f6 0x17860e186028bbf 0x3ba2f1c4791301))) (q (q (w 0x151a2f2c0b901f6 0x2d4305c04d0096 0x182a315c0f101de 0x3a315c62b0132) (w 0xff4241865183da 0x1986279800e8cb7 0xcc13b877b0795 0x1c1c44885570732)) (q (w 0x18ac330871b0fb2 0x76c4ed403381e2 0x9de276800e83b7 0xce01983fd0e3e) (w 0x1c6a1ccc4ef001d 0xcc20782f10cb6 0xa2019c0f10e0e 0x104c0ed83cb0332)))) (q (q (q (w 0xdbc53085a50a5e 0x180c330871b03be 0x1894019864301e6 0x31c4b5403381e2) (w 0x196e3dd852a8c57 0x1a3a331c55309d5 0x180a332c289009e 0x189407c8667809e)) (q (w 0xbc2338c0330d76 0x1c6c1b78a6113b6 0x6cc338868f0372 0x190c07c86030e0e) (w 0xcc35d862501ea 0x6940b0824685e3 0x2e42f2860b00fa 0xa6409a82530d4a))) (q (q (w 0x78c2a8854b0a62 0x180c07a86430cca 0x1aec278862501f2 0x1aec31282270066) (w 0x94c1b5407d8066 0x152c2d382990912 0xe5c27b81e3044e 0x103c38d834b06d2)) (q (w 0x1c7c1fe8a610822 0x1994078870700fa 0x3d432180f90c06 0x1f601986bb0c4a) (w 0xbc403e804f00d9 0x189407c86030cca 0xdfa019c0330d76 0x13d4010407d8512)))))) (q (q (q (q (q (w 0xbac17388848043 0xbc61db8610848f 0xeec016818702dd 0xec35b81e50a9a) (w 0x15fc2bb885106f2 0x1abc35d80c10ae6 0x14c4f0402d8d56 0xbc4016416f907e)) (q (w 0x1ab435a805b02de 0x149c01d86930cf6 0x40c077402d851a 0xdae3bc8342851b) (w 0xbec1bfc3ab0aee 0x28c03345278592 0xeb4206834b0c22 0x7941d280d301aa))) (q (q (w 0x159c288857f0aea 0xcdc1a1856d0aca 0x2062051c3bf07b6 0x28c31880d381fe) (w 0xbec049803b0d26 0x28e29382c9088e 0xa342a6c04d1381 0xec34980a30be6)) (q (w 0xbec49185270126 0x2a449140a38592 0x16042ba83ab012a 0xec61da83b1078a) (w 0x3021dac2f10d59 0xf142c085750762 0x1ac435a850306f2 0x5435686ab0c9e)))) (q (q (q (w 0x184435786bb0156 0x1ad403786b88763 0x28e1bc80a28a4f 0xfb4305c3ef0509) (w 0x19961eb8205095e 0xf0a2ecc3e10bb1 0x86a338c5730afe 0xec34989c1006e)) (q (w 0x19d604c809b0f12 0x128c24e81fd0781 0x27b408e41fd8076 0xfc0c7825103ee) (w 0x9cc48843c18196 0xe440b98845049a 0xf04003800900b2 0x20fc01d86930196))) (q (q (w 0xfb42e688368d2f 0x3fc14288470d7f 0x20fc077825103e6 0x1641c8804d0d2e) (w 0x1a4c06580070cea 0x1afa361c0090076 0x57407f8285139a 0x8741028801045e)) (q (w 0x1a5c07786c3047e 0xe4402b804d003a 0x32c003867500b2 0x1afe004803b0d26) (w 0xfb44438857106d 0x1594411882c8d87 0x20dc17b83730686 0x1b2601d86930fea))))) (q (q (q (q (w 0x1ae443784a70141 0x142417a84370886 0x1af436484070812 0x79c23886110d86) (w 0x17cc33d86bf0496 0x7c00c85210a06 0x2402c804d00ae 0x3bc07884e70d66)) (q (w 0xec34980cb0cea 0x1e2200cc6970d76 0x814114401f93da 0x144a050c0cb02a2) (w 0x239c229832b09c2 0x1fd441b850500f2 0x28407f828507da 0xfc00f81f704a2))) (q (q (w 0x19d407786970032 0x1abc01d86930196 0x17640f886bc8033 0xcfc2b2857f0786) (w 0x7e00c83790d66 0x7c1aa82370d71 0xc4c18c82b7057a 0x19d435980ef0072)) (q (w 0xbdc19b8019077e 0x22442ec83b0803f 0xd540f886b90d7a 0xadc15e8779067e) (w 0xf2418983190b06 0x7c05580c71382 0xefc01d86930d66 0xbdc19b801906f2)))) (q (q (q (w 0x25c16f853c803f 0xedc496806713ce 0x35405683df07ba 0x3fc31886110162) (w 0xf2405580ef01e2 0x14442bf85750786 0xcfc2b685650ace 0x19d4354864f0d62)) (q (w 0x1ad201cc01906f2 0xd2c20683ad11d6 0x268a01cc0190072 0x117423686bd0bb2) (w 0x20fc22a403f89ce 0x15cc3dd8067807e 0x104420683ad122e 0xd2c19c83550d72))) (q (q (w 0x1e600c82fb0d6e 0x1ad42d385710181 0x5dc22e87210912 0x64273845b08aa) (w 0x302050c03b0d26 0x282056c9350f66 0xedc03386b9107e 0x19e3dd80190c22)) (q (w 0x103c35a83ad0159 0xbec35b805f00ce 0x7c01c80790032 0x1594281834080bf) (w 0x7c01c807900be 0x1534077401f866e 0x40c33a803b0d26 0xe400f85f28073))))))) (q (q (q (q (q (q (w 0x115448f82d2803f 0x1ae4437821680bf 0x64273842b007e 0x87c091403f88ba) (w 0x10e42d887670a6a 0xd2c35c886f0aba 0x114c205840d08da 0x5840b2805f08ba)) (q (w 0xe741db825102a2 0x15430881f70ac2 0x40c07f852100b2 0xec34984e701de) (w 0x20fc33d86ab0cea 0x1644e0405f8d6a 0xec349805b00be 0x21a00fc01f0d56))) (q (q (w 0x1aea02fc3830122 0xfd402f401f803e 0x7dc06d815102ca 0x15402c8521073a) (w 0x7c01d8693066e 0xb40ce867501de 0x16f2033c019077e 0xfc3e980270952)) (q (w 0xed400a86310c22 0x210c22a805d01fe 0x248c35b85f305ee 0x1aac28180a30072) (w 0x3bc35a819d00ce 0x1aec1bc883f005a 0xefc33a864f0d62 0x9e00f83db0032)))) (q (q (q (w 0x15d435a83b50181 0x1aec1bc83c50b02 0x7c1ed80270156 0x9c06185210032) (w 0x66356803b0d26 0xf2200fc37909a9 0x1054487402786f2 0xe60d3806c805b)) (q (w 0x11fc47c883f108d 0x123c22182ed00b6 0x1e4c1f682e508ea 0xd7c1b1813910d6) (w 0x13d4349403f88fe 0x1e627a86ba80cf 0xbc41d2408786f2 0x18c42c985810aea))) (q (q (w 0xcb41fe83db09ea 0xfe41f688f3058a 0xd7c1b1847f10d6 0x1d4043823100ea) (w 0x21ac1f6832d0462 0x932043c35f08fe 0x21c03384f51382 0x11b447982d109ae)) (q (w 0x1e4c1fc83ed007e 0xd8c09c847f10d6 0x6ac0bf406786be 0xba45098067006e) (w 0xfc23c846d11e6 0x4e41f683f90f26 0x11fc1af836310d6 0x19e1b18138807f))))) (q (q (q (q (w 0x9a043c05b10e5 0x17144fd409185ee 0x784095808d1306 0x164074805b07aa) (w 0xbbc24784790fde 0x1044173888506be 0xfc23f83ed05d6 0x28e27a86b68143)) (q (w 0x282058c4f51375 0xbac18583ed10fa 0xd24239803f08fe 0xae415d82e706be) (w 0x1042050c03f08fe 0x26141f8836301d2 0xfc18182c3071e 0xd7c23f80a100ce))) (q (q (w 0x23409380b081ab 0x22cc10a8083024a 0x11fc06a835f07da 0xd8c05088b481ab) (w 0xd7447840db86be 0x25641af412386be 0x36c01f847f060a 0x28423f86b30246)) (q (w 0xfe27a80db01aa 0xd9401f40a19412 0x36e27a86ac81ab 0x19c3c9847306d9) (w 0x35405083ed007e 0xca401fc35f08fe 0x35627a86b48143 0xeb448f845d0776)))) (q (q (q (w 0x36c03c80a30142 0xb044ac888f065a 0xfc1ca82bd071e 0x61c11d40a188fe) (w 0xfb445041238316 0x247c1ed83c2842b 0xde42b9845d0afe 0xcb417d80c10776)) (q (w 0x11fc06a80db042a 0x28c01f8329075a 0x4b409880b0842f 0xfe43bf40b18266) (w 0x8dc4ac8216846f 0x1e4050847f0162 0x40c1b484108143 0x286050835e842f))) (q (q (w 0x103a168c7650749 0x299a169c3fd0212 0x231a16fc10306da 0xde406d42e587fa) (w 0xbb63be8a6685d7 0x287a175c2eb00f1 0x25cc140812902be 0xc9c447846d11c2)) (q (w 0xf4441b89eb081a 0x2c419682e507da 0x57e050803f08fe 0xbc6226881b1269) (w 0xd7c1b982eb02bd 0xc0e17d857c85d7 0x123c21b802d01b5 0xd7c20a844b08ba)))))) (q (q (q (q (q (w 0xbec1e1858310a2 0x230405180d505d6 0xfc1ed87930812 0x2841af80b105da) (w 0xcfa016c32d08fe 0x105422585a10ad6 0x28c22e82fb01aa 0x103442684d90696)) (q (w 0x11fc050835f005a 0x174c06d402d865a 0x16e420687790696 0x1054181849d07b6) (w 0xfc41f893d0146 0xd7c11b82eb0142 0xb4252832d08fe 0x12fc168402d81aa))) (q (q (w 0xb4620a82c90b6a 0xe92181c7791269 0xb4418185770972 0x28c06a82eb0592) (w 0xd2c1c9884d01b6 0xfb40af840d13d6 0xd7c058802d077e 0xb603c847f0142)) (q (w 0xca203cc34b067d 0x251a016c03f005a 0xde41e2403f83c6 0x28e1bc83aa8143) (w 0x2332058c6630535 0x131206ac455064e 0x136206dc49f0b6e 0x7c36d415f925e)))) (q (q (q (w 0x24040df82a885a3 0x196c26841bf84fa 0xc0e139847a85d7 0xcfa182c1b9007d) (w 0x267c295430b8802 0xc9e08580ec8633 0x185a194c7790aa1 0x13b4015432b81e6)) (q (w 0x3c403a80770dda 0x29840ed84128057 0x20c4297865906de 0x76e01580f103be) (w 0xcb61b785df14c1 0x9bc171433981e2 0x294c015833903ae 0x1bb2015c1db0d5a))) (q (q (w 0x3c403b81d78732 0x1962015c02b0dd2 0xac41881d9120e 0x2944356402b81e2) (w 0x269c2f240778056 0x18d401580750096 0x13cc531402b80ee 0x75a03bc00f0cb2)) (q (w 0x185c079863504fe 0x1dec374802b0bee 0xcac31a41d781e2 0xac2fb81d711d2) (w 0x8b4115807683af 0x3c40eb82a9054e 0xae01585f7060e 0x1de22f84ef05d5))))) (q (q (q (q (w 0x1060cd81970081 0x12ca0ebc7e503c9 0x20320edc2c30a12 0x6a60d381a90eda) (w 0x174a0f2c8bf0d69 0x16fc44b426f8652 0x95c28542e38a96 0x70c2e342eb8166)) (q (w 0x1e4c20382f4860f 0x276c20842f58812 0xce625384fe8657 0xd2616485d70a9d) (w 0xe221aec1c3053d 0xa7414d81bd0382 0x10441fe81ec86bf 0xe0e1f681ec86cb))) (q (q (w 0x2cc22b81790e29 0x6cc351817d107e 0xaac129826d09ae 0x27d42d6822d054e) (w 0x1ee420881bf0d1a 0x51437b841313ea 0xe0c32081ed13ea 0xb41a5841106ca)) (q (w 0x9ea0a2c02d020a 0x50c09f85ad0412 0x9ee0a183a6837f 0x63c13d821904a1) (w 0x50c25741bf837e 0x50e0a183a7037e 0x6c40a981930b59 0x9a42d641538412)))) (q (q (q (w 0x8ba0c9c209045a 0x54a0dfc1930412 0x253418a41538286 0x1ff433283ed1306) (w 0x3fc142893b0dee 0x16c36c80ef00ae 0xedc38781530486 0x4a40ab82cb0e2a)) (q (w 0x188c0c986e9037e 0x54e029871b0412 0x64e0fb80570a91 0x14c0a18153043a) (w 0x54e02981928287 0x54c1258057074d 0xe9c12e41438286 0x50c04c809b0a92))) (q (q (w 0x54c029849682a7 0xde433841438286 0xf8431f4153922e 0x11e450f41938e32) (w 0x6e40d041bf8252 0x9ee03c84108343 0x3406685c50ff9 0x297c0ac8772819b)) (q (w 0xb2e07f879482b3 0x276a1b2c17b1365 0x71c33543838e4a 0xe260f984590362) (w 0x1b3206dc41501b5 0x1b6c36b86d507ee 0x6e419d43938d9e 0x28e16480a28677)))))))) (q (q (q (q (q (q (w 0x1bd2181c3f90605 0x62044c6f90112 0xb42a783998512 0x12841bc8088874f) (w 0xec613186ce8113 0x1c6c35d807d0d1d 0x9942f543b58066 0xf460bb8456878b)) (q (w 0x1b3a1a0c3550681 0x3a1f8c69512de 0x7dc436440189ce 0x21b2204c24b080f) (w 0x102e01d86790186 0x102c01d84090cf1 0xec20386788813 0x17c1f683ce880f))) (q (q (w 0x1f14436890d0e56 0x9d4139840704a2 0x1fc205840904e2 0x1a1c33f84e71206) (w 0x174213ac03b0cf2 0x1a242d78681035a 0x1a3c34883e109ce 0x32c34180b90c5a)) (q (w 0x6b601d86790156 0x5921e7c09910d9 0xe740fb815101fe 0x3bc02a805910da) (w 0x100401d8679079e 0x6b633f8275035a 0x6b413ac4010731 0x31c0ba821a835b)))) (q (q (q (w 0x100602d81ac879f 0x247c24888c90819 0x7f2203c2bd0572 0x154c2db82a1037a) (w 0x117422685a30b3a 0x1b3c02f8379080e 0x87c36686530da2 0x1b5c36d841504a6)) (q (w 0x3e40d5816111f6 0x13c2fa86150032 0x3fc0b282f5028e 0x15c16b84e7001e) (w 0x8141c5815d02b6 0x1b4c40187ff031e 0x6b411486d512ce 0x1a5406181f700e6))) (q (q (w 0x239a0a3c03b0802 0x51c3fa850508c6 0x56c07f816505ea 0x63c4b3838b02ba) (w 0x1ffc0078803040a 0x30c0fb822905ae 0x1b4c27380570caa 0x6b401d84010d2a)) (q (w 0x1a520a3c1ad00a6 0x26432a803b079e 0x10040d681470136 0x6b650a89b0828f) (w 0x7341c5c4f30b59 0x7b408681d913ea 0x20fc15288f2821b 0xfe43c984d705ce))))) (q (q (q (q (w 0x1e4403f84110202 0xd144a841cd854e 0x7b441f88c31086 0xaf446a8397072a) (w 0x4a43c889f7039a 0x41409681ed045a 0x7220e6c00f0746 0x1e5a0e4c10b01da)) (q (w 0x7142d641d9820a 0xb143e941c583da 0x1fc20288f30166 0xf6c1fa83f907da) (w 0xedc0e284b503b2 0x1ba438d86410c46 0x72427987030d46 0x73400783a303da))) (q (q (w 0x716276867680ff 0x1e8c0ea89e301da 0x10444a4818913b6 0xd8c09c81050ab6) (w 0x1dea076c07f001e 0x1fc07681950216 0x1044239879281db 0xd8c09c87910202)) (q (w 0x1fc07681050217 0x1f6c4fa8a2881db 0x3b403f81050ef6 0x1fc13b86dc80ff) (w 0x19840a1407f81da 0x41408340ed80fe 0x9e4116838b0736 0x20e400781ed021a)))) (q (q (q (w 0x1fc00781ed04da 0x99c0e240ed81da 0x28a2083c1c5111a 0x22a408389f50216) (w 0x1fc00781050ef6 0xfdc357407f81da 0x1adc35a86ad0d76 0x1ad406d86ba81db)) (q (w 0x272a06dc02d0d6e 0x1fbc4f5416d82da 0xe5c07141898586 0x109c51340e3881e) (w 0x436086802c832b 0x9aa0e4c3f30efd 0x13c412d40b5816a 0x7661fe887c839b))) (q (q (w 0x21e212dc3330999 0xec339426789da 0x68614481a084d7 0xf42108c4f50421) (w 0x13b419c40418082 0x9e649c838284ef 0xc2209cc1391131 0xec2994289856e)) (q (w 0x41e083802c858b 0xdea07dc0fb0a35 0x6406d43098562 0xcce20388e681b7) (w 0xa3e147802d0539 0xa2214ec4f30b91 0x33c51a4289857e 0xd160cd880a8673)))))) (q (q (q (q (w 0x83a067c0cf04b9 0x83e00781ed020a 0xaa411581d50389 0x83a115c1ed054e) (w 0xfa438582c301fa 0xfb40f684ed07d6 0x9e449040fd801e 0x26c2b741cf839e)) (q (w 0x116c18783cd0f0e 0x754083817d0f9a 0x414209877b04f2 0x13b438580a7039e) (w 0x7b407e883f07d2 0x76a053c00f07da 0x155c2f3807f066e 0x29c3ca84ed0e16))) (q (q (w 0xa9207ec00f020a 0x19dc0ce852f091a 0x3f4324883f00f6 0x10443bd8795088a) (w 0x13b40f680a7020a 0x4143ba40fd801e 0x13b438580fd0196 0x51207ec0a7001e)) (q (w 0x13cc300414589e6 0xe3c4ac888e82fb 0x4043d6889106ce 0x4344fc87b0839f) (w 0x103c4fa8795039e 0x3c03f83370202 0x29e08280a701fa 0x176a07ec4ed0df5)))) (q (q (q (w 0x12c02441d58616 0x298401480dd066a 0x77c2d2836f0ef6 0x66c0384029820a) (w 0x77c2d280290332 0x202014c10506de 0x191438c876105f6 0x13b4353404989da)) (q (w 0x4143bd80b680e3 0x3762768212816f 0x12603881930091 0x67c246833701a9) (w 0x3740bc804913c6 0x71429781b300e2 0x1dec083822b04a6 0x1ec00780a701fa))) (q (q (w 0x20fc03f8105016e 0xf6c3bc827a8093 0x2cc11d80810a82 0x15fc337840280e3) (w 0xb14535834b0a5a 0x94c15481b301bb 0x288417d816900e2 0x67418b80e50166)) (q (w 0x9b442f40718772 0x20cc2b4807101fb 0x1dec053804913ea 0x1fc08280b700f6) (w 0x93 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14499438098204019736582),(5,1026919682631073927),(7,1581184),(8,1026919682631073939),(9,657604719695413264),(12,12885426239),(15,38689869393186286123597850),(16,76472675054370233000591392),(17,3122240455364105195389349438561857214248787978),(18,13577366650333239762992),(19,12765664862997775466522),(20,16174817425),(21,704545),(22,1572993),(23,247610677356250354299502420008),(25,933921),(28,1360182749138649126),(29,516155),(30,128657693171867),(31,4722659250934043246624),(32,1058470169796796589),(33,703177750965524787600633831443),(35,1878060425422651434),(36,16174817436),(47,539805936838494968243631079571),(50,82215848109291018760847368),(51,16175112399),(53,959370085461631116),(54,11677450286),(55,12322934004626561294353),(58,12886425686),(59,4612208498113751007292),(60,183632468238410),(61,1085473624612405294),(62,508942496047685664),(63,1581134),(64,27808651491857247890653213),(65,120960977551507),(66,85771571175457),(67,1080977719686602801),(68,916146359274931756155043242034),(70,92918531571846),(71,56826155070416369027793036),(72,12766061192959392145434),(79,103366643605651),(80,12765664863547799822362),(81,103367400792108542871592982),(82,2329668603827925542803029412029136331589442111276283396130),(83,1794241),(84,2028466290842674116885172300431366),(86,34760417753075723381899343),(88,4722659250934311747616),(90,10537296017),(91,16174817453),(94,139102919295093),(95,1058449279075721355),(96,103367400792108542938767439),(102,8634062628076712738963),(103,986391134678147211),(105,12550643862),(106,8707921672962785812686),(108,8633923006042299809964),(109,1053947873706115122),(110,396173154694659617522658435098),(111,15704342617),(112,8117522243524672831628),(113,1103507267797082272),(114,76473450479738993033724076),(115,1693417239149862968),(117,113255671062606),(118,13651644576717525745714),(125,125358822367377),(126,9334921798841533825192),(128,139102919458976),(133,139104395845792),(134,16107315329),(135,80273610948643),(138,34458075581659033186435112),(139,196819561537571),(140,102815545647238),(141,94018043199622),(142,98416089710726),(143,124804368777350),(144,837755296960430113),(145,1414190210337841178),(146,95117554827398),(147,99515601338502),(154,11806479192865622130736),(156,9298244509318241820880),(158,1324083581899038726),(161,131953946124400),(162,16107184209),(163,639039),(166,14020088509200706527261),(168,57128644874321996278841478),(169,34760011924706101771714630),(170,1080943082922844193),(172,1139543212648169641),(175,76473561187221736735260878),(178,76169411027718040785748122),(182,8892357580804968546473),(183,1058465773025452207),(190,131951060066320),(191,1053937981860438154),(192,1053944578930204810),(196,8892357585203552157872),(198,9298240006262598221958),(202,130304208887976),(207,13960282272),(208,11142342363015744405542),(209,13651113095330339184727),(212,747788327911460538985312804902),(214,70730573000521916825854124),(218,1657386792527454249),(221,911194596387658596399815712833),(223,139104395591853),(226,1135006073687965825),(228,139104395944141),(230,11806479192865622130720),(231,76473450412181152413106336),(233,132502896582795),(234,1504330933032583247),(235,856725237389638869256472363034),(236,16980246685),(238,1053957225595887754),(241,27717009470),(242,13208733510033478303808),(246,16913399937),(247,1378133375302656018),(248,1139539913643557064),(250,139104395690157),(252,12482977850),(254,61479127529774408629106222923300225042),(256,1819518574713471015),(257,126034796609696959604080660),(258,102816753819802),(259,37783175023970063871090713),(261,594269252683394874096916750368),(262,864771402066083897),(264,11806208975237504303121),(266,9335106464020589822156),(267,125359091253393),(269,102815746965655),(276,102816686661779),(282,7505387856700126030729720984199195),(283,16980517069),(284,1414163272303001626),(286,1053963823470985419),(291,1058466323519627465),(301,15906595021),(304,123617277192009961460531234),(305,103371200875429273300230166),(307,13872514556610761654297),(309,96718788228419618752167965),(311,316944992623171196288982704190),(314,516143),(315,4612203982417817985053),(321,1080969475363045439),(323,1135006073687965813),(324,16175046861),(325,1080944184649629808),(326,10335994001),(327,11806208975238779502624),(334,508963388647784504),(335,562985691509030944),(337,23287824446),(343,4611978786491248934941),(346,14499591248083033849922),(354,32342123342444150420537391),(355,864771402535845952),(357,14765596829),(358,9298226471827102138524),(360,510069985206415126354668797978),(361,139102717714577),(362,981870486714064929),(365,120410483171473),(366,102816350814342),(367,139103523504273),(368,1657386792527913008),(369,1020135437826027015093325398041),(370,16980312221),(373,4722776346173823598621),(374,1139543212178473120),(376,267427391051787510490409328682),(377,103366643761299),(378,76473118406817720896331912),(380,105562847690816),(383,113254932684857),(385,139101979762861),(386,38689795484596856347287584),(387,38689795484596856615600145),(388,2332724718724998253256490438705158),(390,27717009467),(392,13577312601638273818641),(395,837768498281513018),(396,4722888963653842223154),(397,131948912255063),(399,105564793724952),(400,13577312604388663500847),(402,835673),(403,12953493661),(404,22482518078),(405,1085486821167988896),(406,132502963617937),(407,9298244509314483323048),(409,9335115478367206768815),(412,14698373259),(413,111225787599529898595065903),(414,1504246261309063238),(415,183623811194954),(416,1504264403250888721),(417,183623744045126),(418,1135037413930401981),(419,1053947873639292992),(420,38689426653311919024750614),(429,14698537165),(430,4612194960923368357905),(431,64474048483584463971274007394321170449),(434,129205234262155),(436,125358554357905),(437,233651523108934),(438,14497161361),(446,2332724719933924086383570313297926),(447,3210102807430582288406),(452,72846193189350567685996710),(453,1080962878159519873),(456,8634062628074497917066),(457,13651644576718465384498),(460,12885418031),(461,139103993028781),(462,846779544618745990),(463,120410080493714),(464,8043428983966091452445),(466,1540279456911474758),(467,28724166703),(468,1540279456911376406),(469,1540278906820018198),(472,846816880928945627130434871318),(474,1080969475363061820),(476,124806650757288),(477,284758853980834210783664201807),(480,120409074016390),(481,1558296054712647754),(482,5756032738067560767504),(483,1558296054712582170),(484,1558295504352788506),(485,98967590600818),(488,1062978719843836079),(489,1058448728514576531),(492,131957099864170),(497,12618500737974256984086),(499,4722659247634904252433),(504,7748560363537964843066),(507,111829881547431942942285874),(509,125359158263965),(513,12765628834750780792858),(514,131956026122330),(523,8670996655219122978954),(534,16107184230),(537,8855301932278463569979),(544,8670811983991410868358),(546,15638003880),(548,91282533105685083189534744),(552,13355924648408021327914),(556,132502896591017),(562,9335137998015013798062),(563,1085481873164558536),(564,277331515939561726010775109666),(565,2515288693821595256373964144181282),(568,1026923531391565992),(570,8892384605701536342214),(571,130305953980587),(574,1080994218401956012),(576,8043618171438351753274),(588,7084333430913241235519),(589,7708172398800220013494626989596701),(599,846779546028163206),(602,139103993077933),(603,16443408564),(606,842269349062525062),(610,28186771518),(618,4722780864068645797914),(625,103371201285304118458114094),(626,1139543212648104124),(628,316950432973831408656149200956),(629,28992077886),(636,8043708243427744768027),(637,80273610948632),(638,563013181245997112),(639,38690238436154151035953181),(640,15089733908562725388294),(641,113262583144512),(642,120960977641619),(643,3449191),(645,576493741612023834),(646,3547451),(647,576524529883922488),(648,3547409),(650,3547417),(651,3547421),(652,14499591230488700059682),(654,3186983),(655,7342742365850772844723108072390698),(656,105562914799680),(657,3219763),(659,100954161239715879185809425),(660,14942313105852063088706),(661,27918336062),(664,3481903),(666,3547439),(667,1914089222441812010),(668,80273610948709),(669,80273610948710),(671,4722776353871411855422),(673,3416379),(674,1711436585595797564),(675,80273610948722),(676,1080944184179867760),(679,28723642430),(680,28455206974),(681,3547457),(682,702641815480746012),(683,1679520),(684,1053922586415644778),(685,132505648357536),(686,111228259737975696124600400),(687,15052993570294320398402),(688,128656753516691),(689,918844286824349742),(693,3514703),(695,12953272470),(696,3383639),(698,3449175),(700,3514711),(702,35063091961364546388115530),(703,3416411),(706,3514715),(708,80273610948694),(709,111228887066912183070629991),(710,97866601668647),(711,32342381650910976496189482),(712,6863017556718577172626),(714,3481959),(716,38689869460746876463071270),(717,12886417581),(719,4722888963654916128830),(724,522479686094880830),(725,12483674158),(727,11677671470),(729,563013181514432572),(731,3449203),(736,4612194960923368480800),(737,37783175028473663364497464),(739,4722659250934311682080),(741,14564360397),(742,1080979922871271568),(746,38689795660246588066226193),(750,76171219020309195453202601),(751,1085489020191244448),(752,648581026087968817),(753,1139543210836074669),(758,927820695726858321),(773,76170481082996101823758508),(789,129205167079563),(806,837749804301860922),(808,16913400001),(810,927821796849270862),(812,98967590600790),(814,981864992377716826),(816,1581169),(819,11744985104),(827,1135006073687965820),(869,1080977173689663632),(912,864786795631353905),(913,196819561537603),(916,38689574245281106435366974),(917,95667646185518),(918,3449209),(920,3088753),(924,1049464069583937707),(927,8855301946026721869968),(929,7084252354570109820987),(934,9298240006267967209642),(936,3023183),(939,11476852874),(940,6845636665),(943,105565599940671),(945,102266258858047),(949,129758144053387),(952,995401079087382592),(956,3481935),(957,132504104542368),(960,3383643),(961,309519769796358258534916530202),(963,1134987379708313724),(964,864771402066083904),(965,837755852756664378),(967,10134568984),(969,139103523545288),(970,14765596832),(971,1139531664957218976),(972,129207784546474),(973,111225898279992691517685777),(975,15637995654),(976,139104060383445),(977,1026942225639629000),(982,16980418780),(986,10738180177),(987,1139516820342284448),(988,16443449524),(989,3416445),(990,1103507267595632840),(995,102814740168794),(998,14698152083),(999,3383631),(1001,34760011924706101771681818),(1007,119853613244499),(1008,1134992872366907451),(1009,837755299443515453),(1011,9297942725251046023214),(1012,1612350795918393382),(1016,3481969),(1021,96718788228417968880746513),(1022,8634062630277010899082),(1023,103366643630227),(1025,102816753729690),(1033,8633918497494601515146),(1034,259998541189180248672323338274),(1037,2974031),(1038,102259816349712),(1039,102814739808272),(1041,3416435),(1046,1666400589322010674),(1049,981883686357368922),(1051,120960977617083),(1055,227),(1056,129207784136843),(1057,15772434571),(1060,120960977633482),(1062,1139544862318485724),(1063,7084401006900703273116),(1064,3481963),(1065,1080925489059192903),(1066,3416427),(1067,16443400338),(1068,13208386732862775025734),(1073,7084387452663326171179),(1079,1080969473349263407),(1081,1080959577744744497),(1091,139104597270716),(1095,8634067138824709456076),(1096,1085492869287542944),(1098,120409141239986),(1103,1139539913106481325),(1104,8634067138824843673804),(1112,13872528067961144795192),(1118,120409141239978),(1119,1612350795918622790),(1121,9335151511563212128460),(1126,8707921672962785788108),(1128,103366642786331),(1130,14295892128),(1136,1139543212648267957),(1139,139104060408020),(1143,284757342233196325944452268058),(1147,9335151511563212128465),(1149,1058448728716075162),(1151,15234949258),(1153,117109666349102),(1155,106115422920864),(1156,316947410474810426097557692478),(1157,13758603409),(1163,12618090910408166268998),(1164,1062978719844114637),(1167,139104060408025),(1171,1139516819335520305),(1172,8633859902864313901102),(1173,139104597278893),(1174,12618090910408098652182),(1177,37783175023970063871311901),(1178,1504258906229702735),(1181,34760565381073157921366095),(1182,76473450479738995181469900),(1183,1085496717980950733),(1184,76473192009122789901680778),(1186,1139543212648243401),(1188,119310971953354),(1189,1058466323519676623),(1192,8670987639222433071242),(1193,8670987648569691291822),(1194,128650444619881),(1196,9335137998015148269772),(1198,9335133493863080427692),(1199,12618090910408166268950),(1200,96718677547955175890878481),(1201,13577380161131853250608),(1203,10738679955),(1204,10738704531),(1206,34760011924705551143452694),(1208,120410080763987),(1210,8633913992795529773222),(1213,16443449544),(1214,8670987648019868237962),(1219,1085481323207401670),(1222,8892393618396201476263),(1223,9298023808193931870364),(1224,98416425255046),(1225,657601420891725911),(1227,2089335797133173826439968242941962),(1235,10134569046),(1238,9335133493863080427697),(1243,846779546095444141),(1244,139104060145844),(1245,864790096045736000),(1246,284758551638698843234070356047),(1247,12322906976431257542726),(1248,864793943195304000),(1250,105558418448448),(1252,139104395583661),(1253,1085495068847669424),(1254,1139543212648366256),(1255,13577312602188029632529),(1256,11745247248),(1258,7084360467906450227263),(1259,138548129734672),(1262,1139513522210095274),(1264,71032730812578761746538634),(1265,1135026966354985116),(1269,1085492869287575764),(1274,139101174407328),(1279,96768768655499),(1280,76473561182725833286451372),(1282,1026941122302419098),(1285,139102919409811),(1287,13208386729564038815782),(1291,1139513522210095258),(1296,1053941280395296874),(1297,1135020364117237831),(1298,846779546028318867),(1305,98967590600806),(1309,792357796103220073476047437872),(1314,96217066455126),(1327,1139543212648169648),(1328,16175038609),(1333,1360145915297792047),(1334,1950117466483327023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526287 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c06e89270389 0xc9c419807b00fe 0x4143bd80a70092 0x7140074071816e) (w 0x1ec0ce80e501bb 0x2dc02483270772 0x23a072c1050ef6 0x71402e827f0062)) (q (w 0x25a42b7800f0036 0x39451080710156 0xa403f8337062e 0x124193807b033a) (w 0xa605b81050ef6 0xc9c01480fd01b9 0x4143bd80b70092 0xa41c5800e8053))) (q (q (w 0x65c4dc86508093 0x241c01482690552 0x9b43284071820a 0x1c4024822d054e) (w 0x1260148105120e 0xe2a038c4f30c81 0xaa415381570f2e 0x7b44fa827f07fa)) (q (w 0x1ee0828029001e 0xea2047c4f30d45 0x15d406b8069013a 0x159c1ed85110a2e) (w 0x1e541db80f30ada 0x1b2c31182c9126a 0x6cc21686610dd2 0x8b415382ab04a6)))) (q (q (q (w 0x5140be8105066e 0x1c4059807f021a 0x23c053840500f6 0x1a60148049001e) (w 0x6cc16284b507b1 0x9f43db82a90b56 0x27d404780690716 0x3c20281ed028a)) (q (w 0x29c08280290092 0xca4037400f80fe 0x12619481d48053 0xc6441180890fbd) (w 0x124c39c848e80d3 0x1be3cc846f01aa 0x24f2038c2270c1d 0x206c1a1406f80de))) (q (q (w 0x994353407b88a2 0xe9203fc7e10c5e 0x65422d40898592 0x214c36c408f88aa) (w 0x1d60078074813b 0x1ef2053c8730b8d 0x2de1fe82d30f2a 0xb435c89630d69)) (q (w 0x1ae42f986ab06aa 0x35e1b5855081ab 0x216206ec2fb067d 0x1acc3c940e58592) (w 0xff431d8792820f 0x18cc12b86aa821b 0x5e60b486d6828b 0x5f601682a303ad))))) (q (q (q (q (w 0x142a0c9c3b705c5 0x39429d416982d2 0x1894484861e832b 0x12dc46141998c32) (w 0x22f20e2c2b70572 0x75e13984df0322 0x1bdc38a83f70e1d 0x12220edc6e90e36)) (q (w 0x1fc40ed81df8372 0xe6426285510b6e 0xb44db856301b6 0x11742528303001e) (w 0x64412481e7032e 0x137c23c889f038a 0x1ee4206834b04e6 0x36e0eb812f1256))) (q (q (w 0xd2c4a480e90825 0x76c02880870912 0x15442db87f101da 0x51c007802d098a) (w 0x9240f3803d066e 0x11740c88273049a 0x4bc4dc80db07da 0x26e201ec39b04e6)) (q (w 0x1b32043c273025e 0x4be0a383f105a2 0x19a4386813b06f9 0xf1c0d387170dfe) (w 0x207c0dc84d50806 0x16dc1aa835101da 0x1b402485850a6a 0xb42a784eb098a)))) (q (q (q (w 0x10e44de40ed8156 0x1a2434586810d06 0x3c07683990d1e 0x1a341cc801e81db) (w 0x3b4374871b0dee 0xb410c81b1025e 0x8f41ed8231001e 0x934055824903ce)) (q (w 0x65c0c882f3070e 0xfb41fa8273010e 0xf601e839b01b6 0xde400f88d10631) (w 0x9cc0fa803c810f 0x89c0078630807b 0x173c2a240db8c0e 0x180c1bc83c30f02))) (q (q (w 0x9941f085f705f6 0xc8c22540ed8be6 0x524218412f863a 0x105434f4149829e) (w 0x91c161414f8d42 0x15ac1a141919296 0x297c0ac81e0832f 0xb44e280d682b3)) (q (w 0x1adc17d80d78032 0x246449e41c58d5e 0x15c29d41d788da 0x14c07780c303b7) (w 0xd2c2b580dc83c3 0x11f422784950b42 0xaf41fa833308ba 0x17c0b081ab02ba)))))) (q (q (q (q (q (w 0x1c4c50b8251045e 0x1ad4192859b1266 0x7dc0f080ff0c7a 0xefc3888229043e) (w 0xf4c386814705f6 0x1a7c1cc86890186 0x96c473405f8076 0xa141c083ed042a)) (q (w 0xf0444a87fd0412 0x7dc1e9805f0de6 0xcdc29d82290186 0x78407f8053028e) (w 0xec34f83990d12 0x17e1cc868900ae 0x1bbc38281a30dc1 0x14aa0d1c4210836))) (q (q (w 0x9438b406980d2 0x17fa012c7110e3e 0x7862fc85fd07ee 0x1cfa0f6c873007d) (w 0xe3426742098256 0x9842af84ad0a1e 0x78c2e7854b0532 0x78c2d38487087e)) (q (w 0x89426080a4841f 0x26c2aa40a58442 0x22c431e42138132 0x13cc0f185bf01b6) (w 0x99c3034219894e 0x1043a6422b81b6 0xbec05980268083 0x3761aa80dc845b)))) (q (q (q (w 0x81e31682070c19 0x1d7a118c3990d1d 0xc4395423b81a6 0x3fc48180ef01c2) (w 0xe64273875f0172 0x14c02b864c8063 0x1d406086a4847b 0x25a2123c57103f2)) (q (w 0x15c326825b81fe 0x34c12ec0530076 0xbec1bc837e84c3 0x278416485590a8e) (w 0x26404d88ff134e 0x51c19b82610126 0x9761df825d00a6 0x97407f896903b5))) (q (q (w 0x70415041db80a6 0x3b402181fd0292 0x154c28b85950b6e 0x161c2c18581009e) (w 0x163c1e184e9030e 0x3d413283e109ce 0x51c17d84150032 0x51c1db893a8087)) (q (w 0x526164896c81db 0x15642a383790085 0x1e3c087853913c2 0xefc29d88ff134e) (w 0x26c04c8147066e 0x10e0ed80530426 0xbec2dd85850785 0x151c2ac83f706f2))))) (q (q (q (q (w 0x79c0fb853b0b12 0x8140d7821c821f 0x2784087825102ca 0x51c19b83bf107e) (w 0x16243c18546821f 0x76c08780ab0186 0x9941f080430996 0x181a021c0570032)) (q (w 0x190c4f0863f01da 0x14c19b83bf107e 0x10c0a3863d0c6a 0x1a92021c1db00a6) (w 0x3b601d8043094e 0x3b426982470b9d 0x120434f814709ce 0x10c03f83bf0076))) (q (q (w 0x10e00c81db0996 0x81a076c9670479 0x10c1cc80190b5e 0x1a02087c0430462) (w 0xf6c01841af8732 0x1512018c10f0086 0x1eec34580bf04a6 0xeac0a4857305f6)) (q (w 0x1a2416480930e56 0x6bc1bc81470732 0x10c3af810f0462 0x10c087823b0062) (w 0x10e3a8879a8063 0x2802018c00f0061 0xda405b806b008a 0x1161fe84111216)))) (q (q (q (w 0x12ba020c1770081 0x3e42a982a104a6 0x87c49a86250ada 0x30c11487110dd6) (w 0x1b6c2a386030bda 0x16c02b8053009e 0x13c2f086bb005a 0x94c24186bb076a)) (q (w 0x3c01d86a50496 0x15c029854680d7 0x1a3c05fc1f7016f 0x1ac01d86a50732) (w 0x2dc347406b801e 0xec35283990186 0xf2a035c00f00d6 0x63c10281ab0bba))) (q (q (w 0x33c1c882510452 0x1c7c01886f9112a 0x1ac38d8147066e 0x3c1cc868f11f6) (w 0x11a067c03b0d4a 0x24d437c856505f6 0xbd41a5845d0a0a 0x56c24a84911396)) (q (w 0x2dc10e82d702ba 0x3bc0e5813f00ae 0x9cc0b087570796 0x285c125825100a6) (w 0x23ec38b8711019e 0x1bac0a383370e0e 0xec352806b0e36 0x11e00783990d1e))))))) (q (q (q (q (q (q (w 0x1a3c02380c3016d 0xec352800f0732 0xec05f86a4808f 0x9d43474047808e) (w 0x1ae2758047808e 0x1aea05bc0bb1409 0xcac2ad40bf844e 0x43e2ef8410819f)) (q (w 0x2fe312800f017d 0x1c6c0d981030659 0x1fec182803f0c06 0x154c35d8033017e) (w 0x3c016868f00d6 0x178c0fa406b808e 0xc8c235413f82b2 0x56602d806a8293))) (q (q (w 0xfc0d7c1c30ccd 0x70627b806b008e 0x11c1d682e30c49 0x76e00786bb0066) (w 0x8611383b70041 0x1bac2a7856b1269 0x3c01680470696 0x7d638881590db6)) (q (w 0x3c35d80330381 0xb241a140bf817e 0x75c38b86eb05f6 0x1c440ac86db107e) (w 0x5661f686f90ad6 0x10340ac80bf0e35 0x3c016854f03ea 0x7d40ed4159808e)))) (q (q (q (w 0x11c007802d03c6 0x2fe05f871b02b2 0x15ac38889350dd5 0x11c007802d0a9e) (w 0x5661b186db0696 0x56437581930c49 0xb4019804703c6 0x920acc00f0d76)) (q (w 0x1ac14f86a50082 0x1c7c35d883f0066 0x1c6c0f185a7017e 0x11c007802d02b2) (w 0x1c6c35d806b035e 0xd02012c00f02b2 0x2cc31840338086 0x10e4378a6a8083))) (q (q (w 0x1da023c25f0b65 0x6dc2f4406b894e 0x2fe19489be80ef 0x17a20acc3fd081d) (w 0x1e841de41af8386 0x6620e0c46d128a 0xec30b8105005a 0x1e4c1c7815f075a)) (q (w 0x18740cf83bd12f6 0x88408a415f8c2a 0x60c1e48027044a 0x14342c2829b0472) (w 0x95c17585c70aa6 0xb430884eb0a9e 0x76430380b3020a 0x185c01d861b01e2))))) (q (q (q (q (w 0xb2082c61905f6 0x456295802d801e 0x2cc0c1c4030afe 0x10441ed83fd0c0e) (w 0x188401d8619020a 0x57c15b82b9042a 0x2ce31186150382 0xeac1bc83b70c31)) (q (w 0xfb40e741058752 0xf520afc10b05da 0xd8c067419987da 0xba41b08474819f) (w 0xb427541cf888a 0x7d619c839083b7 0x153a0fbc0310d4d 0x255438a41fd805a))) (q (q (w 0x7960f286b8840f 0xa62118c02d0541 0xb42634239805a 0x8f601684c88477) (w 0x1212123c02d0985 0xb4243425d805a 0x98601684d084bf 0x78a134c02d0915)) (q (w 0xb427f41e3805a 0x9d6016850e84db 0x154213cc02d0989 0xb4394427b805a) (w 0x9fe016849a84fb 0x2422142c02d1205 0xb41864299805a 0xa8601685988537)))) (q (q (q (w 0x14fa151c02d0b3d 0xb42e342a5805a 0xaa601687fa854f 0x1752155c02d0a15) (w 0xb41f342c5805a 0xb4e01684d485a3 0xfa00fc02d003d 0xb4135403f805a)) (q (w 0xb8e016835e84d7 0x9ba174c02d0691 0xb4014426f805a 0x12601680488053) (w 0xc1a053c02d014d 0xb405842eb805a 0x21e01680868163 0xc120b4c02d02d1))) (q (q (w 0xb40f642f3805a 0x1a6016806883db 0x83a0efc02d03bd 0xb4019420f805a) (w 0xb601680be8067 0x1a8a01cc7210071 0x95c05840bf8866 0x1ad428f86ae8607)) (q (w 0x61e0c38814860b 0x60a183c1290bb9 0x13ea0c1c03107c2 0x105429b430b81f2) (w 0x14d40ed430d84f6 0x1b401886828633 0x7dc34c431d8d22 0x78c2a541f78076)))))) (q (q (q (q (q (w 0xc9e21c8a0e8647 0x51c2dd85790181 0x1a7c0a782a3093a 0xcc4070432986f2) (w 0x15d413c40e18586 0x129411d42c392be 0x2de07f80b68657 0x1aac31983030d29)) (q (w 0x10602086ae8607 0x1ad20e2c1c50d55 0xac17c80190532 0x3cc2f9836d075a) (w 0x18c430881070ee2 0x7a083c3fd0996 0x3bc1cc82f98156 0x12c02782130c5a))) (q (q (w 0xc7c17c89668427 0x13c10980f509f6 0x3c4015804d0096 0xfb408382d5010a) (w 0x3c083c3fd07b6 0xb5611382d08427 0x9c2ac82fb0ca9 0x2ac06187c705f3)) (q (w 0x8e61918238865b 0x31606280c90c99 0xc8e03f87430d79 0x1c02198c3e10141) (w 0x108c36988cd04de 0x9be3788427057e 0x1aca199c3ed0f59 0xfbc31d8265001e)))) (q (q (q (w 0x1a72132c3db0b66 0x7c043882d0466 0x16dc13286f106f2 0xa1c2d9827904a6) (w 0x4cc098812d0cee 0x7e371802507b6 0xebc1d980a501cd 0x16a439687bb0fe2)) (q (w 0x196413c811504f6 0x3c4dd82871466 0x19dc362865f0832 0x21e0998131025a) (w 0x1de442482f70679 0x28cc13d826f0592 0xb04098812d0266 0x1094247834b003e))) (q (q (w 0x1c0c03386d3084e 0x12ba00fc6e3010e 0xf4402b88a10c16 0x1bc4065800f13aa) (w 0x51c018869d066e 0x4cc33b801f0076 0xafc098812d0846 0x15f200fc4270582)) (q (w 0x105417d81530976 0x1c0416489bd06f2 0x944668a330cb2 0x108c0998147066e) (w 0x109c15f8131025a 0xccc37887ad07b6 0xde43714087803e 0x1bc43d683db04fa))))) (q (q (q (q (w 0x1c0400f8333010e 0x84c0e1828e814b 0x3c02889bb0bf6 0x19c38181db0aa6) (w 0x4b409980a50da6 0x10a426d82530262 0x7c04387ad084e 0x1b4109807c814b)) (q (w 0x1a7407e83d11376 0x58403380810e06 0x23c22b88cd05ee 0x4b42118133014a) (w 0xaec08682bf0262 0x109c21484db04a6 0xccc37887ad07b6 0x7e0128087003e))) (q (q (w 0x19e191807f0d25 0x4203fc01f0f25 0x7c0054011803e 0x20600f89588017) (w 0x7c2043c01f1121 0x7c4f5408f803e 0x39e00f8416814b 0x272a07ec01f0f45)) (q (w 0x7c238410d803e 0x4c600f898c825b 0xb7a099c01f07f5 0x7c07d4153803e) (w 0x7c600f821681f7 0xbd210bc01f05d9 0x7c0b64233803e 0x6b600f81ac82db)))) (q (q (q (w 0x38a132c01f0711 0x7c03740e3803e 0x11600f804480df 0x6220c8c01f0321) (w 0x7c0af4189803e 0x38600f80e082bf 0x21a00fc01f016d 0x21e15e82b70266)) (q (w 0x29205bc307065d 0x29615c83ed128a 0x141c1d284bb0e45 0x7f415182790af2) (w 0xe6436381338d82 0xac415982ad0cfa 0x4ca137c025001e 0x9415882b3055a))) (q (q (w 0x149429181ee8267 0x128c0a5813d0956 0x208c21a8723093a 0xe942bb85730b2a) (w 0xec3608613076e 0xacc15686c70266 0x67415880030002 0xb1a000c02504de)) (q (w 0x4ce05a8003809a 0x1a8a0a5c17d0d59 0x89c31341438286 0x2405a805c82fb) (w 0x3d413540b5801a 0x3c0a1828283df 0x15c06241438076 0x643b1803b01da)))))))) (q (q (q (q (q (q (q (w 0xec0fc40c5801e 0x1f4c3da80ac83f3 0x1a7c0fc80250592 0x1d8c0a380ed0156) (w 0x1a6400780750032 0x61a062c03b018a 0xeec21784510952 0x192c350814f0652)) (q (w 0x15dc42885950592 0x1a7c0a383790112 0x2382076c0010076 0x4bc4df418783ae) (w 0x61c350814f01da 0xcdc4e4831703f6 0x20fc00780190ec6 0x1de41df81f70592))) (q (q (w 0x51c060857710a2 0x17c2076c03b0d3e 0x50c21c89cf0206 0x314007801901da) (w 0x51c06085770fe2 0x170a076c03b0d3e 0x19a0ebc6a700ce 0x8c411d8253017a)) (q (w 0x15b42b385530e5a 0x170a05ec00f0032 0xd9c233423b87b6 0x75a137c315056e) (w 0x3c01d83db07da 0xcdc137808283af 0xec029864d028e 0x3c00c876300ae)))) (q (q (q (w 0xd0c0d980bc84df 0x20c28282f70312 0x1c40eb826f127e 0x3fc02b80530c9a) (w 0x20fc07880190ec6 0x1a640a3869f0592 0x273a041c00f0076 0x1c421c823d0e62)) (q (w 0x3c00c81470076 0x1a7c05ec1030be2 0x31407680830286 0x9403a81f90076) (w 0x3140fc80bc81db 0xee01d81430d3e 0x20c1df806f03ed 0x31441f807503f2))) (q (q (w 0x4ac0a38337004a 0x11640e981290302 0x3b400c87630076 0x20e19c803b801e) (w 0x1a2c041893b0d05 0x51c00783990d02 0x20fc34485af1086 0x20e0078399004a)) (q (w 0x22f422b81990599 0x3c0a3833701ce 0x1f9c11d40bd8076 0xe6444388370d22) (w 0x31601d800f0032 0x1bc05683550285 0x8fc062831d0d06 0x34c25b8385017a))))) (q (q (q (q (w 0x7410e81f3050a 0xec19b804d0bde 0x20fc0a386890d02 0x16bc04184990e56) (w 0x9400c831f044e 0x137200ec00f0732 0x15c41ed85bf0656 0x39c27187d30486)) (q (w 0x2ac065831d0d06 0xc7c2d78227003a 0xb2401d8019066e 0x940a386890d02) (w 0x76041800f0732 0x51c19b80cb03e9 0x16bc49d40838076 0x7434580830d06))) (q (q (w 0x1a243408147004a 0x17200ec00f0732 0x3406189670206 0x51c19b801d0012) (w 0x24ec32e401d8076 0x11044c985590106 0x1624012814701d2 0xec11480530a76)) (q (w 0x26b2041c01d00ae 0x91412081b104ca 0xc410e878703e6 0x32c3e3811902de) (w 0xcdc02b808301de 0x740298229028e 0x12f410d40318076 0x26c01d801d0452)))) (q (q (q (w 0xbec2ac40838062 0x14ec4c9816f11de 0x31c06587c7134e 0x26c01280830156) (w 0xcdc00e82290062 0x160a00ec03b028e 0x156419682fb06d6 0x30c06383370f8e)) (q (w 0x15c0a382c90076 0x32c063883f13c2 0x940a383370076 0x2a416c808e8063) (w 0x7c42f78023012a 0xbf42bd82850a2a 0x3041ed83df07ba 0xb2410f87d311de))) (q (q (w 0xe643238685028e 0x3c00e831f002a 0xedc18f40238002 0x8c4944083801e) (w 0x18b4012808311de 0xc424c831d0d06 0x31c0558399028e 0xec05c80c30196)) (q (w 0xe643444023801e 0x14ea018c023001e 0x15c01d80c3018e 0x1a02011c0230062) (w 0x31c0618023148a 0x8e007803b0732 0x18c03080650285 0x15ac11881d50386)))))) (q (q (q (q (q (w 0x168c2d085530a22 0x640a386df08a2 0x13c2fb802b043e 0x5843ff82530dce) (w 0x814117815d1006 0x1a0402980570b12 0x3c011803b0732 0x11dc4734031803a)) (q (w 0x8cc0188a0b0a0a 0x5740ad80d302ca 0x8144018967045e 0xb5c16e89a70b12) (w 0x1b9c20a8147066e 0x15c01180530882 0x7401d83990d02 0xc63728025001e))) (q (q (w 0x1860a382fb00f5 0xd2c1aa84950285 0x51c2ff80df015a 0x105403040638062) (w 0x51c01882c900c6 0x70c21c803280c7 0x660078019028e 0x125422e834b05e1)) (q (w 0x105400c81430922 0xc416486f50bf2 0x222019c063028e 0x3941db85970af2) (w 0x50c00c85ff0bd2 0x1ff41b98381021a 0x51c19b82c90066 0x440ae804f0062)))) (q (q (q (w 0x74011803b040a 0x6ac08d809900be 0x5c402b8161001e 0x9401d817702ea) (w 0x16fc21c823c8067 0x138c4e685710286 0x87c0a38337063a 0xe643448031003a)) (q (w 0x40c2f7405f801e 0x6600783990032 0xd0c04482f712e1 0x99c2df87cf0ae2) (w 0x640a189cd0d22 0x55c0ae805f01de 0xc7c10f817313aa 0x8c01d8025003a))) (q (q (w 0x3c1cc86890592 0x1a0a00cc1470062 0x63c03087ff03ea 0xcdc345817f082a) (w 0xe6401b802502c2 0x8c01d8033001e 0x17e0a380310592 0x1a2402f83b70031)) (q (w 0xdc395831f0062 0x814019800f0732 0x66011801d0076 0xec00c88030039) (w 0x2a415240198046 0x7600c83b3075e 0x76a011c01903f9 0x61c03740318032))))) (q (q (q (q (w 0x2c09689dc8067 0xee00c81e28017 0x29aa02fc00f0d71 0x6403687150632) (w 0x18e11381ee80c3 0x1ae40f1854b0c82 0x188c12d8019001e 0x94c11380b080cb)) (q (w 0x1a8c06186230496 0xb7402f801900ca 0x194351800d0012 0x1bc07a805e80df) (w 0x34a02fc6410c46 0x194351805f0132 0x19600c81a680bf 0xa3a037c0190349))) (q (q (w 0x64157407b8032 0x23e00c84fc8107 0x9e204ac01904e9 0x6408a40a98032) (w 0x2f600c827a815b 0x1402060c01904f9 0x429440c58002 0x3a6000855e81bf)) (q (w 0x12076c0010569 0x6414c40058002 0x1b600c806c81eb 0x2052086c001132d) (w 0x6415041158002 0x4a600c85b28233 0xa72095c019054d 0x6416241438032)))) (q (q (q (w 0x55e00c82d2828f 0x6a201fc019007d 0x64108415b8032 0x5be00c82e282bb) (w 0xa20b9c01905d1 0x6402440298032 0x29e00c80a68093 0x2c20bbc01905d5)) (q (w 0x6417940b18032 0x61e00c81ec8303 0x862034c01900d1 0x6410741898032) (w 0x6401040018002 0xb600c802c8043 0x1aa01cc0190071 0x640c9406b8032))) (q (q (w 0x64e00c8302831f 0xb0a023c019008d 0x6418641a58032 0x6a600c8238834f) (w 0x4ca00cc0190295 0x6dc0374133801e 0x6c612980b08297 0x23820e6c1cd0c09)) (q (w 0x7a410141d387da 0x95411084b10116 0x149400280ed0a32 0x218c35b4005827a) (w 0x3b622e81a68117 0x65e16481970045 0x62632281890c81 0x2142f980f30c61))))))) (q (q (q (q (q (q (w 0x6cc249886e81e7 0x17c407c869283af 0x13e027806c83b7 0x1a4c31880470d79) (w 0x7460e8806c83c7 0x1b20e3c1c700d9 0x6941d8417182e2 0x7a61bc826c834b)) (q (w 0x97a0f6c37904ed 0x15120f7c41d083e 0xfbc1f6877100ce 0x19b20f8c3bf07b6) (w 0x1b72088c1110342 0x23dc08041f58b82 0x38e1f6815f01c6 0xa4c1a681b50001))) (q (q (w 0x6e4035833b08be 0x1a5435086a30d4e 0x601d85a70d36 0x112a080ca6b0e19) (w 0x117421e81a7005e 0x25d409b8131141e 0x7ec0ce86a10d36 0x5c0b9402f835a)) (q (w 0x464217813d0982 0x522098c4150592 0xa4417082690316 0x4f621c8221044a) (w 0x188c30d86090c3e 0x18e409e4149844e 0x5220d3c0bf0c52 0x9a438a41ad888e)))) (q (q (q (w 0x42402241b5840e 0x4bc230825c808b 0x213c0df82808213 0x29605281d309ca) (w 0x4be03e813d0301 0x9a20cbc2fb032d 0xeb41a58143052e 0x3c41fe81590822)) (q (w 0xd1c0f241438872 0x10443ca837082b3 0x4e61778138837f 0x34064830f073d) (w 0x181c13f86188193 0x1bec1aa802c83a7 0x1c7430286dd1446 0x15e02b806c805b))) (q (q (w 0x1b202ec19d00b9 0x6740bf41cb8396 0x5d60ba806c82ff 0x1b2029c05300d9) (w 0x6ac036405b80b6 0x7960ce855c8357 0x25420fbc19d0b15 0x6744a041f9833a)) (q (w 0x7f64e4806c83f7 0x1b2101c9e100d9 0x27fc036420593a2 0x83e512806c840f) (w 0x254a108c19d08c9 0x11640364219833a 0x8c6257806c845f 0x1b20a8c19d02a1))))) (q (q (q (q (w 0x67440942298452 0x8e647d806c8467 0x33206cc19d01b1 0x67405340cd833a) (w 0x61e0ce8186814f 0xe209fc19d027d 0x12f40364039833a 0x2d60ce80b48477)) (q (w 0x1b2030c19d00c1 0x74c313402f805e 0x676129812a80db 0xffa0e0c1c105c9) (w 0x104446a82890322 0x7320c8c3630ab6 0x70c01f41cd85a2 0x8f61d0863683a7))) (q (q (w 0xd8c0858103027d 0x8dc0408216827f 0x7d60fa86d88103 0x17f20edc1db0c1d) (w 0x17a210bc71306ba 0x44c088423f939e 0x17fc07b863e8223 0x1b2c1fe82ca8227)) (q (w 0x189a120c0f1010a 0x17a2121c60501f2 0x74408742458206 0x3e431041d186de) (w 0x8d401340f98bfe 0x2a42db80230b0a 0x9e1bc80ad10aa 0x1a8c2f8807103a5)))) (q (q (q (w 0x8d6031863683a7 0x1282097c5c1025d 0x12ac0f580e906ee 0x59c0b1810d018a) (w 0x4ec037835706b2 0x21bc2f981e500e6 0x1abc02885210072 0x193c35886b90d6a)) (q (w 0x86419b800f0d26 0x14d401d85a7107e 0x16c05485b70062 0x17c190861e8073) (w 0x87422b811d08ba 0x87c41f82270f1e 0x1bc0b08065026e 0x1cc08640c58a6a))) (q (q (w 0x21bc062818681d3 0xe402c805100aa 0x3c01d80310b4e 0x1972062c02500b6) (w 0x26c04c878f125a 0x50c0c6410d8126 0x3462a4853b01a2 0x25a411e809103f1)) (q (w 0x34441f802b01e2 0x14402c80ef0156 0x20fc01c8219021a 0x16142bc802b01e2) (w 0x16c01d85a70046 0xe601280c500aa 0x1a8438a812f0e19 0x44401d85a70dfe)))))) (q (q (q (q (q (w 0x82a048c0310a6a 0x3c04540c59326 0x1a7c074864c8117 0x614535816b0d36) (w 0x61c053809103fe 0x56c437806f0116 0xe4007805100aa 0x24602d80310a6a)) (q (w 0x3460c0858d0341 0x10a048c0590121 0x1a4c35b804380a2 0x16c01c80310a6a) (w 0x25a42ac40e9801e 0x3c402880550226 0x44e3c58120821b 0x193407b89690c5d))) (q (q (w 0x14402a80430be2 0xc429a80f1021a 0x3c02d80390122 0x18c201cc05901d2) (w 0x864357827f04b6 0x4fc41f85210d7a 0xe43498337004a 0xec2e780230b0a)) (q (w 0x3c02d80310a1a 0x75c07680248087 0x1adc045805114d6 0xc41b185350086) (w 0x16c00786930d6a 0x1c416840438072 0x10c02d8337103a 0x1d40c784fa8117)))) (q (q (q (w 0x3a607f89690123 0x19c058822700d9 0x173c011858501d2 0x3c09f83630a1a) (w 0x154012883f0432 0x10c018803b0116 0x17aa076c05b0072 0x152c113806305a2)) (q (w 0x3a407bc4490076 0x22c028805506c6 0xe401d80310a6a 0x16402d80ed0086) (w 0x25a408581908087 0x3c401c864d0117 0x1e22074c04300aa 0x3c402c80550116))) (q (q (w 0x96410681a88117 0x6cc0c8824312d2 0x22c067810b00a2 0x3c02a805901d2) (w 0x22e02180f10072 0x10444a4813901f9 0x22c1b1855b0216 0xe601c804301e2)) (q (w 0x189c30c81ed0c0d 0x6dc122810e8087 0xec095818f0366 0x33e02b85488117) (w 0x1a52074c05f00a6 0xfa076c03902f2 0x3f614f812b027a 0x1aac35a80290be5))))) (q (q (q (q (w 0xa603a8039001e 0x8fa085c0210c29 0xfb408584390042 0x4ac03181ae821b) (w 0x152c00780670312 0x8430f410f8536 0x7c08783ed021a 0x74c14d85a700ea)) (q (w 0x43602780390052 0x17c2087c04f0051 0xe434a869f0622 0x45c3f880fc8243) (w 0x3f605e85950872 0x7402980730025 0x28c07a87e9002e 0x70c2fa85f90592))) (q (q (w 0x15e4223805701fa 0x165421c81170046 0xb3c0024017817a 0x4240c583590602) (w 0x4ac1348027117e 0x57420a832705c2 0x17d436b86cf0386 0x21443f880ad0072)) (q (w 0x10e408b80310aa6 0x6ea002c0bd0b2a 0x10e400b800501ca 0x2f42ca87f10072) (w 0x1d6401f4005809e 0x48400285fd0386 0x1605e87f1009e 0x5e36780eb07c5)))) (q (q (q (w 0x5c164832504c5 0x140874017820a 0x2a42db80750346 0x3240674005821a) (w 0x81c067401d80be 0x87c2c8402780be 0x9c0d98209007e 0x17c00786b9009e)) (q (w 0x24c18d8172804f 0x1c5408c8137004e 0x1b6403a809d003a 0x76002870f0072) (w 0x1bdc03a831b01e9 0x1436c870f003a 0x3fc07140058072 0xa7c09586dd028a))) (q (q (w 0xe400785f50386 0x104415e80e0803b 0xfbc05d81bf0596 0x5140bb402781fe) (w 0x1ce01c800f0bea 0xa002c0050049 0x17ca001c1030f9a 0x1ad421c8003028e)) (q (w 0xe400786b90d56 0x1340628074813b 0x3c08187cd0096 0x6b400e40a3800a) (w 0x3c437803f053e 0x14053829b0b4e 0x3940d3401d83a6 0xe400780270177))))))))) (q (q (q (q (q (q (q (w 0x3140d68100818b 0xa6c2d3829f003a 0x1d405e85950a62 0x21bc01f80a704ae) (w 0x760e9800f000a 0x29c00e8027017d 0x27401c800f0146 0x3d200ec025000a)) (q (w 0x1af40a98075075a 0xe4355869304fe 0x4cc3188025001e 0x16142a187bb0be6) (w 0x10e401180ad028e 0x1ae435586b50d5e 0x112013c039001e 0x7d40a285c1035a))) (q (q (w 0x2f43f8800f0d2a 0x1f412981810072 0x11600e8005004e 0x3c05a804b0419) (w 0x1f8a051c04d0072 0x170412b80a30176 0x60403a804500e2 0x14013800f00fa)) (q (w 0x7405e85950fe2 0x11402f828a808b 0x4f2022c025009a 0x2f43f88217005a) (w 0x6fc0fb8100805b 0xb41fe81d9035a 0x21bc3f881ef0302 0x2f42988111001e)))) (q (q (q (w 0x1d403e85c10072 0x18da016c0ff000a 0x1f8c0d3807301ba 0x170412b802d0bd6) (w 0x6043f887790242 0x1400780bd00fa 0x111c3f88148805b 0xa7c05e803f014e)) (q (w 0x21bc01686a300c2 0x140078027008a 0xeb40d24005803a 0xac078815301c6) (w 0x9e04e8026803b 0x104422e834b03bd 0x3c40a98107123e 0x6343e68312805b))) (q (q (w 0xe42ab884303f2 0x1fc4016800501e2 0x134007883f017a 0x940278027000a) (w 0x6d45368112805b 0x1044049834b01de 0x1340078107003a 0x1fc4018802701e2)) (q (w 0xe40118579017a 0x89c51d401d800a 0x740008a6d0c42 0xc4298854b0222) (w 0xe400780bd0076 0x13c01381b9000a 0x632000c025005a 0x904042825b00a6))))) (q (q (q (q (w 0x15c00080390052 0x1ac07c401d800a 0x484120824304b2 0xe401480bd0fe2) (w 0x400e8025000a 0x185421c8146803b 0x4d4113861f0bd2 0x1fc42a581210486)) (q (w 0xe412080bd0076 0x3c000886f000a 0xa2a000c01d004e 0x1ae40aa805f009a) (w 0x60008005001e 0x1842002c00f03b5 0x188200ec08501e6 0x9e350863f00c6))) (q (q (w 0xa630a82d50be9 0x3b427c81450555 0x1d2016c039001e 0x57c16d80670116) (w 0xdbc0e8800f0006 0x62001c1030002 0x4cc0f180410102 0xf6c01c800f0d26)) (q (w 0x116000810314c2 0xe405a804b0121 0x134000836f03a2 0xde4060405f8206) (w 0x40c0408075004e 0x1860008a6107b6 0x18403385450d4d 0xe400786950d32)))) (q (q (q (w 0x1140008a6107b6 0x2cc030823480c7 0x120c01c8081005a 0x40c1b7841303a2) (w 0x152c2e78063008a 0x5f2016c0010076 0xb403380b10a8a 0x17c2e783db001e)) (q (w 0x298400180450076 0x72444740038002 0x401c800f014a 0xc240578122805b) (w 0xf94111843b022a 0x11c047824704c2 0xb435e8067094e 0x22404b837306ea))) (q (q (w 0x1ad403a83b702e6 0xe435586b10c9e 0xc428685bf0c22 0x7c31880230af2) (w 0x1a4c14d85cf03e2 0x13042174045801e 0xb2420a808904d6 0x42c307861f0c0e)) (q (w 0x1d401383730042 0x3c1f680a5005a 0x400f80450072 0x2f42ca803b0a96) (w 0x11a2016c0230af2 0x147413083e50262 0x5bc0de84a7008e 0x18542f4862700ea)))))) (q (q (q (q (q (w 0x36c30d861f0c12 0x884112822700e2 0xb403380b10256 0x2f42a585cf0b2a) (w 0x120c01c800f0076 0x400f80450006 0x17e1138076808f 0xb403380b10256)) (q (w 0x7c0228003001e 0x264c07a402d808e 0x1d432e86550a76 0x3fc4b4805700a6) (w 0x62023c02d0072 0x1040a686bd0066 0x3c34986af0c62 0x10641f80010072))) (q (q (w 0x2c4113806d00e1 0xe4007803300ce 0x10441f80310a1a 0x173c0118585008e) (w 0x186000802d0076 0xfc0d981bd005d 0x17c4038869f029e 0x2f442885950002)) (q (w 0x3c17f8192805f 0xedc07a403f8072 0x1f8c303863700c7 0xec2a580b104d6) (w 0x8b430c406b807e 0x1d4035822701b6 0x18401381fd005e 0x104001803f0a96)))) (q (q (q (w 0xec2e780230b0a 0x9e01680470002 0x89c03880430c2d 0x10401380670162) (w 0xec2e7800f008e 0x18c3084027805a 0x3c35586af0d6a 0x1c4154402f8072)) (q (w 0x152c0e6403f8be2 0x25842f440438076 0x152c02182270c4e 0xd2c02440438076) (w 0xfc02181c103b2 0x401c802f0052 0x1d401d854b0006 0x1812014c02d004e))) (q (q (w 0x17e44eb85eb03d2 0x19c09581b70be2 0x65c350403f801e 0xe434a86990d3e) (w 0x10401f821101ee 0x441f80750052 0xec2e780270006 0xe01680310a6a)) (q (w 0x14c3c4830b0409 0x3c402b800f12d2 0x173c0228040804f 0xa600180270076) (w 0x9c01481d10109 0x9e00180f10002 0xc015801f005d 0x49c14380948053))))) (q (q (q (q (w 0xeb41068125011a 0x298407d804b0426 0x9c01c80b5001e 0xd402e80010006) (w 0x15e400b809301de 0x9c00f800f074e 0xc07880390056 0x29ac14a8168805b)) (q (w 0xb4026800501f2 0xd4055831303f2 0x14d400b809301de 0x20fc1d380310af2) (w 0xa401c802b001e 0x7c0788001010e 0x1e1a002c0270006 0x278c09487cd0096))) (q (q (w 0xf6c109819f00ce 0x3c40078a6106de 0xc007801d0002 0x13400e4001800a) (w 0xc0028001001e 0xe0f98001804a 0x2002c2710001 0x32c000401f82f6)) (q (w 0xa60638000804f 0x2015c0b90001 0x924000402d8186 0xd61268000805f) (w 0x201cc24f0001 0x5c4000403f84a2 0x10e0ba80008083 0x2022c2730001)))) (q (q (q (w 0x158400040478f8e 0x1860fd80008093 0x2031c7ff0001 0x80c00040679382) (w 0x1b6096800080d7 0x2038c20f0001 0x8c400040738672 0x1de0a8800080eb)) (q (w 0x2040c39d0001 0x59400040878452 0x22e11980008113 0x2046c62b0001) (w 0x86c000408f8472 0x25606c80008123 0x204bc0cd0001 0xd94000409d813e))) (q (q (w 0xf601e8000813f 0x2051c23b0001 0xb7400040a581a6 0x60058000815b) (w 0x1c2005c84100d5 0x2b2008c011008a 0x23c02b804580a6 0xf5c0ee840c80a7)) (q (w 0x1c618286b680d7 0x1952047c50302b1 0x1af2057c559032a 0x1aac35786310306) (w 0x72c0b640b38d6e 0x66400280110702 0xd140d58492800b 0xfc1ad80a3000a))))))) (q (q (q (q (q (q (w 0x16402a8075015a 0x6ac24a400586c6 0xd8c23a80590f3e 0x71c036803e8023) (w 0x4411781cf092a 0x172a002c363000a 0xf5c0358315071e 0x4602187fd07da)) (q (w 0xb64366865706f9 0x1fc05083c702ae 0x1ae011858507b6 0x21410f81b100c5) (w 0x2940128087011e 0x10c3ab80a300b6 0x165402b804f001e 0x11401f8053017a))) (q (q (w 0x16c005404f80ae 0x2bc2c4400b804e 0x16c02b802d0052 0x20fc00580bd0b2a) (w 0x13e027802501d2 0x94c00880b100e1 0x3c410f8063016e 0x28c07780870356)) (q (w 0x58402080430eae 0x214402b8025001e 0x14c0278005017a 0x1602b8045007e) (w 0x4602382f90b11 0x16c011858500ae 0x2ac014802d0016 0x16012883f000a)))) (q (q (q (w 0x2e35e83310d5d 0x10605e853100dd 0xe3c17b80790819 0x6641f68215073e) (w 0x2740684043846e 0x94c01781610236 0xbe056800500fa 0xf404a800312b9)) (q (w 0x3bc00d805c8007 0x15240178788808b 0x46c08e8038805f 0x13e06b86aa808f) (w 0xe42019c83f0065 0x22a029c09700e6 0x6dc0ce40579322 0x1400980470f12))) (q (q (w 0x16e0db81e0808f 0x18e4c88757007d 0xfc3ab828d00b9 0x1b600280c9015a) (w 0x40c025806301dd 0x1ab429385f280c7 0x27c129812b0d56 0xc42b58535005e)) (q (w 0x14019886f0046 0x2b408d803e805f 0x263c0cd876a80df 0x1bc00f808d013e) (w 0x172017c063005e 0x1b4031802f001a 0x7c048402f800a 0x2944b4806f003f))))) (q (q (q (q (w 0x102017c02f01fe 0x22409f806d90de 0x96c04c816100ee 0x2b4040806f007e) (w 0x14017805100aa 0x2c41e28604805f 0x40c02e406f85a2 0x89c0d8803880e3)) (q (w 0x2b408d84fb0f12 0x1ae406e86ae8073 0x29c35585f30d6e 0x1734001819904a6) (w 0x712001c0230ad6 0x8c2b586ab0086 0x17dc16a86168087 0x16e02d812a80e7))) (q (q (w 0xd401f825303ce 0x10c0298073006e 0x1405485b70006 0xbdc1cf40758096) (w 0x20a03bc04f038a 0x16fc115806f00be 0x1bc02fc17d0076 0x5c04980a500f3)) (q (w 0x15e403b807300a6 0xe402580750046 0x259a00bc005005e 0x1400b800d00e2) (w 0x5e03986ac801b 0x340288055008d 0x36017800d0092 0x1c02280ff00dd)))) (q (q (q (w 0x21342e6402f809a 0xe60cc83ed10ae 0x21bc020816101cd 0x1aba01cc0390066) (w 0x13c48b82f7073e 0x8c1db8579138a 0x8e30886ab0d5a 0x8c020c079002d)) (q (w 0x13400480070072 0x3404d80a500b2 0x94c02d4023800a 0x5fc0f38043006a) (w 0x16dc01e80610006 0x17c01740038152 0x14c00b800300ee 0x26c02c80a50046))) (q (q (w 0x340038009009a 0x6c0314003800a 0x3c00180f101de 0x1400f805c800f) (w 0x3c400380ef0036 0x123a004c00f0006 0xb9c177898708a6 0x1b41b1855b033e)) (q (w 0x1544c8803f02c2 0x3bc00d80050012 0x1c007800301e2 0x17401b80908013) (w 0x3c400380ef0036 0x1e0078003000a 0x154077801b00ad 0x3c00180f1000e)))))) (q (q (q (q (w 0x25f2001c0050012 0xb4014811f0236 0x1e0268003004e 0x3540538149030d) (w 0xcc437803b0b4e 0x111c01380050996 0x1c001802b003a 0x1e400586308013)) (q (w 0x2400b83a70b0a 0x2ac0028007003a 0x1e00180270056 0xe9c2c2804d0021) (w 0xc01680290156 0x62004c005000e 0x2e00180270156 0x19c27d82d50025))) (q (q (w 0x740168029000a 0x82006c0030056 0x2ac2f485f900d6 0x9c05485b70346) (w 0x12a406f40118006 0x6141008353069e 0x1a40a5806503aa 0x87c10e81e70726)) (q (w 0x440db82d100f6 0x16dc00580170346 0x2a42b585530a6a 0x40a083a70062) (w 0x5fc00680150136 0x1c0138029007a 0xac004801d000a 0x10405940018006)))) (q (w 0x2ac013802b003a 0x1400380090002 0x32000c00f0006 0x3c000805100b2) (w 0x4a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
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
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h55 h59 h60 h61 h71 h76 h79 h91 h95 h97 h111 h112 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u107 := (R u127 (R u123 (R u91 Z3063 91) 123) 127)
  have good : Claims4 f s2526287 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u18 Z1303 18),(R u63 Z2394 63),Z3914⟩,⟨(R u65 Z449 65),Z1547,Z2805,(R Z4023 u107 107)⟩,⟨(R u79 Z811 79),Z1872,Z3327,Z4144⟩,⟨Z1074,Z2097,Z3737,Z1074⟩⟩,⟨⟨(R u65 Z130 65),(R u60 Z1407 60),(R u34 (R u18 Z2561 18) 34),(R Z3935 u76 76)⟩,⟨Z573,Z1632,(R (R Z2935 u59 59) u61 61),Z4060⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1916 34),Z3496,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1151 u55 55),Z2172,Z3808,(R Z1151 u55 55)⟩⟩,⟨⟨Z249,Z1479,(R u60 Z2665 60),Z3957⟩,⟨Z654,(R u98 Z1742 98),(R u60 Z3091 60),(R Z4081 u107 107)⟩,⟨(R u91 Z951 91),(R (R Z1983 u7 7) u55 55),Z3594,(R u91 Z951 91)⟩,⟨Z1199,Z2277,Z3859,Z1199⟩⟩,⟨⟨Z369,Z1513,Z2756,Z4003⟩,⟨Z719,(R u34 Z1810 34),(R Z3228 u125 125),(R Z4116 u107 107)⟩,⟨Z1023,Z2043,Z3652,Z1023⟩,⟨Z1229,Z2339,Z3883,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1325 82),(R u112 Z2476 112),(R Z3920 u76 76)⟩,⟨Z460,(R u63 Z1562 63),(R Z2883 u55 55),(R Z4028 u115 115)⟩,⟨(R u112 Z818 112),Z1892,Z3335,Z4151⟩,⟨(R u18 Z1087 18),Z2117,Z3745,(R u18 Z1087 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u60 Z1414 60),(R u98 (R u82 Z2587 82) 98),Z3941⟩,⟨Z590,(R (R Z1656 u95 95) u128 128),(R u60 Z2968 60),Z4065⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),Z3519,(R u82 Z906 82)⟩,⟨(R (R Z1155 u7 7) u55 55),(R Z2195 u59 59),Z3827,(R (R Z1155 u7 7) u55 55)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1495 u95 95) u125 125),Z2706,Z3982⟩,⟨(R u79 Z659 79),Z1763,(R u60 (R Z3096 u59 59) 60),(R Z4097 u121 121)⟩,⟨(R u18 Z972 18),(R (R Z2005 u111 111) u119 119),Z3613,(R u18 Z972 18)⟩,⟨Z1213,(R Z2302 u61 61),Z3864,Z1213⟩⟩,⟨⟨(R Z378 u7 7),Z1528,Z2776,Z4007⟩,⟨(R u79 (R u71 Z752 71) 79),(R u98 Z1828 98),(R u63 Z3246 63),(R Z4120 u107 107)⟩,⟨Z1038,(R u112 Z2052 112),Z3684,Z1038⟩,⟨Z1241,(R u112 Z2356 112),(R Z3895 u76 76),Z1241⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1332 82),(R (R u112 (R Z2485 u111 111) 112) u128 128),(R Z3925 u76 76)⟩,⟨(R (R Z511 u66 66) u76 76),Z1617,(R (R Z2907 u119 119) u128 128),Z4033⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1899 u97 97),Z3399,(R (R Z4155 u115 115) u121 121)⟩,⟨(R u82 Z1109 82),(R u98 Z2148 98),Z3786,(R u82 Z1109 82)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1447,(R (R Z2616 u55 55) u59 59),Z3946⟩,⟨Z627,(R u34 (R u1 Z1668 1) 34),(R u60 Z2981 60),Z4071⟩,⟨(R u82 Z912 82),(R u98 Z1944 98),Z3540,(R u82 Z912 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2227,Z3832,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u79 (R u71 Z335 71) 79),(R (R Z1499 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z3988⟩,⟨Z669,Z1779,(R Z3199 u61 61),Z4106⟩,⟨(R u82 Z997 82),Z2017,Z3617,(R u82 Z997 82)⟩,⟨Z1218,(R (R Z2323 u111 111) u125 125),Z3874,Z1218⟩⟩,⟨⟨Z405,Z1533,Z2783,(R Z4011 u121 121)⟩,⟨Z777,(R u98 Z1840 98),(R u63 Z3268 63),Z4126⟩,⟨Z1051,Z2060,Z3716,Z1051⟩,⟨(R Z1259 u27 27),Z2361,Z3902,(R Z1259 u27 27)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u123 (R u91 Z1382 91) 123),Z2541,(R Z3930 u76 76)⟩,⟨(R u91 (R u79 Z550 79) 91),Z1628,Z2921,Z4055⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1904 u97 97),Z3488,Z4161⟩,⟨(R u82 Z1119 82),(R u98 Z2158 98),Z3801,(R u82 Z1119 82)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z1470 u61 61),(R u60 Z2652 60),Z3953⟩,⟨(R u79 Z647 79),(R u98 Z1736 98),(R u60 Z3083 60),Z4075⟩,⟨Z924,Z1959,Z3555,Z924⟩,⟨Z1191,(R u60 Z2239 60),Z3839,Z1191⟩⟩,⟨⟨(R u79 (R u71 Z344 71) 79),Z1504,(R (R Z2750 u119 119) u125 125),(R Z3996 u107 107)⟩,⟨Z697,Z1799,(R (R Z3224 u125 125) u128 128),Z4110⟩,⟨(R u82 Z1009 82),Z2030,Z3633,(R u82 Z1009 82)⟩,⟨Z1225,(R (R Z2328 u111 111) u125 125),Z3879,Z1225⟩⟩,⟨⟨(R u65 Z441 65),Z1539,Z2794,Z4018⟩,⟨Z794,Z1854,Z3317,(R Z4130 u121 121)⟩,⟨Z1065,Z2076,Z3722,Z1065⟩,⟨(R Z1286 u121 121),(R u112 Z2369 112),Z3908,(R Z1286 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1311,(R u63 Z2396 63),(R Z3915 u121 121)⟩,⟨(R u65 Z450 65),Z1551,Z2859,Z4024⟩,⟨(R u112 (R u79 Z812 79) 112),Z1880,Z3328,Z4146⟩,⟨(R u18 Z1077 18),(R (R (R Z2111 u97 97) u107 107) u121 121),Z3738,(R u18 Z1077 18)⟩⟩,⟨⟨Z146,(R u60 Z1410 60),(R u98 (R u82 Z2577 82) 98),(R Z3936 u76 76)⟩,⟨Z574,Z1643,(R (R Z2938 u59 59) u61 61),Z4061⟩,⟨(R u82 Z901 82),(R u34 Z1917 34),Z3498,(R u82 Z901 82)⟩,⟨(R (R Z1152 u7 7) u55 55),Z2175,Z3809,(R (R Z1152 u7 7) u55 55)⟩⟩,⟨⟨Z261,Z1481,Z2692,(R Z3958 u121 121)⟩,⟨(R u79 Z656 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u60 (R Z3092 u59 59) 60),Z4083⟩,⟨(R u91 Z960 91),(R (R Z1984 u7 7) u55 55),Z3595,(R u91 Z960 91)⟩,⟨Z1202,(R Z2297 u61 61),Z3860,Z1202⟩⟩,⟨⟨Z372,Z1515,Z2762,Z4004⟩,⟨Z720,Z1824,(R Z3229 u128 128),(R Z4117 u107 107)⟩,⟨Z1025,(R u112 Z2045 112),Z3680,Z1025⟩,⟨Z1231,Z2348,Z3884,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1328 82),(R u112 Z2479 112),(R Z3921 u76 76)⟩,⟨Z469,(R u63 Z1568 63),(R Z2884 u55 55),Z4029⟩,⟨(R u112 Z819 112),Z1893,Z3337,Z4152⟩,⟨(R u18 Z1094 18),(R u34 Z2122 34),Z3756,(R u18 Z1094 18)⟩⟩,⟨⟨Z194,(R u91 Z1421 91),Z2597,Z3942⟩,⟨Z618,(R (R Z1657 u95 95) u128 128),(R u60 Z2969 60),Z4067⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),Z3536,(R u82 Z907 82)⟩,⟨(R u71 Z1158 71),(R Z2196 u59 59),Z3828,(R u71 Z1158 71)⟩⟩,⟨⟨(R u79 (R u71 Z328 71) 79),(R (R Z1496 u95 95) u125 125),(R (R Z2721 u55 55) u61 61),Z3985⟩,⟨(R u79 Z660 79),Z1764,Z3177,Z4101⟩,⟨(R u18 Z974 18),Z2011,Z3614,(R u18 Z974 18)⟩,⟨Z1215,Z2307,Z3866,Z1215⟩⟩,⟨⟨Z379,Z1529,Z2778,Z4008⟩,⟨(R u79 (R u71 Z755 71) 79),(R u98 Z1836 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R (R Z4121 u107 107) u121 121)⟩,⟨Z1039,(R u112 Z2054 112),Z3686,Z1039⟩,⟨Z1242,(R u112 Z2357 112),Z3896,Z1242⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u123 (R u91 Z1371 91) 123),(R (R u112 (R Z2486 u111 111) 112) u128 128),(R Z3926 u76 76)⟩,⟨Z512,Z1618,(R (R Z2909 u119 119) u128 128),Z4050⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1900 u97 97),Z3432,(R Z4157 u115 115)⟩,⟨(R u82 Z1113 82),(R u98 Z2151 98),Z3787,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1453,(R (R Z2619 u55 55) u59 59),Z3949⟩,⟨Z628,(R u34 (R u1 Z1669 1) 34),(R (R Z3012 u121 121) u124 124),Z4072⟩,⟨(R u82 Z914 82),(R u98 Z1948 98),Z3542,(R u82 Z914 82)⟩,⟨Z1182,(R u60 Z2231 60),Z3833,Z1182⟩⟩,⟨⟨(R u79 (R u71 Z340 71) 79),Z1500,Z2736,Z3993⟩,⟨Z675,(R (R Z1795 u97 97) u115 115),(R Z3200 u61 61),Z4107⟩,⟨(R u82 Z998 82),Z2018,Z3619,(R u82 Z998 82)⟩,⟨Z1222,(R Z2324 u111 111),Z3875,Z1222⟩⟩,⟨⟨Z406,Z1535,Z2787,(R Z4012 u121 121)⟩,⟨Z788,(R u98 Z1841 98),(R u63 (R u60 Z3269 60) 63),(R Z4127 u115 115)⟩,⟨Z1058,Z2064,Z3718,Z1058⟩,⟨(R u91 Z1262 91),Z2363,Z3903,(R u91 Z1262 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u123 (R u91 Z1383 91) 123),(R u34 (R u18 Z2551 18) 34),(R Z3932 u76 76)⟩,⟨(R u91 (R u79 Z555 79) 91),Z1629,Z2922,Z4057⟩,⟨(R u82 (R u65 Z862 65) 82),Z1905,Z3489,(R Z4162 u121 121)⟩,⟨(R u82 Z1120 82),(R u98 Z2160 98),Z3803,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1471 u61 61),(R u60 Z2655 60),Z3954⟩,⟨(R u79 Z648 79),(R u98 Z1737 98),(R u60 Z3085 60),(R Z4076 u121 121)⟩,⟨Z936,Z1969,Z3564,Z936⟩,⟨Z1192,(R u60 Z2243 60),Z3840,Z1192⟩⟩,⟨⟨(R u79 (R u71 Z346 71) 79),Z1506,(R (R Z2752 u119 119) u125 125),Z3997⟩,⟨Z713,(R u34 Z1801 34),(R (R Z3225 u125 125) u128 128),(R Z4111 u121 121)⟩,⟨(R u82 Z1010 82),(R u112 Z2039 112),Z3635,(R u82 Z1010 82)⟩,⟨Z1226,Z2329,Z3880,Z1226⟩⟩,⟨⟨(R u65 Z443 65),Z1540,Z2799,Z4019⟩,⟨(R u79 Z805 79),Z1866,Z3318,Z4132⟩,⟨Z1069,Z2080,Z3724,Z1069⟩,⟨Z1288,(R u112 Z2370 112),Z3911,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1316 82),(R u63 Z2399 63),Z3917⟩,⟨(R u65 Z452 65),Z1552,(R Z2880 u55 55),Z4026⟩,⟨(R u112 (R u79 Z813 79) 112),Z1881,Z3331,(R Z4147 u121 121)⟩,⟨(R u18 Z1081 18),(R (R (R Z2114 u97 97) u107 107) u121 121),Z3739,(R u18 Z1081 18)⟩⟩,⟨⟨Z158,(R u60 Z1412 60),(R u98 (R u82 Z2583 82) 98),(R (R Z3937 u76 76) u121 121)⟩,⟨Z585,(R (R Z1654 u95 95) u128 128),Z2965,(R Z4062 u121 121)⟩,⟨(R u82 Z902 82),(R u34 Z1922 34),Z3500,(R u82 Z902 82)⟩,⟨(R (R Z1153 u7 7) u55 55),(R Z2191 u59 59),Z3813,(R (R Z1153 u7 7) u55 55)⟩⟩,⟨⟨Z287,Z1490,(R (R Z2697 u115 115) u124 124),Z3960⟩,⟨(R u79 Z657 79),Z1746,(R u60 (R Z3093 u59 59) 60),Z4088⟩,⟨(R Z966 u115 115),(R u71 Z1988 71),Z3596,(R Z966 u115 115)⟩,⟨Z1210,(R Z2299 u61 61),Z3861,Z1210⟩⟩,⟨⟨(R Z374 u7 7),Z1516,Z2767,(R Z4005 u115 115)⟩,⟨Z721,(R u98 Z1826 98),(R u63 Z3235 63),(R (R Z4118 u107 107) u115 115)⟩,⟨Z1032,(R u112 Z2046 112),Z3682,Z1032⟩,⟨Z1234,Z2349,Z3885,Z1234⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1329 82),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R Z3922 u76 76)⟩,⟨Z472,(R (R Z1574 u15 15) u27 27),Z2901,Z4030⟩,⟨(R u112 Z823 112),Z1894,Z3339,(R Z4153 u115 115)⟩,⟨(R u82 Z1103 82),(R u34 Z2128 34),Z3763,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u91 Z1425 91),Z2598,Z3943⟩,⟨Z625,(R u34 (R u1 Z1663 1) 34),(R u60 Z2977 60),(R Z4068 u107 107)⟩,⟨(R u82 Z909 82),(R u98 Z1942 98),Z3538,(R u82 Z909 82)⟩,⟨(R u71 Z1161 71),Z2223,Z3829,(R u71 Z1161 71)⟩⟩,⟨⟨(R u79 (R u71 Z331 71) 79),(R (R Z1497 u95 95) u125 125),(R (R Z2722 u55 55) u61 61),Z3986⟩,⟨Z663,Z1765,Z3197,(R Z4103 u107 107)⟩,⟨(R u18 Z981 18),Z2014,Z3615,(R u18 Z981 18)⟩,⟨Z1216,Z2311,Z3868,Z1216⟩⟩,⟨⟨(R u71 Z387 71),Z1530,Z2781,Z4009⟩,⟨(R u79 (R u71 Z761 71) 79),(R u98 Z1837 98),(R u63 (R u60 Z3265 60) 63),(R Z4123 u107 107)⟩,⟨Z1043,(R u112 Z2055 112),Z3688,Z1043⟩,⟨Z1254,(R u112 Z2358 112),Z3899,Z1254⟩⟩⟩,⟨⟨⟨Z88,(R u123 (R u91 Z1376 91) 123),Z2499,(R Z3928 u76 76)⟩,⟨Z516,Z1620,(R (R Z2910 u119 119) u128 128),Z4053⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1901 u97 97),Z3439,Z4158⟩,⟨(R u82 Z1114 82),(R u98 Z2154 98),Z3789,(R u82 Z1114 82)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1464,(R (R Z2620 u55 55) u59 59),(R Z3950 u107 107)⟩,⟨(R u79 Z645 79),(R u34 (R Z1729 u2 2) 34),(R (R Z3013 u121 121) u124 124),(R Z4073 u115 115)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1949 98),Z3543,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1189,Z2232,Z3835,Z1189⟩⟩,⟨⟨(R u79 (R u71 Z341 71) 79),Z1501,(R (R Z2747 u119 119) u125 125),Z3994⟩,⟨Z680,(R (R (R Z1796 u97 97) u107 107) u115 115),(R Z3201 u61 61),(R Z4108 u115 115)⟩,⟨(R u82 Z1000 82),Z2021,Z3620,(R u82 Z1000 82)⟩,⟨Z1223,(R (R Z2325 u111 111) u125 125),Z3876,Z1223⟩⟩,⟨⟨(R u1 Z426 1),Z1536,Z2788,Z4015⟩,⟨Z789,Z1850,(R u63 (R u60 Z3271 60) 63),Z4128⟩,⟨Z1063,Z2067,Z3719,Z1063⟩,⟨(R u91 Z1264 91),(R u112 Z2367 112),Z3906,(R u91 Z1264 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R u91 Z1388 91) u95 95),(R u34 (R u18 Z2557 18) 34),(R Z3933 u76 76)⟩,⟨Z567,Z1630,(R (R Z2933 u59 59) u61 61),Z4058⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1906 34),Z3491,Z4164⟩,⟨Z1129,(R u98 Z2161 98),Z3805,Z1129⟩⟩,⟨⟨(R u65 Z238 65),(R Z1473 u61 61),(R u60 Z2656 60),(R Z3955 u115 115)⟩,⟨Z651,(R u98 Z1739 98),(R u60 Z3086 60),Z4078⟩,⟨(R Z938 u27 27),(R Z1979 u55 55),Z3589,(R Z938 u27 27)⟩,⟨Z1196,(R (R (R Z2273 u76 76) u107 107) u124 124),Z3854,Z1196⟩⟩,⟨⟨(R u71 Z349 71),Z1508,Z2753,Z3998⟩,⟨Z717,(R u34 Z1802 34),(R (R Z3226 u125 125) u128 128),Z4113⟩,⟨(R u82 Z1011 82),Z2040,Z3639,(R u82 Z1011 82)⟩,⟨Z1227,Z2336,Z3881,Z1227⟩⟩,⟨⟨(R u65 Z446 65),Z1541,Z2802,Z4020⟩,⟨(R u79 Z806 79),Z1867,Z3319,(R Z4142 u115 115)⟩,⟨Z1070,Z2083,Z3733,Z1070⟩,⟨(R u18 Z1297 18),(R u112 Z2371 112),(R Z3912 u115 115),(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1319 82),(R u112 Z2474 112),(R Z3918 u76 76)⟩,⟨Z455,(R u63 Z1557 63),(R Z2881 u55 55),Z4027⟩,⟨Z817,Z1886,Z3333,(R Z4148 u121 121)⟩,⟨(R u18 Z1083 18),(R (R Z2115 u97 97) u121 121),Z3741,(R u18 Z1083 18)⟩⟩,⟨⟨Z159,(R u60 Z1413 60),(R u98 (R u82 Z2586 82) 98),(R Z3939 u76 76)⟩,⟨Z588,(R (R Z1655 u95 95) u128 128),(R u60 Z2966 60),Z4064⟩,⟨(R u82 Z903 82),(R u98 Z1932 98),Z3517,(R u82 Z903 82)⟩,⟨(R (R Z1154 u7 7) u55 55),(R Z2193 u59 59),Z3826,(R (R Z1154 u7 7) u55 55)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1494 u95 95),Z2700,Z3981⟩,⟨(R u79 Z658 79),Z1752,(R u60 (R Z3094 u59 59) 60),(R Z4091 u115 115)⟩,⟨Z970,(R u71 Z1991 71),Z3608,Z970⟩,⟨Z1212,(R Z2300 u61 61),Z3862,Z1212⟩⟩,⟨⟨(R Z375 u7 7),Z1527,Z2768,(R Z4006 u115 115)⟩,⟨Z723,(R u98 Z1827 98),(R u63 Z3236 63),(R Z4119 u107 107)⟩,⟨Z1037,(R u112 Z2051 112),Z3683,Z1037⟩,⟨Z1235,(R Z2351 u48 48),Z3886,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1331 82),(R (R u112 (R Z2484 u111 111) 112) u128 128),(R Z3924 u76 76)⟩,⟨(R (R Z509 u66 66) u76 76),Z1606,(R (R Z2906 u119 119) u128 128),(R Z4031 u121 121)⟩,⟨Z830,Z1898,Z3341,(R Z4154 u115 115)⟩,⟨(R u82 Z1107 82),(R u98 Z2145 98),Z3784,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1446 u76 76) u124 124),(R (R Z2615 u55 55) u59 59),Z3945⟩,⟨Z626,(R u34 (R u1 Z1666 1) 34),(R u60 Z2978 60),Z4069⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),Z3539,(R u82 Z910 82)⟩,⟨(R u71 Z1167 71),(R u60 Z2226 60),Z3830,(R u71 Z1167 71)⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),(R Z1498 u125 125),(R (R Z2724 u55 55) u61 61),Z3987⟩,⟨Z664,Z1766,(R Z3198 u61 61),Z4104⟩,⟨(R u18 Z985 18),Z2015,Z3616,(R u18 Z985 18)⟩,⟨Z1217,Z2320,Z3873,Z1217⟩⟩,⟨⟨(R u71 Z389 71),Z1532,Z2782,Z4010⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u98 Z1839 98),(R u63 Z3266 63),Z4125⟩,⟨Z1044,(R u112 Z2057 112),Z3697,Z1044⟩,⟨(R Z1256 u27 27),(R u112 Z2359 112),Z3900,(R Z1256 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u123 (R u91 Z1377 91) 123),(R (R (R Z2538 u97 97) u115 115) u121 121),(R (R Z3929 u76 76) u107 107)⟩,⟨Z521,Z1623,(R Z2911 u128 128),(R Z4054 u107 107)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1903 u97 97),Z3458,(R Z4159 u121 121)⟩,⟨(R u82 Z1115 82),(R u98 Z2157 98),Z3791,(R u82 Z1115 82)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z1469 u61 61),Z2647,Z3951⟩,⟨(R u79 Z646 79),(R u98 Z1735 98),(R (R Z3015 u121 121) u124 124),Z4074⟩,⟨Z917,Z1958,Z3553,Z917⟩,⟨Z1190,(R u60 Z2233 60),Z3837,Z1190⟩⟩,⟨⟨(R u79 (R u71 Z343 71) 79),Z1503,(R (R Z2748 u119 119) u125 125),(R Z3995 u107 107)⟩,⟨Z694,(R (R (R Z1798 u97 97) u107 107) u115 115),Z3223,Z4109⟩,⟨(R u82 Z1007 82),Z2027,Z3632,(R u82 Z1007 82)⟩,⟨Z1224,(R (R Z2326 u111 111) u125 125),Z3877,Z1224⟩⟩,⟨⟨(R u65 Z434 65),Z1538,Z2793,Z4016⟩,⟨Z791,Z1852,(R u63 Z3273 63),Z4129⟩,⟨Z1064,Z2070,Z3721,Z1064⟩,⟨(R u91 Z1273 91),(R u112 Z2368 112),(R Z3907 u107 107),(R u91 Z1273 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1394,(R u34 (R u18 Z2560 18) 34),(R (R Z3934 u76 76) u115 115)⟩,⟨Z568,Z1631,(R (R Z2934 u59 59) u61 61),(R Z4059 u115 115)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1910 34),Z3495,(R Z4166 u121 121)⟩,⟨Z1140,Z2171,Z3806,Z1140⟩⟩,⟨⟨(R u65 Z239 65),Z1478,(R u60 Z2664 60),Z3956⟩,⟨Z652,(R u98 Z1740 98),(R u60 Z3088 60),Z4079⟩,⟨(R u91 Z948 91),(R (R Z1982 u7 7) u55 55),Z3591,(R u91 Z948 91)⟩,⟨Z1197,Z2276,Z3858,Z1197⟩⟩,⟨⟨Z353,Z1510,Z2755,Z4002⟩,⟨Z718,(R u34 Z1803 34),(R (R Z3227 u125 125) u128 128),(R Z4114 u107 107)⟩,⟨(R u82 Z1012 82),(R u112 Z2042 112),Z3641,(R u82 Z1012 82)⟩,⟨Z1228,Z2338,Z3882,Z1228⟩⟩,⟨⟨(R u65 Z447 65),Z1542,Z2804,Z4022⟩,⟨(R u112 (R u79 Z807 79) 112),Z1868,Z3325,Z4143⟩,⟨Z1072,Z2086,Z3735,Z1072⟩,⟨(R u18 Z1299 18),Z2380,Z3913,(R u18 Z1299 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
