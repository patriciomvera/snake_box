import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2394490 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16107061360) (lf 90119) (lf 90119)) (lf 15906218125) (lf 16174948497) (lf 3506479)) (node (lf 96216999387275) (lf 7852171315) (lf 12765570287955625001034) (lf 3342697)) (node (lf 118209782145159) (lf 106115557138589) (lf 136904835915977) (lf 1875992)) (node (lf 1368103) (lf 14564335817) (lf 13872528070710125199448) (lf 15369420854))) (node (node (lf 4765048839) (lf 96218677297294) (lf 14363025554) (lf 3350935)) (node (lf 82209907429036952849072140) (lf 31339772698647) (lf 6376087631) (lf 3424627)) (node (lf 10404368996933625331722) (lf 11806492703664571285536) (lf 62129722712141) (lf 126454307012636)) (node (lf 127005338427527) (lf 1679437) (lf 1941725) (lf 14362001475))) (node (node (lf 92368641532038) (lf 106114751783081) (lf 48934106587159) (lf 3359055)) (node (lf 3422773267) (lf 31339772715033) (lf 893029) (lf 3383707)) (node (lf 990895282651873420) (lf 1876173) (lf 13577380161132188794928) (lf 737315)) (node (lf 12416589993) (lf 12322848423588720623686) (lf 3326211) (lf 14362034262))) (node (node (lf 13624500363) (lf 8855301943827363070096) (lf 1777753) (lf 3473755)) (node (lf 99516339626131) (lf 864792845495992488) (lf 1044962122311188646) (lf 126453501706256)) (node (lf 811043) (lf 127008023109831) (lf 1666395641519685682) (lf 113261375242286)) (node (lf 95669055742114) (lf 62127843434513) (lf 3162395) (lf 15436914790)))) (node (node (node (lf 1204359) (lf 26941189316623) (lf 63227757764691) (lf 3359031)) (node (lf 13892722831) (lf 93091568025198314593337364) (lf 1810525) (lf 3506539)) (node (lf 31337759301641) (lf 12953559197) (lf 136904835670185) (lf 933912)) (node (lf 30239724199943) (lf 14564270217) (lf 136905641238745) (lf 12214747190))) (node (node (lf 13355786375) (lf 35737416622121) (lf 7852466261) (lf 3506497)) (node (lf 114910844559503) (lf 1396146124410372118) (lf 1802456) (lf 3277173)) (node (lf 1286173) (lf 12953551032) (lf 13429734148748914294828) (lf 136349911810076)) (node (lf 8486322021408760414342) (lf 7315628109) (lf 16443613373) (lf 868419))) (node (node (lf 1812062219) (lf 132504104607919) (lf 12617996333166656897046) (lf 3490127)) (node (lf 10403094675) (lf 66524816023605) (lf 1941733) (lf 3506559)) (node (lf 1261718) (lf 47834058006599) (lf 132507057660081) (lf 15435874339)) (node (lf 15637881001) (lf 114912858300615) (lf 3514795) (lf 14362165334))) (node (node (lf 86321394720907) (lf 7717953587) (lf 48934106505241) (lf 3318163)) (node (lf 30238247673875) (lf 4093992987) (lf 1908841) (lf 136349106503696)) (node (lf 1859747) (lf 963883583378350214) (lf 66528306159669) (lf 15369355310)) (node (lf 3020251149) (lf 132505178595533) (lf 3178789) (lf 16108003440)))) (node (node (node (lf 1335443) (lf 1360113478899384334) (lf 50033618214931) (lf 3506487)) (node (lf 113811198697611) (lf 12685090997) (lf 1810645) (lf 3342701)) (node (lf 84628054252200188107210760) (lf 35738222010417) (lf 9150666052578913616040) (lf 95667980976156)) (node (lf 88858040197222780681601030) (lf 50033081294923) (lf 136905574121688) (lf 12885639232))) (node (node (lf 11208417415) (lf 62125695688721) (lf 14832836821) (lf 3195205)) (node (lf 936845489248256140) (lf 101167352037526) (lf 1859683) (lf 3375481)) (node (lf 85837127663781805736280084) (lf 614467) (lf 1080994217999302828) (lf 12215148598)) (node (lf 3825541159) (lf 15906480331) (lf 25636634718) (lf 117661569302606))) (node (node (lf 5033517067) (lf 106114751733905) (lf 119311441748119) (lf 3342675)) (node (lf 12013756563) (lf 66524279021593) (lf 56631493189671) (lf 10939924496)) (node (lf 18143888220177) (lf 47834057990151) (lf 132506990543024) (lf 16107044899)) (node (lf 3154485291) (lf 114363102478534) (lf 3375377) (lf 827482))) (node (node (lf 918828892453707914) (lf 7717937171) (lf 14564384969) (lf 3342691)) (node (lf 47832446984211) (lf 172627352436762) (lf 66527500754985) (lf 11677319192)) (node (lf 1482915) (lf 5436416071) (lf 13724918087123332661300) (lf 11677876270)) (node (lf 11879686315) (lf 14027448465) (lf 3309861) (lf 16644874360)))) (node (node (node (lf 2617368583) (lf 792729753094504590) (lf 118211795902611) (lf 3440955)) (node (lf 13892968591) (lf 16443220149) (lf 1810589) (lf 3482023)) (node (lf 1946378251) (lf 70922862469153) (lf 1630362445917470762) (lf 117658213859356)) (node (lf 127005338443943) (lf 58829174300683) (lf 1121530463204868280) (lf 12885770304))) (node (node (lf 22541666230281) (lf 62126769446929) (lf 14832803989) (lf 3342661)) (node (lf 3422724115) (lf 31339772813337) (lf 15302680738) (lf 3187075)) (node (lf 121508719730829) (lf 1679561) (lf 62129722695729) (lf 13825064995)) (node (lf 7046897705) (lf 15906611405) (lf 3162371) (lf 13825294414))) (node (node (lf 11476787339) (lf 7084346957107568115856) (lf 972895731106496662) (lf 3490135)) (node (lf 46732801122323) (lf 136902151184567) (lf 1612345298024710182) (lf 113259361976336)) (node (lf 1297071879269613584) (lf 118211393167559) (lf 64329148424243) (lf 16643981347)) (node (lf 7181033515) (lf 113813011087502) (lf 3375385) (lf 16107044954))) (node (node (lf 43433863553039) (lf 1482805) (lf 16711885001) (lf 3457383)) (node (lf 118209782145171) (lf 4362575917) (lf 108807751488355205353373736) (lf 13825064984)) (node (lf 1482925) (lf 14027399367) (lf 2039929) (lf 113261912113206)) (node (lf 11879686285) (lf 132505178579089) (lf 3359023) (lf 136354877866086))))) (node (node (node (node (node (lf 155655) (lf 136355548954736) (lf 155655) (lf 155655)) (lf 1433647) (lf 8855378520966094717072) (lf 3522863)) (node (lf 9731956871) (lf 4094107701) (lf 12765570287955625000986) (lf 3391851)) (node (lf 963870385950048390) (lf 12953559221) (lf 136904835915945) (lf 15435874328)) (node (lf 30239724216359) (lf 15638077641) (lf 13872528070710125199416) (lf 126456051843126))) (node (node (lf 9597689991) (lf 1450033) (lf 1744981) (lf 3375425)) (node (lf 82209907429036952849072136) (lf 1396146674501828646) (lf 6376054863) (lf 3473779)) (node (lf 10537361555) (lf 11806492703664302850080) (lf 62129722712109) (lf 10469851164)) (node (lf 127005875298439) (lf 5436448843) (lf 1941693) (lf 737347))) (node (node (lf 109960827576454) (lf 97318524493969) (lf 48934106488855) (lf 3408207)) (node (lf 5570256915) (lf 66524279136297) (lf 958565) (lf 3408255)) (node (lf 990895282651824268) (lf 1876181) (lf 13577380161131920359472) (lf 1335386)) (node (lf 11879653513) (lf 12322848423588720623630) (lf 3350935) (lf 14362124374))) (node (node (lf 15944059559947) (lf 1466419) (lf 66526426882133) (lf 3490139)) (node (lf 98966516703378) (lf 1116994424628740264) (lf 1044962122311188646) (lf 9664544784)) (node (lf 1368227) (lf 118211393151111) (lf 1666395090623021106) (lf 117659421818926)) (node (lf 94569476931722) (lf 62127843418129) (lf 3375389) (lf 868453)))) (node (node (node (lf 1335431) (lf 25841409253391) (lf 63228026200147) (lf 3408183)) (node (lf 113811198713999) (lf 12416622771) (lf 51133398294557) (lf 3539307)) (node (lf 48932092911641) (lf 12684992669) (lf 9150666052579048063144) (lf 16643981336)) (node (lf 56628540203047) (lf 15638012041) (lf 136905641238713) (lf 136351656640566))) (node (node (lf 10134610055) (lf 26941189333009) (lf 14564368595) (lf 3522881)) (node (lf 114910844559501) (lf 101717107859607) (lf 1802448) (lf 3309941)) (node (lf 51131384602653) (lf 12953551024) (lf 16175177933) (lf 11677319203)) (node (lf 8486322024707295297670) (lf 100344827939109294114947084) (lf 16443482301) (lf 16107044931))) (node (node (lf 5033287691) (lf 132503030849681) (lf 12617996333166656798742) (lf 3539279)) (node (lf 10403111059) (lf 35737953443865) (lf 2007269) (lf 3539327)) (node (lf 1261710) (lf 56630151028807) (lf 132506789224625) (lf 15436374118)) (node (lf 15637749897) (lf 114912858300559) (lf 3547567) (lf 131955757547606))) (node (node (lf 112710479093899) (lf 63225475784723) (lf 66526426882073) (lf 3514795)) (node (lf 47830433718291) (lf 3422904347) (lf 66528037642343) (lf 10469212184)) (node (lf 10773348927599370633250) (lf 1035941177416278150) (lf 64329148440629) (lf 126455514972206)) (node (lf 7315234859) (lf 14027448521) (lf 3195173) (lf 933989)))) (node (node (node (lf 89070240874630) (lf 1360112928808026126) (lf 63228026183699) (lf 3522871)) (node (lf 11745222791) (lf 12416622741) (lf 14832803997) (lf 3285391)) (node (lf 1269787) (lf 35738222010401) (lf 59930565173291) (lf 100066027552796)) (node (lf 88859811084653856798556166) (lf 58829979623499) (lf 136905574121656) (lf 12885729344))) (node (node (lf 13355901063) (lf 62126769446957) (lf 16443449557) (lf 3227973)) (node (lf 936845489248256136) (lf 100617260679318) (lf 63229100089443) (lf 3424633)) (node (lf 85837127663781805736280076) (lf 680003) (lf 1974385) (lf 12885426211)) (node (lf 7046766631) (lf 14832771277) (lf 8658034801) (lf 13825163342))) (node (node (lf 9597722763) (lf 132504104607913) (lf 119311441649815) (lf 3408215)) (node (lf 14161240211) (lf 106115288719541) (lf 1612345848116297798) (lf 95667175669776)) (node (lf 35736342732825) (lf 56630151012359) (lf 132506722107568) (lf 16107462768)) (node (lf 58827026571307) (lf 936862535504150670) (lf 3457297) (lf 1876058))) (node (node (lf 1171471) (lf 92487031301390908245950482) (lf 16711885015) (lf 3359079)) (node (lf 47832446984199) (lf 172626681348122) (lf 66528037642313) (lf 12214255640)) (node (lf 1417385) (lf 5973286983) (lf 16712114389) (lf 136351119769646)) (node (lf 12684992683) (lf 132505178595473) (lf 3326245) (lf 15435907174)))) (node (node (node (lf 4764852231) (lf 96768768688294) (lf 14363033811) (lf 3473723)) (node (lf 7600842263877932630150) (lf 16443154581) (lf 14832803997) (lf 3539313)) (node (lf 6107144219) (lf 11806208974138999439392) (lf 1630362445917274154) (lf 10469720092)) (node (lf 127005875314855) (lf 58829979607051) (lf 2007277) (lf 131954281152576))) (node (node (lf 40133852274697) (lf 106114751783085) (lf 9003002018649834406036) (lf 3162439)) (node (lf 1812127763) (lf 35737953558569) (lf 1876069) (lf 3219847)) (node (lf 846763051944411276) (lf 1745097) (lf 70926084153393) (lf 13825761358)) (node (lf 11879653543) (lf 14832738445) (lf 3187075) (lf 131955220676686))) (node (node (lf 13624270987) (lf 8855234388183685070992) (lf 118761685926038) (lf 3539287)) (node (lf 29139004497941) (lf 136901614297257) (lf 128108608413863) (lf 117657408552976)) (node (lf 319523) (lf 127007486189767) (lf 63228563054643) (lf 16644333688)) (node (lf 58827026554891) (lf 1712209) (lf 3424537) (lf 933978))) (node (node (lf 43433863536651) (lf 3825639475) (lf 1117012018962530504) (lf 3506535)) (node (lf 12282159239) (lf 4362575901) (lf 136905372803303) (lf 14362001432)) (node (lf 1876141) (lf 14564270279) (lf 66528306077785) (lf 117659958689846)) (node (lf 15906250925) (lf 16174948553) (lf 3408175) (lf 16107044970))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981426) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 26941189349415) (lf 1728595) (lf 3162419)) (node (lf 96216999387271) (lf 7852204085) (lf 12765570287955624935450) (lf 3441003)) (node (lf 31337759301653) (lf 106115557073053) (lf 136905372803273) (lf 868376)) (node (lf 56628003282983) (lf 14027399305) (lf 13872528070710125068344) (lf 12214681654))) (node (node (lf 10134560903) (lf 35737416622125) (lf 6241820755) (lf 3440961)) (node (lf 97316511015053) (lf 1396146674501828630) (lf 14832836817) (lf 3506547)) (node (lf 10537361547) (lf 106115557171377) (lf 62129722466349) (lf 131951865233436)) (node (lf 6715398561535624495238) (lf 7315497035) (lf 1810621) (lf 1876035))) (node (node (lf 109962438189190) (lf 132503030849705) (lf 47834326425623) (lf 3440975)) (node (lf 5570453523) (lf 66524279136281) (lf 1876195) (lf 3441023)) (node (lf 10403111055) (lf 125358554317000) (lf 132507057856721) (lf 1335397)) (node (lf 15637815465) (lf 12322848423588720590862) (lf 3449251) (lf 15369683030))) (node (node (lf 24740957888523) (lf 3691421747) (lf 48934106603545) (lf 3539291)) (node (lf 116560313360530) (lf 1116998273120764072) (lf 127558852591782) (lf 131951059927056)) (node (lf 1400995) (lf 127007486173319) (lf 2007157) (lf 11677679662)) (node (lf 1417261) (lf 62127843385361) (lf 3522845) (lf 1876074)))) (node (node (node (lf 1204363) (lf 1360113478899417126) (lf 63227623530515) (lf 3424567)) (node (lf 11745222795) (lf 12685058227) (lf 51133398229021) (lf 3178861)) (node (lf 84628054252200188107210772) (lf 864795044384964764) (lf 8855486620552901755048) (lf 10469269532)) (node (lf 56628003266567) (lf 8560262142083443769480) (lf 136905641107641) (lf 113262583201856))) (node (node (lf 11208351879) (lf 35737416622097) (lf 14832804051) (lf 3547567)) (node (lf 792713258540826760) (lf 101167352135846) (lf 1769680) (lf 3342709)) (node (lf 51131384569869) (lf 12953518256) (lf 16175177901) (lf 11678277678)) (node (lf 1384489) (lf 14027432139) (lf 134156258083004) (lf 933955))) (node (node (lf 2885902347) (lf 106114751766673) (lf 12617996332616565440534) (lf 3162451)) (node (lf 12013723795) (lf 66524816023593) (lf 1892455) (lf 9663873040)) (node (lf 1228942) (lf 56630687899719) (lf 132506990739664) (lf 868387)) (node (lf 8560118009301034123400) (lf 114912858267791) (lf 3383707) (lf 14362230870))) (node (node (lf 95118293082253) (lf 3691405331) (lf 14564384981) (lf 3162467)) (node (lf 47830433718279) (lf 172627352502314) (lf 62129454243913) (lf 286744)) (node (lf 1384611) (lf 1035945575462789254) (lf 66528305913909) (lf 11677810734)) (node (lf 7315267629) (lf 132505178595529) (lf 3227941) (lf 1876082)))) (node (node (node (lf 1105927) (lf 97318524510351) (lf 102157552558725185994768402) (lf 3359035)) (node (lf 13892706439) (lf 16443187381) (lf 1810637) (lf 3375473)) (node (lf 1946378259) (lf 35738221944865) (lf 58830516477995) (lf 105563585773596)) (node (lf 88859811120682653817520134) (lf 58829979639883) (lf 136905573990584) (lf 15369502784))) (node (node (lf 13356032135) (lf 35737416572945) (lf 14564368533) (lf 3260741)) (node (lf 936845489248239752) (lf 1515577) (lf 106993846205060452603936802) (lf 3449251)) (node (lf 103914386186381) (lf 811075) (lf 70926084186217) (lf 12886237248)) (node (lf 3825606697) (lf 15906513101) (lf 8658034753) (lf 15369617486))) (node (node (lf 10403029131) (lf 132503030800529) (lf 118211661586583) (lf 3424599)) (node (lf 14161436819) (lf 136901614297269) (lf 1612345848116297766) (lf 100065222246416)) (node (lf 35736342732817) (lf 56630687883271) (lf 1085497268139327664) (lf 933923)) (node (lf 7181017131) (lf 114363102478478) (lf 3490065) (lf 15435874394))) (node (node (lf 25839664226315) (lf 100617462112403) (lf 136903762043081) (lf 3408231)) (node (lf 12282159251) (lf 1548349) (lf 66528037642281) (lf 12885426200)) (node (lf 1482921) (lf 7047028807) (lf 16712114357) (lf 105565330604086)) (node (lf 15906218155) (lf 16174948557) (lf 3162407) (lf 131956831289446)))) (node (node (node (lf 2617434119) (lf 96768768688270) (lf 117661972979858) (lf 3506491)) (node (lf 1187857) (lf 1499191) (lf 14832738461) (lf 3359091)) (node (lf 6107127827) (lf 11806492703664571351088) (lf 1630361895557480490) (lf 10469810204)) (node (lf 100617059360903) (lf 113813212455051) (lf 2007261) (lf 12885835840))) (node (node (lf 9740205152083120300038) (lf 97318524526737) (lf 1761367) (lf 3211591)) (node (lf 3422740499) (lf 35737953558553) (lf 827491) (lf 3416479)) (node (lf 990878240020267148) (lf 1876169) (lf 13577380161132188991568) (lf 14362001443)) (node (lf 12416524455) (lf 1695823) (lf 3195139) (lf 13825359950))) (node (node (lf 11476885643) (lf 8855301943827497320592) (lf 118761685827734) (lf 3391835)) (node (lf 46731190542357) (lf 136902151184565) (lf 127558852821190) (lf 9664413712)) (node (lf 352291) (lf 113812943986823) (lf 1666395641519816786) (lf 100067235512366)) (node (lf 7181000715) (lf 44535523155985) (lf 3490073) (lf 16643981402))) (node (node (lf 43433863536647) (lf 4094074931) (lf 52232909905947) (lf 3228009)) (node (lf 14429642887) (lf 4094074909) (lf 132506789404873) (lf 737304)) (node (lf 1876149) (lf 15638012103) (lf 66528306077753) (lf 12214550582)) (node (lf 12684992653) (lf 14027399313) (lf 3440943) (lf 933994))))) (node (node (node (node (lf 1138823) (lf 26941189349391) (lf 50033618231379) (lf 3391797)) (node (lf 11745239183) (lf 7852236853) (lf 12765570287405265141786) (lf 3457387)) (node (lf 31338296188951) (lf 12953559213) (lf 136905372803241) (lf 16107044888)) (node (lf 56628540153895) (lf 15638143177) (lf 13872528070709319761976) (lf 131953610063926))) (node (node (lf 11208302727) (lf 26941189365777) (lf 7852433491) (lf 3473729)) (node (lf 114908697059469) (lf 1396146674501730326) (lf 14765719760) (lf 3178869)) (node (lf 85772310036618) (lf 106115490054320) (lf 13429720636300764741676) (lf 10469916700)) (node (lf 8486285992611741450374) (lf 7315529805) (lf 16443613405) (lf 15435874371))) (node (node (lf 1138699) (lf 106114751783057) (lf 12617996333166656897094) (lf 3457359)) (node (lf 10134659219) (lf 35737953542169) (lf 1908965) (lf 3473791)) (node (lf 10335993998) (lf 1630279) (lf 132507057856689) (lf 1876131)) (node (lf 12416524425) (lf 12322848423038629232654) (lf 3482023) (lf 126458199326806))) (node (node (lf 24740957921293) (lf 3557187603) (lf 66526426882121) (lf 3244381)) (node (lf 1237015) (lf 4094058539) (lf 127008761233574) (lf 9664610320)) (node (lf 1466531) (lf 127008023044231) (lf 66528306159701) (lf 11677769774)) (node (lf 3288703019) (lf 14027448525) (lf 3244321) (lf 16107044965)))) (node (node (node (lf 1335435) (lf 1360113478899417102) (lf 63228026216531) (lf 3473719)) (node (lf 13892706443) (lf 16443154611) (lf 1567303803253391388) (lf 3244397)) (node (lf 84628054252196339615170568) (lf 1581121) (lf 9150634525732254580904) (lf 10940022812)) (node (lf 56628540137479) (lf 1663051) (lf 136904835801273) (lf 117660629778496))) (node (node (lf 13355835527) (lf 62126769446959) (lf 16443416787) (lf 3178821)) (node (lf 936828446616682632) (lf 101167352135830) (lf 14765719760) (lf 3252619)) (node (lf 85835946946058649289785356) (lf 581699) (lf 132507057627309) (lf 12214255651)) (node (lf 3288670247) (lf 14832738507) (lf 1056863) (lf 16643981379))) (node (node (lf 5033385995) (lf 132504104607917) (lf 119311441748167) (lf 3277139)) (node (lf 14161207443) (lf 66524816023577) (lf 57731273252903) (lf 85771570872336)) (node (lf 10335993998) (lf 56630687948871) (lf 132506990739632) (lf 1335402)) (node (lf 1400875) (lf 113813078204559) (lf 3227913) (lf 136353804124246))) (node (node (lf 918828891648401546) (lf 7717969971) (lf 136903762043093) (lf 3309923)) (node (lf 47832447000599) (lf 172627352502298) (lf 62129454243881) (lf 1335320)) (node (lf 1417379) (lf 1646665) (lf 13724904574675183108148) (lf 131953073193006)) (node (lf 7315365933) (lf 16174948559) (lf 3260709) (lf 16643981413)))) (node (node (node (lf 1543626759) (lf 97318524477583) (lf 102158438020455122562727954) (lf 3391803)) (node (lf 113811198697607) (lf 12685058197) (lf 14832738461) (lf 3457393)) (node (lf 50029725442067) (lf 35737953509409) (lf 1630362445917470794) (lf 113260167282716)) (node (lf 100617059377319) (lf 50033081278475) (lf 136904768684216) (lf 126456722931776))) (node (node (lf 13745036271623) (lf 62126769446953) (lf 16443482325) (lf 3293509)) (node (lf 1204243) (lf 35737953558581) (lf 106994141352965631956762658) (lf 3506553)) (node (lf 121506572230797) (lf 11953940565911115726914) (lf 62129722695761) (lf 1335363)) (node (lf 7046832169) (lf 14027432077) (lf 8657969217) (lf 126457662455886))) (node (node (lf 10403045515) (lf 132504104607889) (lf 118761685926086) (lf 3473751)) (node (lf 15944596496403) (lf 106115288719529) (lf 1612345848116068390) (lf 105562780467216)) (node (lf 35736342700049) (lf 98530627489893313900199942) (lf 64329148555347) (lf 1335410)) (node (lf 3154468875) (lf 114363102445710) (lf 3227925) (lf 868442))) (node (node (lf 25839664226311) (lf 98968060313746) (lf 16711885013) (lf 3424615)) (node (lf 14429642899) (lf 4362575925) (lf 108807751456828358694338600) (lf 548888)) (node (lf 1876137) (lf 7047094345) (lf 1117027413064843444) (lf 12214362166)) (node (lf 12685025453) (lf 14027432081) (lf 3211559) (lf 15435972710)))) (node (node (node (lf 4764917767) (lf 96768768655502) (lf 14228807826) (lf 3522875)) (node (lf 82208726765350394861289480) (lf 31339772796967) (lf 6376087639) (lf 3391859)) (node (lf 6107127819) (lf 11806492703664571351072) (lf 1941613) (lf 15369207836)) (node (lf 127005875364007) (lf 13691871370) (lf 2007229) (lf 136352327729216))) (node (node (lf 92918464454791) (lf 132503030849709) (lf 48934106587207) (lf 3375437)) (node (lf 5570224147) (lf 66524816023607) (lf 860261) (lf 3359103)) (node (lf 990895282651873428) (lf 1745101) (lf 13577380161132188991536) (lf 14362632278)) (node (lf 15637749927) (lf 44535523106831) (lf 3293443) (lf 136353267253326))) (node (node (lf 13624369291) (lf 8855301943827497287824) (lf 118211594469526) (lf 3440987)) (node (lf 10182981059645553156114) (lf 136902151184553) (lf 127558852821158) (lf 15369109520)) (node (lf 417827) (lf 127008023060679) (lf 1666395641519816754) (lf 105564793733166)) (node (lf 96218878664843) (lf 44535523123217) (lf 3522841) (lf 15435874405))) (node (node (lf 9731956875) (lf 3557187605) (lf 50033349713947) (lf 3309929)) (node (lf 14429905047) (lf 4094009373) (lf 132506789404841) (lf 827416)) (node (lf 1026919682631073954) (lf 13490512009) (lf 66527500640313) (lf 12214640694)) (node (lf 15906349229) (lf 132505178546321) (lf 3457327) (lf 16643981418))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x201e11882390ebd 0x201c369822f0dad 0xcbc19a84d29013 0x203616787069017) (w 0x203e0ad816109a9 0xf52408c3810689 0x1ba2409c3d906f2 0x20242a148158472)) (q (w 0x20663608672902f 0x19dc40dc6b50bf9 0x207e3608622903b 0x1aca315c5cb0c55) (w 0x208631286b38d6a 0x17e2411c2390645 0x13ac2c048258d82 0x173435f85b0904f))) (q (q (w 0x20ae36086b09053 0x1ac2416c6c10d7d 0x1b0430a482f9032 0x20ce2e386789063) (w 0x20b4358483589b2 0x209c41bc5b1105b 0x20e640f85f8904f 0xaba415c82b0c11)) (q (w 0x6fc288483b856a 0x20fe01583d6907b 0xf5c420c3ad1021 0x211636086949087) (w 0x16c42a188478d7e 0x212e1ce83449093 0x149c2f686af0d1d 0x19ac2ea452782d6)))) (q (q (q (w 0x17b60c5820c8bab 0xc8a426c2cf0e05 0x1b242d8484f845e 0x214e17d872490a3) (w 0xf6242ac099043d 0x13ac40b48439086 0x215e0ec820e902f 0x18122bfc57f0a85)) (q (w 0x5ac13985e90d72 0x181607f814e84e7 0x153a42cc2bf0545 0x19ca42dc553076a) (w 0xfa41a2485d908a 0x188a42fc37906d6 0x13ec2a748619062 0x21961f7854c90c7))) (q (q (w 0x21022ebc6af0bad 0x1abc31948678856 0x137a333c3370cce 0x1e5c27d8869833e) (w 0x1e7c3cd875f0eea 0x21b61f784ac90d7 0x4a437c0990295 0x2643bc48718e7e)) (q (w 0x1a64323475d8eba 0x21d6129832c90e7 0x192243bc3fb0959 0x21e630086498cd6) (w 0x50a43dc5c50c19 0x187243ec4990612 0x1af430b487f8b92 0x21fe43f86629103))))) (q (q (q (q (w 0x4a3a1c7430025 0x170c31c48838e6a 0xd12442c5f3066e 0x12b424a849107d6) (w 0xd841e848878952 0x1b1636285b09113 0x1254445c4910689 0x1d9404c87b2911b)) (q (w 0x128425187c0911f 0x1d0c04787b29123 0x22562e385fe9127 0x1e3444bc3e70689) (w 0x127c3be48998f2a 0x127c3e9489b8ef6 0x1d1c009489d8f8a 0x1b043044747868a))) (q (q (w 0x20ae41582a6913f 0xa9c450c89f0c45 0x17262e486109147 0x4a32ac6b50ca9) (w 0x1a6436347318e62 0x17fe2d885ff114b 0x172c30148a78422 0x22a632a86448c07)) (q (w 0xc1c455c23b0655 0x1dec15f87ce915b 0x67c15948af8f1e 0x22ce047814a9163) (w 0x5fa45ac0990439 0xcda39fc7c50e7e 0x170c2f948b78c5e 0x2340a545c382d6)))) (q (q (q (w 0x22e604788828be7 0x22ee0b181670565 0x1e3245ec08d029d 0x2640a748b99172) (w 0x23061248326917f 0x2232461c8810c15 0x1af432e48c587f6 0x129a464c653118f)) (q (w 0x1414446834507ea 0x232e2ca85970ae6 0x2232466c5b50f9d 0x233e1f783fb0f6a) (w 0x23462d985b70f3d 0x84440dc81b0c19 0x235627e888c91a7 0xc1c46bc24f0655))) (q (q (w 0x236e35a864491b3 0x18446ec19f0441 0x2441eb83d506da 0x238620787d491bf) (w 0x207c35f48e38fee 0x1c8235fc5b10642 0xbec393481f85f6 0x1e44207879c91cb)) (q (w 0x23a627584d691cf 0x4a396c72d0025 0x1cec00948bb9176 0x217e42f85528e77) (w 0x69a475c41908b5 0xe0c28748ed82c6 0x1b22477c5510a9e 0x132c2c946c98cd6)))))) (q (q (q (q (q (w 0xe1c2a948f1898e 0x171c34b48f38702 0x23de1b283d691eb 0x18562e6861505e1) (w 0x23e60b9817905c5 0x1a8247dc22d0645 0xeb41cf46a18d6a 0x23fe1eb83d911fb)) (q (w 0x96234ec6c10d39 0x62c3ea46c18382 0x1af430549018efa 0x241635885869207) (w 0x241e07e80f70025 0xc7a484c3db07ad 0x206c151490b8c46 0x243613781d90426))) (q (q (w 0x17a4487c6b90b71 0x76c488c16b000a 0x1af434f41d383a6 0x244e0ec821283b7) (w 0x245634f86bd0ce9 0x245e3ff82bf0f31 0xc8248cc2bd0df5 0x1248dc20f1072)) (q (w 0xdb22dcc5bb0b72 0x220433a45bb86f2 0x247e01983d6923b 0x16ee1ec85bb07a9) (w 0x17ea490c1f103c5 0x249630b89238d7a 0x1c2a493c2cf0df5 0xbc2494c2bd057e)))) (q (q (q (w 0x7643b9486190c2 0x24b60c582a69257 0xbca497c3ed0689 0x62c109493184de) (w 0x172e2e5861e9267 0x53a30fc2c50df9 0x62c26c493581ce 0x24e604a814c926f)) (q (w 0x241249dc2bf0645 0x13ac2c3490589d6 0x19064228640927b 0x882422c5c70c4d) (w 0x1a5a49fc181039e 0x21161918697908a 0xa8a4a0c2c50df1 0xb1437d48c39186))) (q (q (w 0x251613785629287 0xa922bbc4330aed 0x62c48648a19142 0x1a7e491869e921b) (w 0x872491c6990d0d 0x8724a3c1f303ee 0x252e0d489498376 0x1a0a4a6c26f05dd)) (q (w 0x253e30586838d7a 0xf5a4a8c2510159 0x1524298495387da 0x25562e582ec8a93) (w 0x19324abc4fd0a99 0xfbc253464d8d72 0x256e1c480b492b3 0x1b92411c5af1045))))) (q (q (q (q (w 0x8bc4aec76f045a 0x20244ae495f8406 0x24f62d7893c92bb 0x16424b0c181054d) (w 0x150c3cf896389d2 0x15343cd4965902e 0x25a6162879e92cf 0x1e424b5c0f50291)) (q (w 0xd124b6c78f093e 0x117c22d835908da 0x25c61bd836a92df 0x1e424b9c45f08b6) (w 0x25de3c689758942 0x3540a783cf08bd 0xd6422e497981a2 0xf2422e497b88e2))) (q (q (w 0xd14215842d094e 0x16b21e4c97b12de 0x6f41728291052a 0x4c2398979055e) (w 0xebc1d8839d094e 0x1cd43ca83c907ce 0x25f64b6897701fe 0x10ac420802d07ad)) (q (w 0x25b401a845d08be 0x1e343ca897d0062 0xb41ec884192ea 0x19da4bec977006a) (w 0x3fc0a4497f8d6a 0xaba4c1c96d1303 0x3444c2c8ed037a 0x3fc3c688b90132)))) (q (q (q (w 0xd841f3898307aa 0x21043ca845f12de 0x3fc4ba878d12fa 0x22e40a6498392da) (w 0x25d44be898301a6 0xf624c3c96d01fe 0x22240d3498986c2 0x35444c82af037a)) (q (w 0x53c45c80990832 0x3fc4bd8983130e 0x25f4420896d0e6a 0x22620d3c9750f1a) (w 0x12a2420c78d07d6 0x116c4b6489988da 0x25f602e894892f7 0xd840a581ab0352))) (q (q (w 0x3dc48388b908ae 0x11b40d3873512f6 0x25ee1de884112da 0x25ec018803508b1) (w 0xef44b6884108da 0xc401a845e92f7 0x261e21883449307 0xf4404c83610355)) (q (w 0x25b439a898307aa 0xf524bdc97b034e 0x25ec4bb498b8132 0x262c04a81aa92f7) (w 0x1e3442083d51112 0x25b439a87910942 0x25445c498d834e 0x25f40a748b98f1a))))))) (q (q (q (q (q (q (w 0x115444181ab0352 0x22e41ec803506c2 0x10643c884a10f1a 0x69c4b68735131a) (w 0x1840f1497b92f6 0x6ec4bd8735043a 0xd840d581a902e6 0xd40d3896d0e6a)) (q (w 0x252e4a581aa92fb 0x25da4bec97d12ed 0x25f64bd897d079e 0x6940df84b909b9) (w 0x1e44250878d0132 0x1cd44be81a70f2a 0x6ac04c8976931b 0x6ae0d38735131a))) (q (q (w 0x210420c846d08b1 0x1e44250878d07ae 0x6ac4be896d120e 0xf5a22cc7350026) (w 0x25d43c6898d87d6 0x9824c7c1ab12fa 0x165410e82e102f2 0x13740df8511034a)) (q (w 0x252c22b842f0972 0x21041f783f108da 0x1cd43ca83bd07ae 0x6ac4be81a712da) (w 0x25ec22c898f00c2 0x11720d3c9750f1a 0x1e544c181ab90ce 0xc44be897b12da)))) (q (q (q (w 0x144c29f4459834e 0xf5a433c20d09aa 0x69c016897d08b2 0x13a44b341a792ee) (w 0x143a22cc587127a 0x252e2a68551038a 0x12a24b3c4330689 0x11c41a2497b8866)) (q (w 0xac43ba497d88da 0x12aa4c1c2b5058a 0x17c1cf83af075a 0x206c106498f829e) (w 0x264623c83449037 0x1dd4273890d0f2d 0x260c159879d0972 0x11cc37a879f12f2))) (q (q (w 0x1e541d784a70f32 0xf3c03981a70e6a 0x22e424f878f0796 0x263c04c875f077a) (w 0xf3e481865c8797 0x127c3c783cb0791 0xaca1e4c7950f22 0x5cc17243cb84c6)) (q (w 0xf261e489768cbb 0x1352481c97d08b9 0x21041e8482f905e 0x1e3c1ec88b90832) (w 0x12843c683c9093e 0x127c3c7845f0f22 0x16bc22c490d8f22 0x25de0ec879888b3))))) (q (q (q (q (w 0x1ac42e685f90426 0x1bd43cf898308b2 0x11844be84730772 0x1d7c0d38795095a) (w 0xf2444487971316 0x12ac250878d00e6 0x11663c8849f0f1e 0xacc2fcc0d10291)) (q (w 0x11640c5877512f3 0x262c3af81a71172 0x12843c688890f2e 0xf243c8849f0f1e) (w 0x1e44250878d07aa 0x5cc12e43c98792 0x16bc4b2425d84be 0x13a40e6425f9012))) (q (q (w 0x62c15184d7056a 0x9dc159877504de 0xd1c0d3873502ea 0x1e6222cc79d121a) (w 0x13ac26989658966 0x116428685910f3e 0x1a542e686090ce6 0xd1c3ca804304be)) (q (w 0x1e5c3cd837907b6 0x88412e875f0f3a 0xf3439a801300ba 0xfbc1f881a7121a) (w 0x1064217814f0792 0xd841b1846d12de 0x24341e688410f2a 0x25b41e4878d07ce)))) (q (q (q (w 0x25943cb404392ea 0xf260e082e084bf 0x1a542fe867910cd 0x183c2e685c50b8e) (w 0x13ac15386090c1a 0x11660c585af058a 0x114c4be839d07a5 0x241c3c68795095a)) (q (w 0x3dc25088b90e6a 0x14322e2c0430f22 0x171e2c885950392 0x139c3cb84590f3e) (w 0x1e6425c875f1012 0x1cd43ca80610442 0xfac02180e7034e 0xf641f7879b07e2))) (q (q (w 0x1cd44838457085e 0x3fc3ba80f71172 0x210423680430dea 0x1e44250878d0b8a) (w 0x150c42e84d6885f 0x15cc2c845cd8b5e 0x17362e684e90c13 0x704306c1c50b2d)) (q (w 0x87c11081df04c2 0x20240c585cc8ce7 0x1e6c0d386730ebe 0x116611884588b9b) (w 0x1d7c110805d0295 0x69c2e6879f08b2 0x1bd445c804301ce 0xfc436b884107b6)))))) (q (q (q (q (q (w 0x12843c683ef0f36 0xd1c1b087970f32 0x1714420846d085e 0x3fc48380f70eea) (w 0x1cd43c884a10f1a 0x248c28d40438086 0x10e021896c834f 0xf62217c3eb112d)) (q (w 0xfbc1e844598132 0x1d0c24f88708b8b 0x19ce0de88ec8b9b 0x34439ac9850565) (w 0x4a42ec0f50292 0x88c19646ef8dde 0x1ed425087d290cf 0xcb4148832a912f))) (q (q (w 0x5d40bc825b1173 0x14487862e920f 0xec01b862f866e 0x43408880dd01ae) (w 0x9b4488403b82a2 0x12843ee40dd84ca 0x10b4254490d8f7e 0x5b60b68012921f)) (q (w 0x25963a184a10e75 0xca44b6c1c105c5 0xfec1a2496f8656 0x260e03f814a92eb) (w 0x26163be84a10ef1 0x263e37c84a10df9 0x264e25683b30951 0x265619c833f08f6)))) (q (q (q (w 0x22443d9849f0f61 0x26662748592932f 0x532498c9251261 0x26760a5899b8196) (w 0xca2442c88502d5 0x12a24cfc32d03ee 0x1c624d0c4ab0702 0x1f524d1c7c10236)) (q (w 0x1d924d2c7c7093e 0x1bf24d3c763093e 0x1f624d4c6fb093e 0x40a4d5c7cb093e) (w 0xdec1b449ad819e 0x26c6047814c935f 0x26ce2c881c90b29 0x12aa4dac275055d))) (q (q (w 0x20b42c249b787ee 0x231c361482d8b62 0x26ee2d884811373 0xb4601c82d10221) (w 0x9bc24183cf0549 0xe5c31743cf881e 0xde427249bd8722 0xbac2b149bf8706)) (q (w 0x94c2a749c18a3a 0xa41bf80449387 0xdfe27d85528053 0x104620884070c5d) (w 0x161c11184e90aa5 0x26424e2c2cf0646 0xfd44ba499188ee 0x1a1c34c866092eb))))) (q (q (q (q (w 0xe54343c51d0902 0x2c40118044938f 0xd8422f4023816a 0x25264a482209393) (w 0x272e02f805707a9 0xa942e4c5c90cb1 0x273e0dd88ec939b 0x1b262d886c90cb1)) (q (w 0xcda361c6c30b61 0x8040a146398c72 0x16c445286788403 0x22961ed84a68cf3) (w 0x19624e8c5450b21 0xf6c1e046598cd6 0xbcc2e586ca93a7 0x18b430949d58b62))) (q (q (w 0x16c415286cb0c27 0x276607782c513af 0x276e22b803308b5 0x27761ea802f07a1) (w 0xcb24efc2b50659 0x1b1c2d849e18392 0xaa24f1c6990d8f 0xdac22b49e58c26)) (q (w 0x27741b649db93b6 0xb6c2cb49e787a2 0x27ae23985c693d3 0x23b24f6c473094d) (w 0x27be15682af0062 0x27c61dc83b5094d 0x16c24f9c9d1094d 0x13ac2694847908e)))) (q (q (q (w 0x27de06782ae93eb 0x140c26f81bd0b2d 0x27ee0cd84de93f3 0xda2319c633066d) (w 0x27f626e84df006a 0x20f626e883d09cd 0x185e30b86bd0d85 0x13ec2c849ff85e2)) (q (w 0x280e0df850c9403 0xcda502c3db0955 0x6cc27c46378c6e 0x198a0d9c4d309b2) (w 0x185c17746638cd6 0x19de46d86768c2f 0x120a323c9e30c8d 0x46c46dc5b11372))) (q (q (w 0x12ac21884ac9373 0x281e1a783c093c7 0x1532504c36108ad 0xaf41914a0b89f6) (w 0x283e16c8594941b 0x69213bc16704ed 0x5a425c41a582c6 0x7860b281e08973)) (q (w 0x6a20f1c16503c5 0x132429841a982c6 0x142e263850a8a63 0x1442286c4c70a19) (w 0x131c2874511898e 0x2576187895c8a1f 0x24822bbc4cb0aed 0x130c2b7492182ca)))))))) (q (q (q (q (q (q (q (w 0x13de25f84f68adf 0x15c227cc4bf09f1 0x56c0c845718986 0x14a626085288323) (w 0x105220bc333082d 0x56c0ca44158666 0x64e0ad8192832b 0x12da1abc32f06ad)) (q (w 0x58425a44b782c2 0x15262648548896b 0x74a139c15f04e5 0xcc44de41d382ba) (w 0x10461998410937b 0x12465c8f11195 0x170400245bf8b7e 0x162de80048b83))) (q (q (w 0x5aa2dec5e902d5 0x17bc0b545e98bd6 0x5ae2f8816a8bd7 0xcda144c6070511) (w 0x18d419b45ef8c62 0xeae31f83aa866f 0xa222d8c6cb0b61 0x1ad42ed42898d7a)) (q (w 0x174e34c85d28bb7 0x177a2eec66b0bb9 0x18b42f245df8c5a 0x17c635c866c8bcb) (w 0x1782303c6b90c75 0x1ae42fa45e18d72 0x1635d80048beb 0x17ba2f4c6bb0bd1)))) (q (q (q (w 0x1abc2e745ef8d76 0x18b6357867c8b9f 0x17aa318c6af0c65 0x1a4c19b45eb8d26) (w 0x16fe33485be866f 0x1702319c6690c6d 0x58c00945c18c42 0x5c60b8801282c7)) (q (w 0x4a0b4c1690025 0x59c009416582ca 0x5be0b7801282cf 0x4a310c7370025) (w 0x1d2c00946358e8a 0x18ee3ab80128c6f 0x4a31fc7530025 0x1d6c00946698e1e))) (q (q (w 0x19b63a780128cd7 0x5fa009c6d10025 0x3c0bf400b8016 0x46008817e801f) (w 0x12d20bfc335096d 0x12f40bf44b5866a 0x12d625e84b482ff 0x152225bc4c50971)) (q (w 0x16cc40b44b9876a 0x19f600388de8a93 0x18ca1e7c49f079d 0x1522233c46708c6) (w 0xf42349c3db07ee 0xe545034699868e 0x1ad646386428d5f 0x59a35cc42b121d))))) (q (q (q (q (w 0x12aa35dc00f0016 0xbec18f46bd8912 0x1b4646386c28d97 0xaca387c3951375) (w 0x33c39a46738ce6 0x20a431147378012 0x1d2e45483c68e8b 0x121a3a7c52b1295)) (q (w 0x44c0a547539192 0xe7a3adc0730eaf 0xf5c1e8881780b6 0xbc019814c91bf) (w 0xd24317490f935e 0x14c09e49bb86a2 0xcaa503c1250296 0xfbc2554a11860a))) (q (q (w 0x28563a283229427 0x504063829701c9 0x19c214bc149027a 0x191c1e146718b82) (w 0x285e24b89b68c8f 0x9ca50cc1130281 0x20842c34a1b836a 0x153411184e90646)) (q (w 0x2c39648218aa2 0x1392396c00f0022 0xd1c50ec4e90302 0x24d60898934943f) (w 0x49a510c0ff08b9 0x98c41d4a238012 0x289617a832a9077 0xad41944a278446)))) (q (q (q (w 0x1204331867a9453 0x28ae1ca834f09a6 0xf5a4efc22313bd 0xe7c02d800706da) (w 0x222e3b4888a945b 0x26f2517c02d02c5 0x28ce1a88a318692 0x1a0233fc6330cfd)) (q (w 0x19c425a4a358b82 0x145c49186568ce3 0xe541a784b3088e 0x20c0a64a37881e) (w 0xcb411180a29473 0x532051c2b50212 0x222c254410981f6 0xd2407589bc9477))) (q (q (w 0x28fe073814c947b 0xf0c2248a4180e6 0x198432f88730caa 0x26f40a48113090e) (w 0xd441a480e701d6 0x1cac3b384470892 0x1b243b08763081e 0xf6c37884610846)) (q (w 0x28ec236888b0956 0x197e3b88769068a 0x15f419682230a85 0x7dc12d4a43856a) (w 0x161a522c32d0652 0x160434a86b11486 0x39c0a44a438d62 0x20f2524c113148f)))))) (q (q (q (q (q (w 0x1dac1a38a4b896e 0x290c32a84eb088e 0x1dcc3b488290d8a 0x55c50a4a4d8ede) (w 0x29343af8807059e 0xfc41f786d30ede 0x1dc43b9840f0cbe 0x1bc4236876308c2)) (q (w 0xf6c3b483451476 0x197e3b2888b0956 0xd14254846d134d 0x197e32f888b0ed2) (w 0x150a369c26f1141 0x28ea34bc3230d2e 0x1da41a2865f08ee 0x201e23b84a88cbf))) (q (q (w 0x1cda445c9930cbd 0x324072473781aa 0x117a450c1430282 0x13a42a64a3b805e) (w 0x13ac5218692949b 0xf041a3883d0ed6 0x214441486490d2a 0xf6c1fa83950ede)) (q (w 0x1da4255876d096e 0x1d8432f84950ee6 0x222e44584610eca 0xd12396c7690e59) (w 0x51a24dc49b093a 0x158a24ec11300e6 0x170c3484a4f8962 0x121c524844894a3)))) (q (q (q (w 0x2956184832a94a7 0x117422b80cf083d 0x296612b832a94af 0x137252dc4b709b9) (w 0xde42a64a5d86be 0xe0c2a74a5f86fa 0xd1c26e4a618aa2 0x2996184832894c7)) (q (w 0x1172533c66f0969 0x18b43474a69868e 0x29ae2e186808c5b 0x29b6273837d09bd) (w 0xc8a526ca4d09a5 0x25d42554a6f8c46 0x29ce1a7844694e3 0x295a44cc89914e1))) (q (q (w 0x295a53ac33b06f2 0x158253bc33b06be 0x29d42564a79880a 0x222e4d0888a94f7) (w 0x113423183511379 0x45c0a480e70892 0x231c24184810226 0x103c36286c30caa)) (q (w 0xdbc3b9872b0ece 0x1d8c2388a7a88c7 0x1264388876508c6 0x1da44458489111a) (w 0xc7a231c771077a 0x15942c9472b856a 0x29ee07e845c9117 0x52a53ec2d9064d))))) (q (q (q (q (w 0xd40d24a7f80e6 0x9da540c4df09ba 0x2a0e15982b10516 0x1652542c0fb0346) (w 0xd12543c2b508c2 0x1372544c47508de 0x140452e4a8b8a02 0x13741bd89fc94bb)) (q (w 0x10c41d98810951b 0x6f415581a49023 0x138e22e84e30062 0x2a3e2ba82d50b25) (w 0x2a4636286a10ab9 0x197e19d833f0cbd 0x2a4e1d683af13d9 0xd1c1a78a570ec5))) (q (q (w 0x2a5e44684a8952b 0x118c2808a998ed2 0x229453183c09537 0x1924207870f0912) (w 0xe5454d877110a2 0x229625b876d0eca 0x22341a389d313d9 0x22943b18a7709c6)) (q (w 0x12dc3b488510c92 0x165c3b2876d072a 0x14a2271c4631536 0x14dc0f581b30c5a) (w 0x145c28e8377074e 0x25fc34183c109a6 0x214436286c30c92 0x138c3b584b3152a)))) (q (q (q (w 0x1d9c3b683950cbe 0x1dc43b284630af2 0x14de2078a7289c7 0x14da316c1130291) (w 0x198c52946c98d92 0x1db41ca88510cb2 0x11842398763081e 0x118c3b8876509c6)) (q (w 0x138e24484a888c7 0x13723b3c0890295 0xdec4f348a586c2 0x48c0a449d387a2) (w 0x1172531c0f714a7 0x171a41fc363107e 0x2442539c33b0ae6 0xd6452b4a958092))) (q (q (w 0x101422f4a9b8676 0x18f62f7863c953b 0x2a7e18383030e59 0x2a8611982370b85) (w 0x61e278818709a9 0xca2139c27b04e5 0xebc4c3427b85b2 0x2a8e27484e489e3)) (q (w 0xf5a497c3e9125d 0x205e1b08889102e 0xf64552c05f0295 0x20de41b8586954f) (w 0x1472554c5010b21 0x2241eb4aab83ba 0x2abe215841e955b 0xd8422e80cf1411))))))) (q (q (q (q (q (q (w 0x34c06589c89563 0x13741c3883c9567 0x2ade04483d4956b 0x692545c35b1515) (w 0x103c2244ab98376 0x2af620784469577 0x1132482c8291209 0xbc255fc4811192)) (q (w 0x2234255487f90fe 0x1da432f842f1583 0x237a561c4630ec2 0x2b1e19c8ac586f6) (w 0x1d8432f842f1586 0xab2561c76908c6 0x11e45604ac984c6 0x2b3608d84829597))) (q (q (w 0x1d8c4dcc40f1371 0x223424487651536 0x129c24c87110ee2 0x1da432f842f1586) (w 0x1642231c4630ec2 0x2a7c194465f8b4e 0x2b0e2ba85948e23 0x12b2567c4791119)) (q (w 0x1dcc3b48acb9596 0xcb2568c4630b66 0x16242d68a9f038a 0x22a43574ad38b1e) (w 0x12dc4fe876b0a6e 0x1dc43b187610eda 0x20441da8ad30ec3 0x11841c0899108e6)))) (q (q (q (w 0x2a643b5c3db0ed2 0x16cc3b985b70ebe 0x12a23b6c4630ede 0x16cc3b985910b3a) (w 0x1dac3b6838308c6 0x16dc3b9875f15a2 0x118c3b2876f0b66 0x1da41c38ac08ed7)) (q (w 0x15342d084aa8edb 0x1dac256876d1533 0x16b44f08a9e8edb 0x1d7c3b0854b0a8a) (w 0x10cc23687730b6a 0xf6c23184611322 0x1da44ba849107ea 0x25d424884a907f6))) (q (q (w 0x1d943b4876b0eda 0xd141dc854c8ec3 0xf3e07783ce8ecb 0x1dae1dc8a0b13a5) (w 0x264444683e70955 0x1d843b4876d88f2 0x16cc509876e93a7 0x118c4e987730ec2)) (q (w 0x1dbc1f78ac7111a 0x1da44e987730b66 0x1da4443876108c6 0xf9c4c844638ec2) (w 0x1dce16f85968ec3 0x1532355c5bf0d55 0x75428c49d38b12 0x2a7e044814c93c3))))) (q (q (q (q (w 0x2b461c381c50a21 0x2b4e01880cf02c5 0x1bca56ac1230e61 0xb3c3c54ad782ae) (w 0x2b560928ad495b3 0x2b6e17b82c7063d 0x2b76112822902d5 0x1e04008800f0e61)) (q (w 0xb410b8ab88e63 0x2b7e124821a9573 0x43a398c00b0e61 0x21410f40df81be) (w 0x43e215841c810b 0x25264a481a90441 0x248610f89210441 0x137a570c1e30435))) (q (q (w 0x2641eb4ae38332 0x2b9e4d0847a95cb 0x1d2e1a7874b0a6d 0x1d4e20787530a6d) (w 0x12aa398c7810e61 0x9345084ae987e2 0x2bae18083289423 0x2bc05881c30051)) (q (w 0x50406481428387 0x72c1c580228193 0x6fc0d440b5816a 0x2bb60cc821a8717) (w 0x40a577c1f70aa1 0x7f40374af1801a 0x882579c13d027e 0xbd41784af58302)))) (q (q (q (w 0x29364198a4c95ef 0x20ae0c5882b1279 0x117248ac9150ab9 0xa9249ec45715a6) (w 0x2be60738ad384de 0x2bee0b9823f11dd 0xc8257ec603041d 0x228c191486190c2)) (q (w 0x2bfe557845c9147 0x78a0b3c0cd02cd 0x24844a481a902e6 0xf5a580c94900ba) (w 0x248222cc45911fa 0xf5a47ec22100ba 0x67c15841ab8356 0x5940b182209607))) (q (q (w 0x228e15e88a2960b 0x692553c08f154d 0x69626e84e7037e 0x8b43ec83f30db9) (w 0x7643eb4b07845e 0x2c2e49282f09613 0xc82586c0fd0299 0x208a587c2fb02aa)) (q (w 0x2540844b1182ae 0x2c56258851c9627 0xf5a47bc09511ed 0xa605981cb0052) (w 0xbb20e5c8c305dd 0x83a461c20f124a 0xe1c27249259262 0x1bec07b86ee9263)))))) (q (q (q (q (q (w 0x2c661b084e6962f 0xaba0d2c3610349 0x23b40ba81bd04ee 0x6144884b1b9506) (w 0x20c4177418d831a 0x2c7e1378560963b 0x834108807703a5 0x2c8647887f083a7)) (q (w 0x18f6197863d06ad 0x832591c1db0ac1 0x9bc1514b258c06 0x131c45287e0964f) (w 0x8bc5064b29898a 0x26240d589c8941b 0x113c42141ab86c2 0x20e4106444f8856))) (q (q (w 0xe761ce83d49073 0x262619a84bd1221 0x2cae1c3837d08b9 0x2cb6311889f0545) (w 0x117c22d802f12e1 0x2c6c0168a8292e3 0x29a62308a68965f 0x2cc6016802f09cd)) (q (w 0x2cce07d80f510e1 0x53a578c00715e1 0x6045644b359666 0x180c2e5820d05da) (w 0xab407d81669593 0x12dc2734b378562 0xd761ae89529673 0x137a4a9c37d07ad)))) (q (q (q (w 0x6041064b3b89f6 0x16bc07788a2967b 0x228e24f86fd02ae 0x52c065891f0e85) (w 0x2241f88a9f132e 0x127c4cb88a30dba 0x22401485529147 0x8bc58386dd1356)) (q (w 0x265c4518223045a 0x32c2e64029893e 0x52c1eb80331147 0x12aa583c997029a) (w 0xa9a59fc3290b4a 0x3bc1628a43113e 0x1d843ee89a909d6 0x127c44e85af08c2))) (q (q (w 0x265c1f789ab07b6 0x2d064cb889d110e 0xd940a688a30295 0x26942728365879a) (w 0x29140dd81c51682 0xcb459f83ef07e2 0x127c4cb80290f22 0xd944cb40298406)) (q (w 0x1cc584820e86cb 0x180c4cb839f07b2 0x139427485430d36 0xf9c1ed85af06ca) (w 0x127c1f886dd0462 0x26944cb83ef1356 0xd9601481810316 0x2232451c0ef0df9))))) (q (q (q (q (w 0x2c261b284ab113a 0x604584835b1261 0x265c014818b134a 0xaba014c365095a) (w 0x5321b2c0f50bf2 0x1d0c04a85f98062 0xa43be8b3706ca 0x1732014c49f132e)) (q (w 0x24c644e800b0022 0x17323b6c76d110d 0x24c22e6c0fb01ea 0x80c3394b0983fe) (w 0x224c0a480d10052 0x53404a849f1122 0x2232339c9970b9a 0x13742d68b3f86b6))) (q (q (w 0xbd419584b703f6 0x13a43eb81d905e2 0x11ac2c285870aca 0xb4c4d487dd1262) (w 0x188c587879105b2 0x17f441288810d66 0x22742d782110bf6 0x1b740898073056a)) (q (w 0x604091871b0112 0x34433982b3037a 0x127c44888930292 0x265c2e6814d012a) (w 0x2c242a846738052 0x26ac169832b07de 0x88c11682310f22 0xa415981bd0ce6)))) (q (q (q (w 0x2244449814901a2 0x53404486dd012a 0x19ce24f89970b9a 0xeec449c1c307a5) (w 0xf62498c991075e 0xf9c3a18033073e 0x5340a58b070196 0x2692583c49f132e)) (q (w 0x1f74077882b1496 0xad423087611352 0xfac44e849f1136 0x221c4cb83ef1356) (w 0x20ae4cb889d079a 0x12ac24a8ac51119 0x2c1c415889b895a 0x19cc0148997113a))) (q (q (w 0x12a43b084aa8053 0x16e429285bc8ce7 0xdc06d80d70a82 0xec088810d07c6) (w 0xdf41b6403b8b5e 0xe761ce899087c7 0x10bc2a1843712c5 0x1f7433984ad07b6)) (q (w 0x22742d7846108d6 0x165a415c997093e 0x16b24b1c2d90ec2 0x1f5c0ec849115ee) (w 0x258c3ee85850aca 0x150c2a084e90a3e 0x44c4e583db085e 0x1e440a6814b15e2))))))))) (q (q (q (q (q (q (q (q (w 0x20c431486b71046 0x20ac01d85d90bba 0x1d043e8889d0b5e 0x23c51f80470f46) (w 0x54424f89970052 0x17dc0ca403b8462 0x35c01b81d3000a 0x43408887d701b6)) (q (w 0x1e8c3a087d108d6 0x165201bc151093e 0xb6406bc761086e 0x133401b87dd0ce6) (w 0x272c14e85bb085e 0x5340a58af100be 0x180c2ef88230f22 0x227401d869b0c56))) (q (q (w 0x23c51f8047000e 0x54424f89970052 0x35c21740378462 0xec1ce84ac8077) (w 0x265c047889d0ce6 0x6ec13b82ac8077 0x1df41968a4502ea 0x1f7416782c50f22)) (q (w 0x14cc01b82b50076 0xa40068203093e 0xdec4254037813a 0x12b425583d50862) (w 0x44201dc3ef07ae 0x189c2ed88f51056 0x16bc58782cb0c4a 0xe41188151147e)))) (q (q (q (w 0x23c01d89ab006e 0x35e44e89970052 0x13d42ee86b70b0d 0xb643ee846b05a2) (w 0x291424f85af056a 0x53457880d70f22 0x2740a88037035a 0x227401d89ab0406)) (q (w 0x265c014808f147e 0xfc44494037893e 0x17c02a80370dba 0xa4047849f0296) (w 0xdec1b64037932e 0x127c01b86fc8077 0x35e092814a806f 0xa404780370e36))) (q (q (w 0xdb2014c49f132e 0x2a9c02e8af111ba 0xde0a5814d000e 0xdc3a1803308b1) (w 0x269c0a6814b0196 0x127c4488029111e 0x1d0a01bc99707d6 0xdc1eb89cb0066)) (q (w 0x223c0a6814b0196 0x265c0148891093e 0x18c03389108053 0x18e259855e806f) (w 0xf1206dc5050a99 0xf842a1410d869e 0x74e2ff82128223 0x16c2168c18b114d))))) (q (q (q (q (w 0x2c31d439d92aa 0x2a2c2c7ed001e 0x78a2ecc2410476 0xf0a2edc21b03e6) (w 0x86a2efc4850d6a 0x3c005816502c6 0x86c02b8a2e8bff 0x442ff4625843a)) (q (w 0x18a6216841e8bff 0x2c00780111105 0xe543c8469b8f2a 0x23404981708d6f) (w 0x20ae53683689047 0x212e3cb834f0f1d 0x22460e081bd0435 0x1072449c34709cd))) (q (q (w 0x14b457d441d885a 0x2446595850e914f 0x6a24aac9750aa5 0x87410d8093037a) (w 0x26961ca83c092c7 0x125c25583b70285 0x21c0468012934f 0x26cc17049ab8126)) (q (w 0xb7416f800a945f 0x1fc04188ba947f 0x12cc3c14a4b81fe 0x2bee0a886d495ef) (w 0x2c1e1cb83910821 0x4ec09f83bb00dd 0xcf426389fc9613 0x8541954b41898a)))) (q (q (q (w 0x2d1616f832c9687 0x2d1e24484610951 0xc725a4c4b709bd 0xff41a24b2d965a) (w 0xc410f4b4b87ee 0xe1c5014b4d8056 0x78a501c5930b2a 0x5cc448821f00b2)) (q (w 0x14fa448c1c1037a 0x2d461178b4f89d6 0x2d4e22388a90781 0x191e25083950c8d) (w 0x164a5aac975094d 0x2d5e2ba85ad0522 0xd125acc3950909 0x245426943ff87fe))) (q (q (w 0x295c004836a922b 0xe1c2884b5b883e 0x2d7e2c781c916bb 0x137a5b0c1d90a31) (w 0x21e41084b638a06 0x2d9e280834496cb 0x22e1f8808b07a9 0x2da624d830b0b59)) (q (w 0x1b1a5b5c2d90559 0x2afa41ac4b3106a 0x103c5664abf881e 0x2dbe1c1851096db) (w 0x2dc6377846b0cd5 0xcb25b9c163166d 0x2dde1208b7585ae 0x100a4bcc0f512f1)))))) (q (q (q (q (q (w 0xab25bcc33b067e 0x34c22d4b7b851e 0x115c1be89da96fb 0x8ec183832693b7) (w 0x2e0602c821a96ff 0xac415680cd04ed 0x124429885ac819b 0x2e0410f4b83867e)) (q (w 0x7140df821e9703 0xce41cf8812970b 0x3c008866c9027 0xb7c16e87e5147e) (w 0x1dae278876a970f 0x12b25c4c4eb0f05 0x2d2c12d4b8b92fa 0x10f40144b8d92ea))) (q (q (w 0x12e60fd84b88053 0x2cca314c0d30c51 0x4435d4b3381fe 0xfb61f680da8d77) (w 0x229a55dc49f1575 0x128435748a782f6 0x29d61c08a748d5f 0x2b1a29bc4a10a6d)) (q (w 0x181459a4ac78702 0x26260b08988966b 0x29ca5a8c5b316a1 0x245424a738686) (w 0x1b2625086c8950b 0x2da2501c8f11405 0x16cc4134b6982f6 0x271e25089c6904f)))) (q (q (q (w 0x6323a9c4a10ea5 0x128c5a9418d82b6 0x28ae2518a2a96a7 0x290a051c1070145) (w 0x16d44104a438b66 0x27162da89c49043 0x2a6a55ec49f1579 0x16dc506447588ea)) (q (w 0x1c3e250870e941b 0x11623a5c4a30e95 0x127c55f44598132 0x28de2518a369537) (w 0x14c255fc2fb0d7d 0xac51d4b8f83ea 0x2e460ce8a829477 0xc0407081231611))) (q (q (w 0x12cc26a40e1801a 0x288e0038a229613 0xe2a5c9c5211109 0xc9a26dc03509b6) (w 0x78a5cac2d30606 0x7d610d8b8103ea 0x135a5cbc991141d 0x3d44da4b99869e)) (q (w 0x1cc0c0821e936b 0xb5c169872c9737 0x2e7e0688276973b 0x23b25d0c40512e5) (w 0x2e8e06682770012 0x13242a74ba5851a 0xd3c5a94ba7898e 0x2eae2d1854e9753))))) (q (q (q (q (w 0x23ba5d6c36b08b9 0xac25d7c19f032e 0x48c4b54bb18056 0x2ed60cf8a029767) (w 0x53c157828f173d 0x1164409836c973f 0x189602e862488b3 0x204e26f8a6d0a21)) (q (w 0x6425dbc08d01ad 0x29ac27b4bb98bee 0x29ae0dd80cc89ef 0xd725ddc4fb0b25) (w 0xd342084095812a 0x2cdc0ce8162869b 0x3d407d8b0486bb 0x2ef6043814c8823))) (q (q (w 0x20125dfc1670559 0x1ffa5e0c7f709d6 0x2c125e1c7f309d6 0x17640078bc58022) (w 0x18da5e3c23b0482 0x8ec2ec800f0022 0x443354bc98482 0x2f2e3f8800b001e)) (q (w 0x121a415c82b09cd 0x152c4c54bcd872a 0x14725e7c4df1056 0xf6c3574bd1872a) (w 0x2f56207855c97a7 0x5a25ebc49712f9 0x1314005800f0022 0x2f6e0cf881297b3)))) (q (q (q (w 0x3c5eec01102c5 0x1b9c1f087bc97bf 0xb7c120832697c3 0x2f9625989f497c7) (w 0x261a5f3c4eb0b05 0x261e22d845f06f6 0x2ec25f4c46b1575 0xe042cb4bb1805a)) (q (w 0x14bc2a84beb8706 0x14be4c8847712ea 0x204a5dcc5e91771 0x3e41574bed838a) (w 0x2fc60cf82ac97df 0x16602c806107a9 0x2bb25f9c3ef0aa5 0x3fc5814bf58482))) (q (q (w 0x24840308bce97ef 0x20ac04c88dd043e 0x2f3e25b8a85033e 0xd125fcc4730959) (w 0x11c444349939326 0x1c044d48bfb911a 0x3f458b49a9931e 0x3ec3774b17887a)) (q (w 0x443774bfd81ea 0x1c040058701001e 0x3c005866c97ff 0x592600c7e50022) (w 0x1cea601c0110016 0x1ed4008800f0016 0x301e27d8a80980b 0x1a7e2af869f0419))))))) (q (q (q (q (q (q (w 0x13542af84e91115 0x12cc0c588330d42 0xbb431b861b0c32 0xa7410181d9180e) (w 0x2b7c396488b84de 0x59417a8c011116 0x2c0b18bd90b0a 0x15e45908011001e)) (q (w 0x222e1948303060e 0x58c44582ad0e61 0x3c35d80110016 0xc0c18385791642) (w 0x16a44e1488b8652 0x222c19485070b26 0x222e2cf85928b53 0x153256fc57312e9))) (q (q (w 0x30262c885ad094a 0x1514605c88d095d 0x253c1514c0d8a0a 0x9bc259818b16c2) (w 0xe94213867e929f 0x157c1ba81b709f2 0x135426c851d0ac6 0x12cc0ec894f041a)) (q (w 0x183c4918833112a 0x9bc151860b03b6 0x16145c3867f8316 0x18d43108637129f) (w 0x1cc415a85790a66 0x16a416e82df05b2 0x15e4299894e8c43 0xb7c16c8731056a)))) (q (q (q (w 0x1e943f085a905ba 0xb74310800b0976 0x1f82310c5a905be 0x3c25d87a5129e) (w 0xad42bc85330c42 0xb7416f82d90e62 0x19fc60046218b52 0x12ec3d287e10fda)) (q (w 0x15e429986210022 0xb7c16e8731056a 0x80c60385a905b2 0xb7416f8bd905b2) (w 0x2e9c2ff44bb8b52 0x12ec39682490c43 0x12ee2d482df05ba 0x16a60c081cf0435))) (q (q (w 0x1ef225dc8d90975 0x7643c2463580f2 0x253e2bb84a88f4b 0x303e25d85ad052a) (w 0x50c09f805500dd 0x304e25c84aa9823 0x1c01681e30439 0x303c609832a982b)) (q (w 0x304e1928baa981f 0x177a60bc00f0025 0x1b7c1ca811b00f2 0x223444b87d30e3e) (w 0xfbc1fd8499119e 0x12241698b9d1802 0x93c12482571386 0x16842a683db0a9e))))) (q (q (q (q (w 0x19122efcc13181e 0x62c1e182a310f6 0x1f841ca826f00f2 0x225c3e987ed0dbe) (w 0xfbc1fd88cf111a 0x2c31b4b9d87b6 0x30663f0800f0022 0x1cc46008b9d0e59)) (q (w 0x2e760c58b268e5b 0x2a04396817d1189 0x95c124824f0bbe 0x16844e1854f0a9a) (w 0x12dc15a8c13181e 0x177c5d583268bbf 0x168c4328c048e5b 0x177c25083290606))) (q (q (w 0x2196396824f04a6 0x157c593857d09a9 0x17f40ed887b12fe 0x12cc0c5820d0bf6) (w 0x1f743ea81d904de 0x15f63eb87db0efa 0x1612462c3030651 0x21e41e145858022)) (q (w 0x3c09349c3841e 0x1e44ce814b0dbe 0x30141ca89c300e6 0x15340ec83db07de) (w 0xca418483030b46 0x93c124871104ae 0x177c396822304a6 0x2eac4628c009757)))) (q (q (q (w 0x2a04388857d10ca 0x88c2ef84b70976 0x1cb4124824f04a6 0x27bc5d283288afb) (w 0x177c39682530492 0xfbc2298a8c8e23 0x9dc2a684a9055e 0xd9418185a30b4a)) (q (w 0x12dc26e85df0652 0x16c213bc57d0e22 0x30c2b1457d964a 0xfce1f985528bbf) (w 0x1c46117884516a1 0xc82396c8390639 0x9b41544839845e 0x1dce2818772908b))) (q (q (w 0x1642432c40f163d 0x1fca58fc4cb098e 0xf141e1834f072a 0x257c404879a964b) (w 0x2d460c587f292bf 0x2e9610888570f0a 0x2eae2db85b51005 0xcaa50ac2bf1429)) (q (w 0x2e0459b4c0f848e 0x306e126832a9827 0x121232ec1790cb9 0x2ccc0a4487f90fe) (w 0x21a40cf8bec983b 0x249e493832297db 0x83410780190329 0x65600e81928033)))))) (q (q (q (q (q (w 0x662de85f50031 0x135260fc07307ad 0x21c0a546798cf2 0xb9c29c85189843) (w 0x197632e81e29847 0x872612c9230a31 0x2cc44154c278122 0x25e04b89209853)) (q (w 0x21c2615c1251305 0xfd42a84c2d8126 0x264423c850d185f 0x2d8a618c5930b2a) (w 0x8fc39f4b638332 0x297c1eb4c33848a 0xfc42564c359296 0x12a42498b4a986f))) (q (q (w 0xdc0504c39895a 0x30f611c81109877 0x1b6c61fc1570df5 0x21c2621c0871883) (w 0x54c37d4c4580ba 0x3112624c719188f 0x3116065821d169a 0x40a625c9971051)) (q (w 0x29241774c4d8196 0x314616e8594989f 0xe2a629c2dd15d5 0x109c2b8438b805a) (w 0x315e2fa85bc98ab 0x1f3262cc52d0e7d 0x31763bd8c5b84de 0x255253cc56514f1)))) (q (q (q (w 0x313c1524c5f8a0a 0x188c44f88310ef6 0x317437d82bd063e 0x29c2627c78f0ef6) (w 0x1f3c3e58c61900e 0x318e3e285b50b6e 0xc7431187571639 0x1f3413786fb057a)) (q (w 0x1b6c0438c630446 0x31140a54b1d987e 0x1b6c0438bbd188b 0x318c6278b1d187e) (w 0x30b258ec77b0f1e 0x5240a68123024a 0x227c3e68ad301ce 0x318c11183230c46))) (q (q (w 0x12a2627c6fb057a 0x31140a64ae795ce 0x5340918c2c988b 0x31c09f4c2d8292) (w 0x2344388c2d0246 0x313c616cc450126 0x1e3c58e82f50ef6 0x50e21a8142989f)) (q (w 0x12a42558b4b0156 0x311461f86db0f8a 0x313c61f86db010e 0x2ae3c78b1d05ea) (w 0x20c43e689a31299 0xaf418d8b1d8c46 0xbec37d81530ef6 0x1e3c11180ab0e32))))) (q (q (q (q (w 0xaf458e831e988b 0x1c6417d877b0df6 0xc32627c78f0156 0x30c4148896303e6) (w 0x167c2a788630a0e 0x2b7c2a84c318b46 0x26444f94adf8b5a 0x30c456f859b0a56)) (q (w 0x16d42db87cf0f96 0x3114055878f0f8a 0x27cc6238c4e93e7 0x2ae05587190f1e) (w 0x49a4f9c26f0c2d 0x52c618c0cb15e2 0x2aa622c087177a 0x272c0934c478932))) (q (q (w 0x272e0a6814b0196 0x2c3a627cb1d0641 0x88c62286db163a 0x311c38c82fb0ef6) (w 0x22d46254b0f8f1e 0x188c41882f1039e 0x268c36d8155063e 0x1c6417d88af188a)) (q (w 0x2c76587878f188e 0x317c3e58239189d 0x1c640aa82fb0f8a 0x22342488c450db6) (w 0x1f146238b0f163a 0x2c3e055878f0ef6 0x2c7631188311299 0x1414622c5a10a99)))) (q (q (q (w 0x311e446849112ea 0x16d42db87cf0f96 0x2ac3c787c5161e 0x2c3e17f85bc8157) (w 0x312e25584b90b59 0x121404c83950f61 0x21440738663029a 0x1f343e4826f13ae)) (q (w 0xfac4e54c4f8f82 0x268c62789970132 0x312c2448499111a 0xc0c4a18329052a) (w 0x8ec3e5873f0b66 0x1dec3e282490482 0x31624e5c7cf0156 0x16cc5f34c4f9122))) (q (q (w 0xc1c448873e97cf 0x2ac45c832d0656 0xb7419449cb9396 0x90411d873f0606) (w 0xc1c5a2873e98b3 0x272c62c832b0606 0xc1c39f40ab8156 0xb7c28485989397)) (q (w 0xc0c18385ab0e7e 0x14263e2888d08f2 0x13e22d5c57518a1 0x13e626a84d906ea) (w 0x154447983b90689 0x278c53884ad18a3 0x2d8262cc6db0802 0x2d42aa4c5f82fe)))))))) (q (q (q (q (q (q (q (w 0x26441dc83bb016b 0x1b6c20084ad0956 0x88c117822d0f96 0x60c15143b98f8a) (w 0x7643e442c38586 0x6240c180dc98c7 0xe72632c1d103ae 0x1cc108439d83b2)) (q (w 0x26442564c67829a 0x124c24b842f18d3 0x12b424b899098d7 0x29241544c6d8956) (w 0x17f4440887b129a 0x1b6a637c26f0bf6 0x1cc04488c30462 0x52c4ce81269187))) (q (q (w 0x31ce08f87c098e3 0x158a63ac573125d 0x12d462ac55f18aa 0x16f42e185f10d5a) (w 0x206e40d885898ef 0x272a49ac0731269 0x15a42af49cb8606 0x31e6337816b096a)) (q (w 0x223263dc2b514c9 0x12b425580b30712 0xa9a63ec7c500e6 0x220443d82f11492) (w 0x31f449985fb0bfa 0x8b43e586db0802 0x7643968223045e 0x1cb60c585b50f92)))) (q (q (q (w 0x1b6c499c4010955 0x31f6117822d0f96 0x22543e481d9041a 0x126462d88590c1e) (w 0x62c39682fb0e32 0x154c46a84aa8e5b 0x8b43e586db0802 0x188c18e8223045e)) (q (w 0x1f240ec82ed1062 0x1f1c2da87c518ba 0x1f3c3c788af0e5a 0x23563bd80ab0ec6) (w 0x16fa40dcc7d1035 0x275c4ea80bb18e6 0x265a62dc73d0f42 0x12643e58a139426))) (q (q (w 0x204c0ba894e98e7 0x14c24a7c4990b5a 0xed423d84350402 0x253c25589a10952) (w 0x1f1c25b8c730a66 0x76440d81810e5a 0x316c3bd87cf0932 0x206c0c4818302d6)) (q (w 0x126462e87c903b2 0xbe417d82f70e32 0x22bc2da88d505ea 0x1dec39e87c30f1e) (w 0x8063e780ab0ec6 0x1f2a396c43118a1 0x318c179481b849e 0x289c10648af9102))))) (q (q (q (q (w 0xc244d148d585da 0x1cc10882230656 0x23524a7c1130296 0x182c44a888118c6) (w 0x1d8c3bd82a30c1e 0x275c524861691ab 0x230c5f987ca944f 0xcb44e581c9132e)) (q (w 0x44c49282230656 0x39c0a6814900e6 0xbb430c887b054a 0x16fa461c7cd0ef6) (w 0x1a841528c7901d2 0x318c461492590f6 0x1392461c77b144e 0x2e34256838706f6))) (q (q (w 0xa54625888d0922 0xcac47c81c10e7e 0x1f1c46182f50652 0x1f1446a81810316) (w 0x253a461c7630ef6 0x72e3bd81cb18de 0x220446acc6305d9 0x52407382a50c16)) (q (w 0xbc04d460b8226 0x12dc1f7840109c2 0xcb44e581c90aa6 0x744492494f8656) (w 0x88c107885703ae 0x1cc02b86fb129e 0xa94073814d0292 0x186c30c889510f6)))) (q (q (q (w 0x60c3e3860b05de 0x72c0c0818b0312 0x1dec39e87c30f42 0x16cc3e587630f9a) (w 0x1ec2305c7cf1186 0x2b1c2fd885700f2 0x268c43b88af0f92 0xa546258499111a)) (q (w 0x93c12b873f0db6 0xca419581c10446 0x16cc3e5860b05ea 0x1f3c3b187c51186) (w 0x1f3c1008c5d1286 0x1b6a100c0ab0ef6 0x1f140ab8acb0802 0x15ac23e84148c17))) (q (q (w 0x194425a855f0ac6 0x16fc2e08c770cde 0x2ec0ec81d703a2 0x20a4569894d05da) (w 0x60c44f88310d3a 0x2cb4311818b0312 0x39223ec26f063a 0xed406485ad0aea)) (q (w 0x264423b89a7076e 0x1c6424c8c6d0952 0x3263e282f505f6 0xc6c311883111a9) (w 0x16dc3e586fb0c16 0x1cf43e187a108fa 0x9bc3b183b90af2 0x1f3448c80c90ef6)))))) (q (q (q (q (q (w 0x804055877b0f1e 0x12d60c58c7688fb 0x312c2b5c58d0951 0xb7c281888a8c17) (w 0x26fc44646519396 0x194419583290c16 0x72c0c0818b0f8e 0x1dec3e28acb04de)) (q (w 0x234c59341cb8f9a 0x62c27287c68ca3 0x1ec403c86510302 0xfac1c183790db6) (w 0x182c39f888d049a 0xca411182dd05be 0x2b2c0e582f50656 0x72e3e6877b0f8a))) (q (q (w 0x84442b80670969 0x1ec40a880790142 0x1b6c2e988950d42 0x94430d86190ec2) (w 0x14244e5894d0952 0x88c38c89a305ea 0xb041968a650652 0x1bec0e582b50572)) (q (w 0x1f341378acb07b6 0x1f0c100857908fa 0x1d8c3bd873d0f8a 0xb6c39f40678156) (w 0xfe41ff40a185aa 0x72e0ec82ec8157 0xbc417680c104e5 0x2e045a681668183)))) (q (q (q (w 0x59e0cf8b03055a 0x2b82100c4b30ac5 0xe1c2ca42739702 0xfe654785750a1a) (w 0x15ba1ffc1c913f5 0x10a62c185870852 0x14a223eca510a51 0x18ac39544b5874a)) (q (w 0x2d8401f868b039a 0x147c4df83690962 0x154c1f984df09ca 0xfe27f819b0a9e) (w 0x8341d2818508f9 0x1a0c44a8b610a3a 0x1f3425986c30d8e 0x1f0c35f82f905ee))) (q (q (w 0x7360ec85330e7a 0x170c1d286910a51 0x1a0c1348b610a3a 0x1f3425986c3073a) (w 0x764299873d0f86 0x7360e682250452 0x1b6c296803f0e7d 0x1afc111822d10c6)) (q (w 0x1f2403384fb151e 0xda63568c54807f 0x1f1c1f9c4eb1091 0x1cc0a644b18f9e) (w 0x174e30188570a13 0x12cc36186830a39 0xa3414882ac8c17 0x1d5c0468c1c8ca3))))) (q (q (q (q (w 0x30d2345c0670226 0x16d4493472b87de 0x1c6424c8c2c8ef7 0x20d2424c2f505f6) (w 0x2640c087b106a6 0x16f410e821b0b72 0x73c0ee81d504e2 0xbc417782cd0592)) (q (w 0x1dec1118849063e 0x1f0c3d086c31102 0x87a457c5b50e7a 0x20ac5e7809917da) (w 0x22bc3e3819f150a 0x16d434588290c46 0x1f243e687cf0f1e 0x20a2457c067096e))) (q (q (w 0x1dec3c748c38b6a 0x8b462c87ca8ef7 0x188c3bd8223045e 0x1e3c3e787c51186) (w 0xbc23bdc8af0ec6 0xee406488570eb6 0x1cfc296854e915f 0x13542748a8f1866)) (q (w 0x67c0cb87c70966 0x23459948c38302 0x73c13182210566 0x32434582f105de) (w 0x19c3c787cd1186 0x234e3e488191062 0x234c3b181d9115d 0x1f2441485b70f96)))) (q (q (q (w 0x20c4412877b0f1e 0x87411c89aa915f 0xabc0e787cb01ea 0x25fc13182f11186) (w 0x16c436286170b96 0xc7c11182b51826 0x1e3c064868b0642 0x22bc31187c90f9a)) (q (w 0x11f2469c0670ef6 0x1a0c28e851703aa 0x230c3d88675072a 0x16b41ae86510cfa) (w 0x15346198589136a 0xe8429583f50aa2 0xb2c465899108f2 0x1cf43e182b5058e))) (q (q (w 0x19c37d87cd0f1e 0xf0a163c7c50f96 0x86c1ca88c30cee 0x251c0f987b100e6) (w 0x154456f895907b6 0xb540508c4f0a5e 0x30ba297c0670f8a 0x14bc46589910a56)) (q (w 0x1f14163831b0446 0x1f1c259878f0192 0x188c3e487cb179e 0x19c3e6877b115e) (w 0x16942828c08858f 0x311c163452f8b3a 0x1f1446985b70f96 0xb1e3e0877b0f1e))))))) (q (q (q (q (q (q (w 0x1f2c0e6803f0f8d 0x3243e48321045e 0x188c16387630f1e 0x29c201fc77b115e) (w 0xc6c15a88cb08ee 0x1f2c3b187c50772 0x232a0e6c78f0b6e 0x14ac29689910142)) (q (w 0x14bc44640a18f8a 0x1f2c05087c5039a 0x324033878f0b6e 0x188c3c782c7007e) (w 0x33201fc77b115e 0x26439540a1832e 0x19c3e28997179e 0xbc449f84d48193))) (q (q (w 0xc7c31188311032 0x2b9c4bd85ac839b 0xbd417d87190932 0x13ac25981cc858f) (w 0xbc40e788dd0f8e 0xb1c18f86231062 0x1a2c04c86fb059e 0x16bc3c787c9132e)) (q (w 0x1f2c03387cd0f9e 0x1852064c03f0192 0xc8403986230eae 0x7360ec85af1236) (w 0x154411183b98f92 0x265c064876307de 0x14be3c7803f058e 0x14bc3e5822f0771)))) (q (q (q (w 0x1d8c01f878f058e 0x2b1c51640c98192 0x14ac1f789591316 0x1f1a163c5a1179e) (w 0x87446e8223169e 0x20c447a82f1039e 0x19c18f86230c4e 0xee462588488773)) (q (w 0x166c2d082c70f96 0x32428f85af0b46 0x1e3c37d82cf00ce 0x265c04c868b0f9e) (w 0x88c0e642c7807e 0xd6c1be82fb10be 0x22342488719012a 0x1f2446f8a130932))) (q (q (w 0x265c3e2852b07de 0x76459e84de812b 0x1f2425b81cd89d2 0x189c41288f50a7e) (w 0x1c4442787c70c46 0x1d8c04a87cb045e 0x1e3c37d82cf058e 0x147c3e7803f0b5e)) (q (w 0x1db44cb40958192 0xfe04a803f0f8a 0xfdc04ac9910951 0xff444640c98956) (w 0x3102163cacb0192 0x25d463643b99266 0x2c2c42b43f78926 0x1264624452f83b2))))) (q (q (q (q (w 0xfc3c783b90b37 0x4940a987188773 0x5340a58b330df6 0x32462045a39886) (w 0x30fc3c746158f8a 0x12dc0e685428c4f 0x16c434a86030f92 0x1d8c11784b11052)) (q (w 0x12ac2d1861507b6 0x1f2c2db803f00ce 0x1e3c2cd878f0772 0xfc44cb41cd807e) (w 0x12ac37d81570db6 0x4dc0e188428773 0x30dc04484930ece 0x54c36d871907e2))) (q (q (w 0xee44cb86fb02ae 0xfc3c787c5039a 0x13ec12489ee807f 0x272c60d413785b2) (w 0xfc16982d70e7e 0x9444e541c380ce 0xfc0e18329065a 0x73603c820e8387)) (q (w 0x11321dcc34709c9 0x118a258c32f0666 0x1cc0c08209043e 0x8d419142098446) (w 0x7fc0fb8862846b 0x24a456c86f28b37 0x24a44b486f48b47 0xee60c083b88c2b)))) (q (q (q (w 0x300a33ac22f0d7d 0x6ec540468b801e 0x1cae1a38abc8e23 0x1b522c2c7ed0b09) (w 0x1b5a39ec6e9057e 0x2e623b1c78d00f2 0x46c38b477b8302 0x66c06647c58f66)) (q (w 0x130c25f85809093 0x217e1ca86e28b03 0x305a457c4fb0b2d 0x1652461c00b0022) (w 0x24ac3ff48d38ae6 0x2466003836a91ab 0x246e2da822f1429 0x136233ac5b70ce9))) (q (q (w 0xafc5e54925869e 0x4433449278e62 0x18fa495c00f0016 0x24fe007800b0022) (w 0x250e137840f0ac5 0x1f443a087a31109 0x47408f85be910b 0x224e0c08892823b)) (q (w 0xd36224834d0895 0x282a395c4610e55 0x7c434549478a56 0x25a60c58b08929f) (w 0x25ee28e847f0ac5 0x26d6183830317b1 0x2f2a4dfc1d90ffd 0x1fea4fdc3070606)))))) (q (q (q (q (q (w 0x93c1934a1383b2 0x3c0058742944f 0x1fa449f4a2d8022 0x29461a787f4927f) (w 0x2b0a516c7d31459 0x1b7c4614ad985aa 0x2b7e1838c1a9187 0x33243ac2d710e9)) (q (w 0x10e40724ae18ca2 0x1aea21cc13b0282 0x29dc41e4ae79642 0x13341b08b29156a) (w 0x21260ba88489617 0x2a7607383471539 0x2122596c4c709b9 0xd8422e4b3d85ae))) (q (q (w 0x289e1838a26971b 0x2e66007800b17b9 0x126c2d64bdd819a 0x210e1b0884297db) (w 0x2fce0198453135d 0x442601c1fb04b5 0x27ba423c231108e 0x71426f4ba39746)) (q (w 0x24ae38f892a9813 0x2912459c1251165 0x68c59b4c179092 0x1fc5524b3796e6) (w 0x28e607d8a38954b 0x292c60dc0ff0299 0x26c55988ba9497 0x23b44bc4ab380ae)))) (q (q (q (w 0xe1402248ed8012 0x18fa022c0ad0162 0x2b631b866b120a 0x5321c2c30511ad) (w 0x235e07f81491566 0x23b4559cb2f0299 0x1e43df4c1d81fe 0x18d43734c2d8dd2)) (q (w 0x257e101895e8c6b 0x4325e4c7e11791 0x12844d2410d8946 0x26962db8c3c8947) (w 0x213a070c17901c1 0x141c09b484f8b6e 0x2d3e2d98b4e826f 0x13da477cba711dd))) (q (q (w 0x57c63244f7897e 0x11f6260847c985f 0x372592c49f1649 0x127c1a640dd82be) (w 0x127e2508b58869b 0x1cb250ac5b51429 0x2af43d0472d974e 0x2bfa5acc32f0f5a)) (q (w 0x1f6251dca3b005e 0x9445ba4aff969e 0x30ce16988c496eb 0x261a61ac22314a9) (w 0xb5c1b246298c52 0x3fc0a68c1d165e 0xd945d888ba930f 0x3fc0a4814d00ae))))) (q (q (q (q (w 0xd961b28b36983b 0x30f625689e308f5 0x26a61fc9950806 0x2ec40a64c4180ae) (w 0x50c2544bb181f6 0x4dc2c941438926 0x4de16c828d0532 0x1ecc3d88b6d0e2d)) (q (w 0x2aec1a787d48927 0x2f4c37e4b6d8896 0x11ac25687050e06 0x31040a44bd388c2) (w 0xf6c0864c41829a 0x12b43fc8c2d1887 0x2f4e5b6846117a6 0x31266198a6b0659))) (q (q (w 0x12240a680a90955 0x103c5f48acd01ce 0x27fc0ec8c008153 0x313e4958a2d0236) (w 0xbd418383091892 0x24aa628cc330652 0x15940548c4b0932 0x214441686590cc6)) (q (w 0x1cfc5ff8a2d08d6 0x2a65e5825b0b0a 0x316625485771895 0x2a9e443837b154d) (w 0x2232249cbd30925 0x3ec249816f154e 0x12244768ab301ce 0x21cc36188c70932)))) (q (q (q (w 0x93436286550d8e 0x316410180a902f6 0xad461982d70656 0xaac633416f98a2) (w 0x2a9c3d844938302 0x268c3e4888d093e 0x2a0c0b787c11666 0x1224249881312f2)) (q (w 0x225436188c70932 0x2a425b817b0d8e 0xcac1118c590406 0x314415a8c3305ae) (w 0x221c2178ac482df 0x215a249c491111a 0x5bc3fe84930c6a 0x5ec12686c7112a))) (q (q (w 0x31644ca82030152 0xad416b832b0446 0x18ba054cc3318a2 0x27fc246805102ba) (w 0x2b3424380eb01da 0x103c5f4811b16b2 0x231c362865508d6 0x13cc2b38a2d0d86)) (q (w 0x11ac41b882d097e 0x161449f8bff1256 0xc1c18489fb1396 0xad416b80a905ea) (w 0x24aa054cc3318a2 0x122424c8a2d1372 0x23642c2832b18b2 0xb7cc3310ea))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14499438098204019736582),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,411078048925814595148352666896638757109794),(17,7674746351356946292876),(20,778327),(27,16616688715103144019930474951534026758),(29,1035947225669755014),(31,14362869846),(33,12885680192),(34,6494010598407284031622),(44,114363102224523),(49,13651113095330943262770),(51,14362787926),(66,792729752825897095),(69,113813010899089),(74,136904500281548),(75,932341341274325127),(80,828762948831142057),(81,673497714993779046120530518030),(84,614090802930801252990123229231),(85,1085492868750647441),(86,41210936217133817416515543696430268472),(90,8892393607401084952716),(96,6368958896100940936211556945182760),(100,136904500281489),(102,101167352152230),(107,10537255051),(109,1121528814205796553),(110,247607957162471252242194317318),(111,381162111102365694651421744963710412275720),(112,869294244422115472),(132,12282085511),(134,12322888959833724805134),(135,119311374639250),(136,111225898279992691517685777),(142,14942272563556993163270),(155,75264524470952838343073969),(161,117110606110860),(177,91819019944070),(178,94018043199622),(179,1040432681274704047),(180,124804368777350),(181,14905419600110310195234),(182,92918531571846),(183,614091104387470387553478885463),(184,99515601338502),(191,194621209362531),(195,13208413748962376736809),(198,2089335797133173826439968242941962),(200,10846928735012546469894),(201,10847144907794660253702),(202,10847144907794660253719),(210,69823804979453883109982342),(211,1914089222441615402),(212,1035927981128999046),(213,8523422700980246069390),(217,7302553858654636807934968194465862),(225,14362484822),(229,1414189110893363247),(230,11142189231282564972561),(233,4722789847075960176654),(237,3416435),(240,11678351531),(241,11544125578),(250,130303940485286),(256,13651108587333000773682),(260,51680335159311),(282,96718788228417968478093329),(302,1080969475564880016),(303,1035933475129811008),(313,96768768704678),(315,16175136961),(317,136902151209143),(324,126034796609696959604080660),(331,990908476791406732),(353,11437526291494759424041),(355,16711975057),(360,38689426680315922522431502),(411,14794739153262386675778),(422,465523393786755840861655188370248951742470),(427,12027664488512367419398),(430,828762948495360138),(434,127005942538378),(436,123324084731801904668377138),(447,1121528813870252208),(450,132504104575133),(453,1049465169229701263),(462,4722848419710847303727),(469,124523344331401877609070604),(476,127558851551271),(484,864792845495992497),(485,100616455241779),(487,284754017687187865070553219097),(497,1049465171377447046),(502,1121528814205788361),(505,38690090848697360352673840),(507,1121528813669032093),(508,75264487744095128357609640),(511,1040455771153162409),(520,824254949210833034),(522,12470404365078758055954),(523,12470512453668838203410),(526,121510397894802),(532,931043344366741608341088698420),(535,125358554357967),(540,6936786505969716838540),(551,8412692696942356586638),(556,69521130766646064897409158),(561,11677712430),(563,122408203798455938494070850),(570,136903627759817),(574,33853944681719847509622818),(589,125359158263965),(590,10066550799),(591,12765628834750780792858),(593,12322906976431257542726),(600,1540282755446235158),(602,1639371844329496620),(603,227),(604,15906513073),(605,16712081601),(621,128106460790951),(625,1769565),(632,1026942225639629000),(635,297137347494716228791800496162),(636,891425031574052344718489354278),(644,1228815),(645,1117024664621465768),(646,1080992019110232232),(647,1117020816129196200),(648,1117024664621220008),(659,269902968788123804504984715298),(660,1639371844329504812),(663,3947873474142919671822),(664,131957301805228),(667,103367400792108542938767439),(676,911181903773496907051444265040),(693,136905641132217),(695,1675403390463148084),(696,1675405039931916340),(699,136355885293748),(702,4722789847626051567654),(703,911162559004888571988586995760),(704,1693423836756484184),(706,98967590600818),(717,1121528813870096557),(721,136351656190009),(724,96768767647783),(725,136903694753973),(728,28992077918),(732,14351864145614343323654),(733,8486466158039661658246),(734,14315123789751604543522),(735,14942159955973048975366),(736,15089733908562725388294),(737,15089887040847405711394),(738,132505044336838),(739,75264635363109006095352008),(740,2810167),(741,3547451),(742,963870935705796703),(743,3252489),(745,1950141109204549679),(746,3514641),(747,3252501),(748,8412584591307564245127),(749,851277098341679242),(750,3514649),(751,13651108582381641228307),(752,3186971),(754,3547421),(756,14499591230488700059682),(757,14794739135668052885538),(758,11142297321521979711530),(759,14499591248083033849922),(760,3187043),(761,11745312907),(762,3186983),(764,11208343687),(767,8412526042313250930856),(769,3547439),(770,118209782169742),(771,3187015),(772,136904768684245),(773,38689869460746878073782314),(774,1121515066820534441),(777,3547447),(778,136352327213111),(779,576512433376870426),(783,66526493745207),(784,8892141388229699272872),(786,792729752087707787),(787,963875879145185297),(788,8412710711340395880598),(789,3547457),(790,1228827),(791,2028448957264014187361744988487686),(792,14647165200672710262850),(793,14942313105852063088706),(794,927820695726317583),(795,1035908187906162790),(796,15052993570294320398402),(797,80273610948722),(798,247614002861602096447494873094),(799,1080944184179867760),(800,3023183),(803,4722848418062922276878),(804,3514703),(806,3187027),(808,103916131229862),(810,3449175),(812,3514711),(814,1116998273120690314),(815,1121526614914212056),(817,3514715),(819,12876277769596593307714),(820,702641815480746012),(821,1116972981198831736),(822,80273610948714),(824,262474119589653374185372729350),(825,136904500281551),(826,4169387534761486311456),(827,2941263),(828,4722834913862318014502),(830,64685206127272410331078795),(831,19940752691209069401735408180477222959),(833,3416427),(835,264948790558054204299589271594),(837,1026919682631098536),(841,911187042852144603715137839207),(843,316946806048744554688024018976),(844,114363102478407),(845,864790096045736000),(846,3383667),(847,287236849347309189185243791398),(848,3449203),(853,13761568335255637671942),(855,100949254004974105169363023),(857,3449209),(858,2842959),(859,864749957629435968),(860,1745107),(861,1026919683100868776),(862,1704029),(863,4722789856972772868128),(864,7084382987553988771984),(865,27918336094),(866,28186771550),(867,28455207006),(868,38689869442725882091987023),(869,11806492703664302719005),(872,23287824478),(873,1445718706063073302),(887,80273610948632),(903,4722848418613416312911),(904,70126220951324129169359015),(917,12618550336945597931607),(918,1085489020795486384),(920,819754099772031030),(922,8486326530506415587462),(923,1035943925054292115),(925,927821796849270862),(926,9150404794861318774800),(927,963869287847886934),(929,80273610948698),(930,21542994014),(931,7822338331537795268742),(933,284757342233196325944452268046),(935,74962293182703809416765640),(937,284757342233196325944452268058),(939,1163291),(941,221199),(942,819733752497750062),(944,1121521666105155791),(945,7600923328665922953231),(946,72846340947973834312122568),(947,13892796561),(949,41377109994087445669221092327994007752),(950,16711975119),(953,1121523315305357481),(957,13208620915095327400015),(978,100059182391339),(994,113260167282715),(1027,16711909589),(1028,864786795631353905),(1029,196819561537603),(1030,1080930438539124793),(1031,196819561537571),(1032,125359158403281),(1033,9150666051479267508390),(1034,9150233644884560453681),(1035,1040449725382910156),(1036,3383655),(1037,7896075755594160406614),(1038,2941231),(1039,1035913683047817277),(1040,596758433233301074223644999712),(1041,99517547561103),(1042,3383599),(1043,4464634545523806421080),(1044,27717009502),(1045,8523413693231168536710),(1046,4722911482202540408888),(1047,1697914241036337190),(1048,3383611),(1049,3481959),(1050,38689869460746878073749542),(1051,4722911475605470642232),(1052,96718788444595699669393440),(1053,100615380738099),(1054,74962256293719262832951494),(1055,972895730972352647),(1056,954878032853188672),(1057,69823878775441777262977166),(1058,1396146123604934675),(1059,38689795660254835544285201),(1060,127005942538409),(1061,8486466149785069477952),(1062,1035894441594331193),(1063,11806425149669892284448),(1064,28723642462),(1065,1080949679992610877),(1066,113811266068646),(1067,1360145914559586318),(1068,11437526296992653131814),(1069,132506722082992),(1070,1035928531287302278),(1071,648568379422629904),(1072,38688024574640084572438554),(1073,1121528814205984944),(1074,13651113095329869389879),(1075,12953518129),(1076,1044962122311065775),(1077,559606930624056423382736355374),(1078,16175005903),(1079,13892968602),(1080,963850593868234838),(1081,3481935),(1082,132504104657065),(1083,16175005897),(1084,2744623),(1085,3449143),(1086,106113409384588),(1087,28413151371721600210911258),(1088,3416379),(1089,864771402066083904),(1090,27203930336646697224339496),(1091,15302590671),(1092,1040449725382910154),(1093,136904768463032),(1094,15302631624),(1095,78621121822766),(1096,12416573609),(1097,127008760193063),(1098,3481903),(1099,15369617503),(1100,132506453770455),(1101,15302525135),(1102,15369683039),(1103,3383607),(1104,8117522258919379148940),(1105,49483862171671),(1106,1044962122311327951),(1107,1117025214175502509),(1108,2810191),(1109,106115489980589),(1110,12953444525),(1111,1121528813870317752),(1112,1040432131183337622),(1113,13892821131),(1114,113811266068650),(1115,14315123807345938333762),(1116,12953493680),(1117,824241204979908742),(1118,96217603424395),(1119,113811198787734),(1120,1085473625686343855),(1121,810742502202146832),(1122,12953518261),(1123,3416411),(1124,2842967),(1125,136905372663992),(1126,1117010363989803073),(1127,132505983918158),(1128,136352327802993),(1129,136903694917816),(1130,136351119769643),(1131,8523364136590689566854),(1132,16174817453),(1133,4722789871818260496410),(1134,1040432130981970062),(1135,114363102494918),(1136,1035891143059628115),(1137,126450683011155),(1138,85769557909565),(1139,105558955417664),(1140,13208413754460270542886),(1141,972895731307430035),(1143,9150670557827942449320),(1144,16711983288),(1145,132505715417264),(1146,3481969),(1147,127007553347719),(1148,136351858475181),(1149,96718788228417968880746513),(1150,96218408771726),(1151,113812742193290),(1152,1035927975893524519),(1153,1026938926232289430),(1154,38690090848697360352739384),(1155,1080970025589129360),(1156,113812742193233),(1157,15200693613227128848416),(1158,136353267253343),(1159,119311374598343),(1160,9150634525731381903510),(1161,1360145914492403726),(1162,35063091988392191936053318),(1163,1116998267818156087),(1164,1035941177416278155),(1165,36574175430877293685628960),(1166,2941243),(1167,936862532081139847),(1168,96218408665226),(1169,3481963),(1170,13208332681419566997542),(1171,74960116241692341310070841),(1172,136343804387383),(1173,810742502202245148),(1174,11437445227251558113302),(1175,1085492868750647503),(1176,616563056490275686824585339022),(1177,16175038609),(1178,1812127759),(1179,13208332681418425950255),(1180,13892763783),(1181,96718788480624496352821280),(1182,972895730300936330),(1183,1080962878159519856),(1184,927808048926761015),(1185,13651108582384393183287),(1186,1666395090623021111),(1187,1121528813870252237),(1188,8486322025257252274310),(1189,74962293209726508034818248),(1190,1414193508939915290),(1191,1026919682966642856),(1192,7121204400513036157064),(1193,1049453076279795854),(1194,1085495068847669424),(1195,1085497268072218825),(1196,132505916866767),(1197,8006823787225169404044),(1198,1080959577744744497),(1199,1080969473349263407),(1200,1396207697464320022),(1201,8486335539904828006570),(1202,927821796849270879),(1203,1103507267595632840),(1204,108203104088588605979025455),(1205,12282183827),(1206,1116994424628740273),(1207,1116998823077920948),(1208,8486470663288824971407),(1209,8486470663288824971398),(1210,132506453704913),(1211,105557411618859),(1212,12282282131),(1213,7505387856700126030734667175772187),(1214,125358889951436),(1215,3449191),(1216,14429905050),(1217,10335953035),(1218,113261912252470),(1219,1035946124748710062),(1220,29922832695026112912244742),(1221,114363102478511),(1222,113812943978638),(1223,13825204248),(1224,136904500256972),(1225,125358822817992),(1226,16644751565),(1227,14362984543),(1228,136905573728361),(1229,10403078286),(1230,1204366),(1231,12953518253),(1232,1802441),(1234,13577312602188029632529),(1235,112712559599764),(1236,14831837208),(1237,96217066496016),(1238,963886330949066886),(1239,977398780709625990),(1240,13892763787),(1241,136905573990569),(1242,124807523311784),(1243,14765629585),(1245,16617114724944771795730637837180223498),(1246,2028466290842674116885172300431366),(1247,136347495292971),(1248,916185041101089603360561643547),(1249,232756908816962640674497576974),(1250,7626978365443625745080110658355225),(1251,32342381650910976496230442),(1252,1040449725517127830),(1254,1544765462205054998),(1255,1035925232752582790),(1256,9187577559523492823249),(1257,9187582063123053093072),(1258,576512432705716250),(1259,4722789852024635015190),(1260,38690090763120168722120729),(1261,8597218685024632193230),(1262,114363102478471),(1263,12952477745),(1264,1630362445917470765),(1265,1745104),(1266,1950088878576943126),(1267,8486466158589753508040),(1268,1121523865061089449),(1269,75264635363109006095343816),(1270,136903963369680),(1271,8486331036855090659496),(1272,15906570445),(1273,4722884448507866308634),(1274,13208413754460270772294),(1275,950360688727310483),(1276,1121523315976634537),(1277,1116998823144915064),(1278,8560329705974331457736),(1279,576512433376804890),(1280,1121530463808970968),(1281,9187577558973266985127),(1282,1802321),(1283,120956816359563),(1284,1040450275608510671),(1285,1121528814205984976),(1286,96718234826095207838384153),(1287,1121530462130938039),(1288,106114483200145),(1289,131948911910955),(1290,4464535439940503601184),(1291,13758603409),(1292,990895282651758619),(1293,2312442300053332916468614301057042),(1294,127006881423399),(1295,127000640020519),(1296,118761685827767),(1297,10470252679),(1298,12953452605),(1299,132504104665261),(1300,12953550905),(1301,2170475350252355925755882562535503),(1302,98967590600794),(1303,75264635255001721431572660),(1304,16617195862012337906097615151594356742),(1305,2028466291749552967052931537059858),(1306,13318846477486608433158),(1307,284758853980834210783664201807),(1308,12282110087),(1309,968356393055805575),(1310,136128068501605072126751663321861440331782),(1311,9187505475537685807239),(1312,188431),(1313,124526480408516941180502096),(1314,8855306451275415355536),(1315,1261591),(1316,221207),(1317,118209782104209),(1318,128457260727661745998151750),(1319,1666456664415027250),(1320,8855473044873370263623),(1321,10537320595),(1322,12953452701),(1323,118761685942470),(1324,132504104698001),(1325,15571148998),(1326,1121523315976626377),(1327,132506990485703),(1328,132506990485680),(1329,14429692051),(1330,12953518237),(1331,222108463186019),(1332,118207567044679),(1333,828762948831158441),(1334,127008761258150),(1335,15200693613226860347424),(1336,132506453770452),(1337,1121528264047395029),(1338,14430118089),(1339,127008090284233),(1340,1666466566462398514),(1341,118761685827719),(1342,1121502422705299632),(1343,1261583),(1344,8560329705972183711912),(1345,100616455241874),(1346,15503646855),(1347,136905572950073),(1348,1121521666105204940),(1349,1121523315976560841),(1350,8560329705974532849870),(1351,136904768413877),(1352,4722888963654916227154),(1353,136903627743435),(1354,16616688715104353167133541411229655046),(1355,15302590664),(1356,16175136976),(1357,34760011924705551143452694),(1358,118203070603287),(1359,13892763793),(1360,123616834470152191827386402),(1361,127006881923177),(1362,13624287371),(1364,1121530463137759433),(1365,1630361895557480459),(1366,114363102445713),(1367,14564352146),(1368,1040450275608486035),(1370,74962256293719262833090758),(1371,114363102478481),(1372,100067437764751),(1373,12618090910408166268950),(1374,12618090910408166268998),(1375,4722789856971967430685),(1376,15302525128),(1377,136903694680245),(1378,977395482241892553),(1379,14564319433),(1380,130873009199294453656182826),(1381,16711975120),(1382,12765570287955625000989),(1383,136904500289753),(1384,1117024664621359281),(1385,1396179110161997846),(1386,819741454247182390),(1387,819690869933482001),(1388,136903694672053),(1389,11806492703664101392409),(1390,122105197422654854925770786),(1391,12953428113),(1392,103916198355110),(1393,1044962122311000233),(1394,114363102445743),(1395,6789212565475876470904),(1396,14765645969),(1397,106115221594269),(1398,1040428282691272873),(1399,1085497266528559277),(1400,117659959222411),(1401,66498447057536491931697290),(1402,96218677100583),(1403,8486321992267675230262),(1404,1396198905330729015),(1405,6715263390865646919705),(1406,1950085030084952078),(1407,111230030386696200110424112),(1408,8486322025256245641350),(1409,1040432681274695830),(1410,788210208669253766),(1411,2028466291749516073564784185065478),(1412,13208386729564038815782),(1413,9150666051479267893455),(1414,14429569159),(1415,117269494126181939113377821),(1416,96718234961208694821560337),(1417,13893034119),(1418,1630427866859126826),(1419,118207634554904),(1420,1040455773166624934),(1421,8486326528305781686406),(1422,1445718706331508762),(1423,16711983320),(1424,15369437304),(1425,1878064824006098994),(1426,100953791849970842697588750),(1427,1396179110161997862),(1428,125908511481958),(1429,128107534688406),(1430,127008962789574),(1431,8486326528305781686415),(1432,127008760782983),(1433,100615448510550),(1434,824243403734728790),(1435,1040432681274458250),(1436,15503769766),(1437,1121528813870399654),(1438,127006546518185),(1439,1040456873080905927),(1440,127008962691278),(1441,869298093920968847),(1442,136902151110825),(1443,761945),(1444,15571148966),(1445,125358554357905),(1446,96768768532615),(1447,13577348635934797389872),(1448,1035886192102858791),(1449,26599578134329822517215302),(1450,1085492869287575764),(1451,1121526065158389941),(1452,1540348726412509251),(1453,69521204589671502350762184),(1454,1117024664621359272),(1455,131957033476281),(1456,1630362445917470767),(1457,1121523315976298665),(1458,1508732266602610702),(1459,9187528014429429596364),(1460,1099008064873668765),(1461,1121502422369714342),(1462,846820504349002472911067013142),(1463,1117024664621293736),(1464,9150242661980829327447),(1465,828762946549137542),(1466,106115154387089),(1467,106115154436265),(1468,1080981022584717456),(1469,1103483076057931942),(1470,972895727415115923),(1471,106115221545133),(1472,96768768655499),(1473,1099010264769462444),(1474,128104850071694),(1475,1121502422503882858),(1476,8486321995566612815926),(1477,125358755676364),(1478,1040450275608486038),(1479,131957301805227),(1480,824254949143756935),(1481,153825742750172195952898288667683769876514),(1482,106115154485424),(1483,9187577552374452461751),(1484,1026919682631073959),(1485,96768767614991),(1486,11437499296285676986415),(1487,1103483076057677966),(1488,8486470661086043488339),(1489,8486331036855224877224),(1490,11142869348493644128270),(1491,16175112368),(1492,31133086873891927057096778),(1493,136355549028417),(1494,69521204589668203077222534),(1495,614091105974070521880817033383),(1496,12349530247),(1497,12282208403),(1498,75264635363083714307678375),(1499,11745337483),(1500,2028374673607142817089751238328326),(1501,1121530463808970936),(1502,11745280145),(1503,6789226069126523469958),(1504,1117019159076413545),(1505,1117019159009247337),(1506,564555066033151200969620537478),(1507,8412584591307564245134),(1508,8486371567602402451558),(1509,1116991675178483832),(1510,104576031423285595711594522),(1511,1085494518152093871),(1512,13355924648408021327914),(1514,13651113095330339184727),(1515,1026942225639727261),(1516,124806650757288),(1517,74962256293718160435437736),(1518,8412544060560386654376),(1519,8412526040113757872262),(1520,927820695726858321),(1521,1121502422705234089),(1522,108203325485551235583762502),(1523,13872496542763753201720),(1524,103367622207080622914215958),(1525,136903225057464),(1526,9003074082840069505181),(1527,968375087236792467),(1528,1040432681274720431),(1529,119310837670039),(1530,1040437628540108969),(1531,1040449723772100783),(1532,16711868624),(1533,125359158386895),(1534,100615448510488),(1535,98967590600728),(1536,98967590600810),(1537,8855504605810728960144),(1538,927840490828922958),(1539,75264524642109965081100456),(1540,1040455770616176806),(1541,125358822785224),(1542,9187564046525319119064),(1543,106115489980561),(1544,66498447197157976588845200),(1545,828762948562706598),(1546,792729753228730503),(1547,72544072441935699729825936),(1548,1035926881885814886),(1549,14429905038),(1550,14429913271),(1551,114363102445583),(1552,11745312913),(1553,896302744545095595916033155121),(1554,1914089222441812010),(1555,932341891634380939),(1556,8523413693231168536719),(1557,10537279627),(1558,9150512881256066572303),(1559,30225580708309479234822183),(1560,963870386285666455),(1561,12953510069),(1562,12953296945),(1563,14497210513),(1564,125358822367377),(1565,203543699298603833271004418297796624095009789440016390),(1566,136353804845256),(1567,9150666042132076757136),(1568,927837190817448070),(1569,12323366350190788861966),(1570,132506722214096),(1571,136905372762333),(1572,106115221610665),(1573,134155184079025),(1574,963870386218524806),(1575,445710404151788968701529129007),(1577,136902151151773),(1578,112443752355270242096021554),(1579,10884029392041627942946),(1580,1117013666484879537),(1583,109420847483397865003073583),(1584,136905372762332),(1588,136904500183244),(1589,1121521666373574813),(1590,136904500183197),(1592,10470146186),(1594,9187582063122516156623),(1595,503637843795665278203456558679590902759458),(1597,12953296953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394490,get4 s2394490 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394490 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5bc17a8309189d 0x2a446c88750e7e 0x6ec5cc40a99866 0x9ec1968307019a) (w 0x30cc05482d911e2 0x12b45628c3c8153 0x124e235890482df 0x1efc476c3e10219)) (q (w 0x268e37487f9185a 0x1e820b7c99502dd 0x256c01144b18962 0x11ac3824023895a) (w 0x46c3ea495b8f92 0x11ac38349b98e42 0x1f1c23587029397 0x92445c86208f8f))) (q (q (w 0x22aa553c87508c6 0x2e042ed48ab860a 0x6fe0df82728bb7 0x18f626a80210c79) (w 0x27fa050c1750141 0x2a1446b4a25944a 0x2b161698aea9567 0x174c08982231449)) (q (w 0x16c40ec80ff0292 0x2bfc3ee4a259802 0x261c0544aff8faa 0x13ac33c498788c6) (w 0x24fc5e581810966 0x2f2406685851802 0x2dfc5bb8c33065a 0x124c60c4679930e)))) (q (q (q (w 0x2ffc39f893f1796 0xad416982d7115a 0x2c22249c9870cf2 0x33460085850302) (w 0xd1c2308a208cf3 0x12cc15a89f5106e 0x13ac60085850cf2 0x127a33cc6c512fe)) (q (w 0x19e45e54bc98236 0x30cc4568b771832 0x24fa249c9870926 0x19e65bb8c33115a) (w 0x2f4e4568b77127d 0x124e4c384930cf1 0x2e9c5ca8b770bfd 0x124c4c38249114e))) (q (q (w 0x2acc56f8a248927 0x2cf423180a91866 0x316419540a98926 0x2f6a33cc4990612) (w 0x124c05484b716ee 0x2e5446c85fe930f 0x2cf426380a90492 0x2a6249898704ee)) (q (w 0x124e15980d51505 0x1baa4c3c2cf0e11 0x5c41724a25824a 0x1e32559cb7302da) (w 0x2f363cc8791179a 0x19aa627c96b0cd5 0xd3c3de4c519856 0x1d163a288fa98b3))))) (q (q (q (q (w 0x107c19d842b1759 0x57c0b08562883f 0x806207820082bf 0x1e5c3ce88350f31) (w 0x112c62c87f68857 0x107c4b94bad9576 0x8d61668234883f 0x252a3a7c74f0689)) (q (w 0xf4419c83410762 0xfa43a74c5991be 0x3544fb43e9867e 0x27de425878c81ab) (w 0x316e0bd8259174d 0x17e02f80570b75 0x1e3462ec4b317a1 0x265c2e6893898c7))) (q (q (w 0x67404b45cd800e 0x2e460048b90812f 0x31962e681010299 0x319e3ea84a10f6d) (w 0x319451dc0091475 0x1f6425087ba98cb 0x31ce25086dc98df 0x17362e6810118c9)) (q (w 0x52a632c0991609 0x1a5a63cc08f00be 0x31f62d784eb059e 0x31e263fc473163d) (w 0x26442e4c798b9a 0x21c42e68c81829a 0xa463c8b330b9a 0x173464088ba90e3)))) (q (q (q (w 0x3fc4d8887101fe 0x16742c8487190e2 0x107c069896a9177 0x21c44cb80ff12e6) (w 0x11c43a748718b9a 0x26c61f7847308da 0x31e626384c90a99 0xfbc63c89b11815)) (q (w 0x2ad65968ab49363 0x23c1b282d9007d 0x5bc23c84f107aa 0xa444e84ad0956) (w 0x26bc55a4b2d90e2 0x2cb65968996935f 0x2ac449e81691631 0x226441e493d86c2))) (q (q (w 0x11cc23884f1096e 0xd841eb805b127a 0x13342e68b291112 0x1b6249ecb2d10e2) (w 0x11c44464ab198e6 0x24f444b84ad1817 0x259249ec4ab165a 0x5240a680d300ae)) (q (w 0x31ce5af8b02965b 0x15c0cf897912c9 0x2d2c0a4814d11ae 0x3fc49e85cd08da) (w 0x2cb24b2c89710e2 0x3fc4b2845b0b9a 0x2ca41b089028b9b 0x133407f85cd07ce)))))) (q (q (q (q (q (w 0x265c2e6c93d10e2 0xffe1ff88489207 0x305c5b782ab1691 0x17446e803f167a) (w 0xfc4047814d0296 0x24f41f788710ce6 0x1734014889d1206 0x5341e68a5a8ce7)) (q (w 0x19cc1b28b3316be 0xfbc43880290952 0x2274446893d1206 0x24f42e6890307d6) (w 0x19ce52588d68b9b 0x212607382b515a5 0x11cc23887f10689 0xd661ac888c90e3))) (q (q (w 0xa5a44ec1550d99 0x12843eb48d78246 0x24f644b888c9207 0x240c3dc49658956) (w 0x2cb60a987009207 0x1b3a599c46b0df1 0x22fa5a4c15302ae 0x2b941b184531602)) (q (w 0x161a580c5cd0132 0x1da4162818b105e 0x12ac2308b011352 0x1fa425984eb095a) (w 0x1fb440b89b10fc2 0xd043f887810fca 0x25942e685af1582 0x20be44e86ea902f)))) (q (q (q (w 0x227637281570e0d 0x25962e6802900cd 0x5b44094817902e 0x5a447b816382c6) (w 0x12843ed48f791ee 0x11c425644a18f7a 0xa42e68067102e 0x26a611c8c7c902f)) (q (w 0x2bc05981f900e1 0x7e60ab80128167 0x22ea1b1c36314f5 0x1b8a4d8ca5706fa) (w 0x13ec5464a7b934a 0x12b423989649603 0x29d449e4817902e 0x26a249ec817132e))) (q (q (w 0x265a4b2c81707b6 0x2c9a4d4c8971132 0x227c26f8c178302 0x1a5c3118c6709d2) (w 0x55c11c8b1112ca 0xb1440b83db0b5e 0x2bb234bc5cd130a 0x17fa588cb6f15a2)) (q (w 0x137c55c81991172 0x15c45681e31622 0xd9c0a681491882 0x205c2e68ab508a6) (w 0x27d454e856286cf 0x227c40c869d15a6 0x319c27584b31486 0x9bc34b804306ce))))) (q (q (q (q (w 0x11842368b4b1562 0xb1425b84a10952 0x225c4cb881707b6 0x31bc48685cd130a) (w 0x263c481893d1352 0xd9c23984a886cf 0x1da21b3c93d132e 0x150c1118231043e)) (q (w 0xf344fa88190d2a 0x1fb452b84b3068e 0x1b7c45284eb0352 0x1fc459487e50fd2) (w 0x12442628177098e 0x16bc2528363110e 0xfc41f783db0b9a 0x25921b1c367102e))) (q (q (w 0x1fa436f870102ae 0x11b44be88711652 0xfc41f783e70952 0xf361b18367102e) (w 0xbd4418811b05dd 0x13ac521826f0e3e 0x1fa43f686790b5a 0x13243e987811652)) (q (w 0x25f4438817d0996 0x10c254846108da 0xf6c2e68363079a 0x205c1b383ef07ce) (w 0x10e01485cd00ce 0x27aa1b1c97d110d 0x2c7c21684371412 0x2c7c21784a908e6)))) (q (q (q (w 0xd9c40b83ef07d6 0xa4033804308e6 0x1fa41a240298b9a 0xd9e44882e28087) (w 0x20ba1e6c3350ce1 0xa4414442d9692 0x128630a8774886f 0x16be017802b08b9)) (q (w 0x3fc302845d06d6 0x1736014885086d7 0x1c6a338c0290da1 0x270a34bc6fd02a6) (w 0x21dc24d469d80f2 0x1da616786f88da3 0x74a40bc2531689 0x27a20e9c0290316))) (q (q (w 0x1fc3a345078a0e 0x20a61fe84ac9033 0x171a417c1f303c1 0x18345a245c7963e) (w 0x9045a2460d85be 0x1e342da87be9063 0x1f742da879090a3 0x23445d5879a90e3)) (q (w 0x12844eb8774912f 0x246422e489f8052 0xdae1b580ff024e 0x13140bb84c71501) (w 0x240e03f80ae91a3 0xc72485c2fb1215 0x16cc3dd490d845e 0x16cc3fd49198f7e))))))) (q (q (q (q (q (q (w 0x16cc3ec493d8ffe 0x16cc3fa49658fba 0xf8437449858ff2 0x214c3cd498f8b66) (w 0xe541f0869c90a7 0x257c3cc879b0dae 0x684042469d8052 0xca4483896c810b)) (q (w 0x62c3c349078656 0xa4362496d8fea 0x265e0148a148d8b 0x236a4d4cb2d0e3d) (w 0xa422348db8052 0x12160148484888f 0x1202241c0290905 0xa422544818052))) (q (q (w 0x1136014844c8897 0x121a224c0290891 0xa41e144878052 0xf1601483c48787) (w 0xf1a1e0c0290781 0xa44eb43c78052 0x276601489d893af 0x16c2416c0291059)) (q (w 0xa436145b18052 0x1b1e01486c68d87 0x118a4eac02913a9 0xa434344638052) (w 0x27a60148acc8d0f 0x2a4241ac0291069 0xa455f49eb8052 0x209e0148826942b)))) (q (q (q (w 0x185a4e1c0291385 0xa443f46178052 0xe76014839c90ff 0x182a35fc0290d7d) (w 0xa42be460b8052 0xb4601482d08afb 0x27fa104c0290411 0xa448d49ff8052)) (q (w 0x19d601486749237 0x24124f9c02913e5 0xa442349058052 0x2a460148b6c908f) (w 0x2a9a056c0290159 0xa441b4a9d8052 0x12c601484b0906f 0x1d12054c0290151))) (q (q (w 0xa421547458052 0x2a9e0148bcc8857 0xfca558c0291759 0x1dac4c840298052) (w 0xfbc3f6886d08e6 0x25621f9c3ef0956 0x11e406d85050cbe 0x2b2a06dc3ef07e6)) (q (w 0x314c2c243f38fda 0x25d23b5c817070a 0xfec3f6849b100e 0x1e410e8462900f) (w 0x1dec3e6481780e6 0x101423189db0436 0x25fc18d8487045a 0x190c322862b118e))))) (q (q (q (q (w 0x7cc40b83c30c96 0xa441ca85850236 0xad42d687db05ea 0x16544e884e90a96) (w 0x1fdc3fe85911366 0x15cc3ce8a0102aa 0x36c3de84bb111a 0x100437383fb07b6)) (q (w 0x1c9c3f6897508ee 0xcb206dc3f3100e 0x1964225431b85b2 0xfee4e6844887e7) (w 0x17b2325c4c512e9 0x264231477b83b2 0x273610f8462900f 0x21fa1e4c3c90aa9))) (q (q (w 0x3bc1fd45558236 0x2ae601681a890ff 0xe2e10d838b0439 0x1f261ca8b250f91) (w 0x2afe3ea810d0f81 0x150c2a081ef09ed 0x2c460158a3a959b 0x18ea170c29505c1)) (q (w 0x35c0a680fd01ee 0xe540ec89c29653 0x251e1fa8946965b 0xad4111816708c5) (w 0xb545bd85949693 0x2dee39684ac96db 0x23aa13ac27517dd 0xea42a048eb81f2)))) (q (q (q (w 0x2cae595850c8753 0x8325d5c1c10141 0x261c4024bad8362 0x2bbe2968aee979b) (w 0xdfa5f7c5731401 0x25ca633ca0b03f6 0x13da39bc0090e6e 0x2eb400c44f78372)) (q (w 0xadc17b831c8033 0x7440eb85bf02d6 0x84410781830312 0x18ea5d6c62b0c06) (w 0x1612637c08300fe 0xc14180813512a2 0x25461288584826b 0x5240918c6f0299))) (q (q (w 0x2bac4a8832c98fb 0xc9409d49519422 0x31bc0638a55014a 0x37a052c951028a) (w 0x13cc224803d080e 0x177432c826d09ea 0x16cc2e689d7106e 0x25bc235880104f2)) (q (w 0x1e2409a880514b2 0x5407d8025147e 0x26743e687db0c76 0xad4052814b1652) (w 0x175c63e80e712a2 0x30ac2f38a110b9e 0x1c2418787ed02b2 0x12aa012c09d0252)))))) (q (q (q (q (q (w 0xc045e3403d8932 0x10d40818c11169a 0x26740a680d70822 0x204404c83e7085e) (w 0x20c42c240a59156 0x30fa063c8ab18a6 0x18ea052c381014a 0x23404983b711ae)) (q (w 0x294594897d08da 0x20442998025018e 0x18ea052c7ed007a 0x48c09281451476) (w 0x25f423683b7052e 0x1fb401e88111652 0xcc55187f6818f 0x24e401488370062))) (q (q (w 0x2bcc16281230c76 0x10d40548a070f12 0x265461f847b0b66 0x14cc2308709100a) (w 0xe043f6881107b6 0x2943b88231007a 0xce06380250dce 0xa5c09180e510f9)) (q (w 0x314c4c88477076e 0xcc3f6803d1022 0x10d41848c108067 0x1fb444c8a71132a) (w 0xcc400876b070a 0x94c3964025804a 0x9624c80248067 0x94052c4990951)))) (q (q (q (w 0x2c1c08d8484804b 0x198c225844906a2 0x1e2407785cd0cb2 0x2a41b787cd0fb6) (w 0x1184244888d1816 0x1fb425684ab1596 0x1c9c38487550fd6 0x14941d540c7804a)) (q (w 0x105c0328397091a 0x19342dc85eb066e 0x1a9c3548351018a 0xa042b7844b0892) (w 0x20b432c84f509e6 0x27642e68437106e 0x1f343c482c501de 0x11dc23688050152))) (q (q (w 0x108c24884a908c2 0x1fb406383db1696 0x1b9c3aa87ad0fd6 0x1c24012872702a2) (w 0xb1c40240658f7a 0x23da062c7ed0b66 0x24143fb884315e2 0x20140548789058a)) (q (w 0x118429987090fda 0x26740a689e31262 0x2241f88c3715d2 0x1b9c3f680c500ca) (w 0x1c24012872702a2 0x16140fe802280cb 0x296445c84ad0066 0x200412b84011266))))) (q (q (q (q (w 0x1c9c0a886e700ca 0x1892012c709004a 0x18ac2d84033801a 0x8640e789fe80cb) (w 0x32c089863b0062 0x1b9c0438bbd1842 0xc64111870902ae 0x316012879d062a)) (q (w 0x1004499872d0da1 0x3143b8822f1002 0x55c37387ed0446 0x1e7438481530e4e) (w 0x147c2d640c5804a 0x1a5418e854105ea 0x201421b82cf0c46 0x2d2c21989910b6e))) (q (q (w 0x12ac254880107b6 0x285c3f684991266 0x54c39381570dce 0x314012879d0e12) (w 0x3140348902818b 0x30e424d84a50712 0x55c37381530e4e 0x1fb4012879d0e12)) (q (w 0x1a4092813c818f 0x12ac5a58435018a 0x1b9c3938c39018e 0x1e74384815702a6) (w 0x2752012c7ed004a 0x231c243406983b2 0x22a429b40c58c86 0x67c27340c7821a)))) (q (q (q (w 0x40e0bf8bd081bf 0x2af209ac40f11b5 0x103c243413b8cb2 0x5662598a2a828b) (w 0x118a10cc4b71519 0x844231428186ba 0x3c0058bc48633 0x76c4e0848686a3)) (q (w 0x12cc32188c70d06 0x31e45fd4397872a 0x220a1d5c3ef12b2 0xf4402d863f0b6e) (w 0x1174067883f07ae 0x225c58f842f08ae 0x2c7c21784a706b2 0x221a02dc3ab112e))) (q (q (w 0x16e02d83598686 0x85c59c43ab88e6 0x2bbc2bb85ac8823 0x13fc208825902f2) (w 0x210c29585510a9a 0x1d3c446834506c2 0xfbc236847118f2 0x16e02d83ab112e)) (q (w 0x223452f895718b1 0x225c4ac83ef18f2 0x1e742da880484b3 0x25642d082588757) (w 0x16dc0214259912e 0x1640f144179082 0x15cc20b44f383e2 0x8545c281c10b32)))))))) (q (q (q (q (q (q (q (w 0x97413083eb07ce 0xef40f884f307de 0x7cc34541f184b2 0x16b42ca82911366) (w 0xd0c2b98491171e 0xef41f583e7082e 0x16b210ac25907de 0x279a12ec52d03e6)) (q (w 0x1642958505073e 0x13ce1bf85510aa6 0x149640085b70f39 0x1e422b7c59104b1) (w 0x1f622ccc78f081e 0x16642db87cb081e 0x113400e8a348b33 0x20cc32c84d90366))) (q (q (w 0x1a1c35186a50736 0x1fec3fa84b30aba 0x1d443d587e70fb2 0x14d461241b38f96) (w 0x12cc2ae89150d46 0x6cc2db87990f2e 0x14942b785650b32 0xf8c0b2836f016e)) (q (w 0xe7c1a389dd13ce 0x73c2bc805911be 0x13cc25384950912 0x16c12c81f1042a) (w 0x59659f88de80b3 0x129c24a8059163e 0x31e202cc259042a 0x86c23141b387de)))) (q (q (q (w 0xfb4282865e83e3 0x9640d98959111a 0x129c2ce8594842b 0x16dc34d43ed84b2) (w 0x307c10844f3927e 0x62c153860f112a 0x1fd4572846312ba 0x3bc2c8850106fa)) (q (w 0x15d416a87070f0e 0x1f2c1f682b504b2 0x124424a804300b6 0x15be10a84a70b6e) (w 0x196c23186131259 0x16641c7844d1316 0x149454d87f50b9f 0xe34077834706b6))) (q (q (w 0x71c0e487870e0e 0x10c2b7893f05b6 0x16c2db87cb0fb2 0x1254248848904b2) (w 0xfb415a8215094e 0x2a6c2e787968adf 0x3bc1a3835b0a4a 0x71c0e486f5071a)) (q (w 0x1e3c1f682b50912 0x1e54446879100b6 0x254a2e7c215094e 0x2254108859100e6) (w 0x20240c582a70c1e 0x9643cb896308c6 0x1e6c1f682b500b2 0x8542538795111a))))) (q (q (q (q (w 0x1bd40778aa90eea 0x173c27982610aea 0x16c3c782590eea 0x129c2b78795111a) (w 0xb6c34d4059842a 0x9642b7805905aa 0xdf446f405987da 0x167425384950b22)) (q (w 0x1640bd805b911a 0x123a02cc259094e 0xd6420b42598cce 0xef402c83eb07ce) (w 0x11e444b4059842a 0x1ffc2da8798842b 0x2f2c2da869a86b3 0x123e563805887db))) (q (q (w 0x2b02279c40f10fd 0x15be1f781b3091e 0x105e1de83e7082d 0x10c2db87950689) (w 0x10c1a08aca8087 0x225c23b84170b9f 0x16624780590ade 0x105e39285b70e29)) (q (w 0x123e3c885b70fb1 0x15be38385b70de9 0x175e3c785b70f95 0x1e3a2eec3f100b1) (w 0x11dc2e745e7919a 0x173e44b85dd042a 0x173c2538b1f00b5 0x16202dc5dd112e)))) (q (q (q (w 0x24cc02c45cf986e 0x13c455b460f80b6 0x6cc2e78ac70c1e 0x16602c85dd00b6) (w 0x14dc28f8a4d0cad 0x16e259834f146e 0x6ce0c5826f0d3d 0x6041e1867709a9)) (q (w 0x14de10e821b00e6 0x192426a8b9b0785 0x2f44342868912fe 0x26441ac45cf8966) (w 0x173e1ca85ce8bbb 0x183e02c899110a1 0x12cc2e781cf0a6d 0x36c1d54537872a))) (q (q (w 0x16d44c887f88757 0x264443845cf8f2e 0xf6c2ee83ab0a6e 0x14de1fa8ba70c1e) (w 0x1c2c312c26f10fd 0x18ee2da85a30f16 0x1dd437a84a10c49 0xd1c2738baf0c76)) (q (w 0x25f401f840f16a6 0x173c27d8871072a 0x14dc25b85dd0756 0x2e9c2a784e90c1e) (w 0x14de1fa83db08c2 0x2a345a9834f0b9d 0xeac25b840f072a 0x25f42ee803f10e2)))))) (q (q (q (q (q (w 0x16442883ed02fa 0x18961fa83db08c2 0x30641ca840f1751 0x30145808c01145a) (w 0x11dc5ab803f0c96 0x91431280db08e6 0x16429b854b047e 0x14de25283db08c2)) (q (w 0xfd429b84c91321 0x151402c82188c4b 0xfd429b84c912fa 0xeac51b85e68433) (w 0x25f443882190b9e 0x147c30785dd0c4a 0xfd423085370992 0x8b45b283c28433))) (q (q (w 0x14de2da86e9185a 0x1d8c1e188790425 0x139c0c081d90a6e 0x2d4c1a3834f0b9e) (w 0x21c41ca85e7081e 0x11dc30785dd096e 0x118402c834308da 0x118c20083f507b6)) (q (w 0x316a29bc3ab0432 0x14dc4ba45dd82ee 0x86620082190bba 0x14de37a80ef0ee9) (w 0xbc22eec21913c5 0x1282307c1ef03d6 0xe1c54644a18b46 0x12aa312c34512fa)))) (q (q (q (w 0x164312863b892a 0x189610c8c790bba 0x11c42e7805b0bcd 0x21c4312874f0672) (w 0x118463c8359096e 0x21441d585dd0432 0x5ec1f6405b80b2 0xfea1acc17d02ee)) (q (w 0x31e456543ed84de 0x21a202dc21900b6 0x1fd43c38b030b1e 0xf6c53f83c28433) (w 0x11dc02184950956 0x44c02d8215112e 0x163e2db87f487f7 0x21cc46383fb090d))) (q (q (w 0x118422486570ca6 0x175c1ca8525081e 0xfee02d889708e6 0x1d4a2c7c58f0f2d) (w 0x2a3224ec74b093a 0x163c2db853718e6 0x39c077849d0432 0x16429284b707f6)) (q (w 0x15bc23985d708c2 0x8661ca805b112e 0x1a721fdcb4b0955 0xfec10c846303b2) (w 0x8540218341092a 0x127602d889708ee 0xfec4af8a051385 0x8540218341092a))))) (q (q (q (q (w 0x1e402d889708ee 0x12742db86e51426 0x10c24a834107f6 0x118c1ca821508ee) (w 0x123c02d88970432 0x16dc3dd404380b6 0x1fea10ac0590f1a 0x16c10a80430b6e)) (q (w 0x16c10a80430f32 0x223424889b08087 0x12a444b87950086 0xe5c357405b8086) (w 0x1b5c1f0858f0f32 0x175c292840f0f36 0x22ea02dc79100b6 0x225c021888d0a02))) (q (q (w 0x10c02d84a90f2a 0x8664148a9680b7 0x16e021879500b6 0x103c1e086b50901) (w 0x10c2544397869e 0x173e25187fa893b 0xd3c2c7850114b5 0x1fa44468897068e)) (q (w 0x175c24e805b0b6e 0x3b607689bc8bbb 0x12042268465017a 0x166455e856f0ac2) (w 0x10c2c885250aca 0xdbc24487e70ea2 0x16c2db87e9111a 0x225c2eb849d091e)))) (q (q (q (w 0x119408b80ec817b 0x2af41cb8483089a 0x12243f387510b32 0x16dc3f4888d06de) (w 0x126420b848f00b6 0x15bc29285d7093a 0x195405e85010b1e 0x190c32288c703b6)) (q (w 0x223444b85dd0b9e 0x16dc3f4849d091e 0x5643fd40bd80b6 0x122402d85b709d2) (w 0x163c292849d091e 0x175c29285991176 0x45e24e8043112e 0x21a41e3807908c5))) (q (q (w 0x3bc330878710e6 0x12dc1ca8a9b0902 0x166408b85010ff6 0x123c24488970a4a) (w 0x10c10c86e50bae 0x1fa424e888d0ade 0x10208bc05b0b6e 0xe3427281c7004e)) (q (w 0xd3c2c785010b2e 0x2f41ed8117068e 0x223444b80430432 0x16c2db87e9093a) (w 0x223424889b10bae 0x16c2db87e9093a 0xf22013c043112e 0x276c2c840418b4e))))))) (q (q (q (q (q (q (w 0x2d5205eca0100b7 0x2c7c05e85730b3a 0x2a5a08bc04300b2 0x71e1ac815990ee) (w 0x1021acc0270086 0x232c4ba8b550b16 0x15cc2ba8043163e 0x10602188cb145e)) (q (w 0x103c1ac8117007d 0x9c1d58405004e 0x134c33b810c822f 0x28b40f984b3102e) (w 0x152c3e087d7069e 0x1f5414985ad09d2 0x27442c889b3017a 0x15cc5f7843b07b6))) (q (q (w 0x232c58f8b55094e 0x223428288ba8527 0x2c7c10c86dd0526 0x21c406d804300b2) (w 0x45e0138405022e 0xa4e2b98b5b0835 0x2d521acc4c91819 0x9c26483590cbe)) (q (w 0x9c1ac86090086 0x132c5aa43598086 0x9c2ce86090b22 0xe3602185910086) (w 0xe5e50584cb12e9 0x10ea1d5c58b1195 0x38e1b580e30842 0x1abc08688170db9)))) (q (q (q (w 0xd3c269867b0c92 0x314592436b8966 0x1f5408d8817072a 0x3161b587210dc2) (w 0x195424380ed0899 0x190c3228469118e 0xd3c40b810d018e 0x1fcc37187050236)) (q (w 0x1f8c3a687230fae 0x2dc475803f018a 0x104186825d01c6 0xf6c2a584230522) (w 0x22342538b550b5a 0x29402c85950432 0x13ec28284c709d2 0x36c1ac838d0756))) (q (q (w 0x71c0218027022e 0x27e2013c0270086 0x2fbc1cb4041896e 0xf6c1e140c59402) (w 0x36e4488462818f 0x1643da804302b1 0x312013c027042a 0x15d40208c050a5a)) (q (w 0x2a2c3a340439402 0x44007800b0a56 0x24bc6338a0b17b2 0x10426585750086) (w 0x29ba005ca0117de 0x103c2414043886e 0x316207844c80b3 0x31d2032c065063d))))) (q (q (q (q (w 0x3ec54140e38996 0x55c3a240ed8012 0x71e07f845a822f 0x856202840f0f62) (w 0x1c5c0a984371215 0x141415a8b690df2 0x301429685910b2a 0x1b1212ec50715b2)) (q (w 0x27aa1acc55f0d42 0x1ee43d984b3042a 0x9c12e85650f7a 0x2c43687b70f1a) (w 0x101405e87b0842b 0x157c2b189430aca 0x9bc25986c50d42 0x1edc3dc87b30f7a))) (q (q (w 0x2c43682150ef2 0x10dc34a400b804e 0xde426e40bd8a86 0x23d42bf421593fa) (w 0x10a12ec6c70086 0x1f241e1436b845e 0xe5e59186c2871b 0x1b1a1d5c0270d7d)) (q (w 0x69c36343c990e6 0x1cfc2d9881a834f 0xa5a20bc7cf0152 0xc2438c441b96f2) (w 0x70c36d86fb02a2 0xb5c16984168843 0x1084195832904f6 0x70c36d862700ce)))) (q (q (q (w 0xb4e311884e8387 0x165a20bc4ff0aa5 0x1b1a170c59105c2 0x2ae410d44219246) (w 0x184c2d8443b843a 0x2552247c18b0546 0x1276446849109fa 0x20b214fc29f09f1)) (q (w 0x23e451344f9858a 0xe540d344fd8976 0x14964738aa6834f 0xf422b7c395090d) (w 0x27d43cb43d1875e 0x188c35889c48aff 0xca40e0894e8b1f 0xbec4ff45998656))) (q (q (w 0x8e435f459d8236 0x55417d83aa8b4f 0xfcc2e643ab861e 0x2c322ebc34f0b9f) (w 0xdec27845dd8126 0x18261ea83d70bcf 0x12ac25687e91815 0x189e4cf80268c4b)) (q (w 0x1fd2322c7e91595 0x1eec4e384dd0966 0x1fec0b78a13096e 0xe1c1bd84890ede) (w 0x12b43f484ab111a 0x1f643e58801081e 0xfb2325cc3317a6 0x3bc40083ed881e)))))) (q (q (q (q (q (w 0x1c1c3258787058a 0x11843ec86451006 0xf6c31287cb095a 0x2cc446e4625804e) (w 0x1086210851c8c8b 0x2752325c9e50b61 0x8bc106465384de 0x1b3416286e8841b)) (q (w 0x112c2e48ad28caf 0xaf438445c981de 0x197e07787088cb7 0x12aa330c65b0085) (w 0x1612063c873018e 0xcac19481c1052a 0x19de11f86ba8ccf 0x16c21acc4b306b1))) (q (q (w 0x8043d8467b95fa 0x1ecc3de87b90f6e 0x126c50b80948d0b 0x3161a780c4812b) (w 0x1a1e217876114e5 0x1f6c031c0630fad 0x1a2e01385cc8d13 0x103c34443f387e6)) (q (w 0x2a443d945618ac2 0x1a7623b88d28d13 0xf1234fc249174d 0xddc27b46a387c2) (w 0x91e123832c86ef 0x22bc1bf843312e9 0x112a27bcba71776 0x266c43746a581de)))) (q (q (q (w 0x26442cb46b58132 0x1b46003805e8d77 0x17e02e88dd00bd 0x65e2ff819704e5) (w 0xc9c570859f1769 0x9ea36dc0a905b2 0x1cb616c871995c2 0x15d45e347478152)) (q (w 0x23c43a38bb5042e 0x1b6e36d80a905b2 0xeb61ec83ad07ad 0x6ec5ef81f704f5) (w 0xc405482d911e2 0x1d1e05482d9065a 0x5d405482d91489 0x2ba43048c368e97))) (q (q (w 0x23c43a3874b07e2 0xcb23a3c0a905b2 0x1d2e01882d9139e 0x1d2c16c819b1489) (w 0xcb40fb8bde8337 0x2240cd474b96ea 0xb6438c80a90e8e 0x7dc573419b8152)) (q (w 0x15e419681bb0e33 0xabc158827b051a 0x66e0cd80a905b2 0x2dd456f8c3315cd) (w 0xcb40dd8a448e8f 0x2dd414687188e9b 0xb642bc827b065a 0x9ec3a68ae0851b))))) (q (q (q (q (w 0x1c6605486db05b2 0x12243d987c50269 0x11cc4db87bd0f62 0x2b1414c8a0f172e) (w 0xcb45ba81f7180a 0x1b6c0cd871904f6 0x66e05482d911e2 0x23c4619874b04f5)) (q (w 0x167c501429985b2 0xabc01882988db7 0x2f2a018c2d916d6 0x2b7c38cc93f0b66) (w 0xc23a5cb751866 0xc60cd874b051a 0x332146c2d71891 0x5d416b8b770e9a))) (q (q (w 0x302c0b742d78062 0x30cc2bb8c4b094a 0xc1c3a6c32b110e 0x1d3e61987e9127e) (w 0x16cc3f889fb0e99 0xb5c0cd89190e9e 0xb5c0188a448337 0x332018c19b05b2)) (q (w 0x1d3616c819f1866 0x2dfc3a683f917b9 0xb6447882d70062 0x31e444d40318336) (w 0xb5e018819b87de 0x21d446c8c331809 0x1e42018c2d70062 0x1e5c3c7879d0402)))) (q (q (q (w 0xd643ce42d78f32 0xd6601387990f2e 0x284a3a6c2bd0e09 0x12ec005474f845e) (w 0x1d2e3a580268017 0x20e23a9ca2517f9 0x16d411a476b8b6e 0x16d663c894a846b)) (q (w 0x17a3b7c00910b9 0x26422c405f80ae 0xa62d9802888b3 0xa4a3d8c027113d) (w 0xfc455b42938b12 0x1f3e2d989048f93 0x17a215c0270855 0xa64396405f800e))) (q (q (w 0xfe616a83f88533 0x118a07cc0f90e6d 0x263c312472d916a 0x1ba42d986e48c4b) (w 0x121c2ad8bd08e6f 0x123424586328ab7 0xe361c68abe9037 0x52c4ce8055024d)) (q (w 0x95c52c80b10612 0x230a093c74b0802 0xc454e80791866 0x236443a8073024e) (w 0x2ddc45687189063 0x1cdc03c8c3308c6 0x1cc01881271062 0x1fc03847378152))))))))) (q (q (q (q (q (q (q (q (w 0x8c09381390776 0x100443a89330152 0x2d2011c25714b2 0x296401181fd03fe) (w 0x31a011c40104ae 0xbc42aa861b0912 0x1af424f40718236 0x215c1ed85fb118e)) (q (w 0xcac11180b5965a 0xe540ec807105ea 0x28b4495811b1802 0x2a7443a87371866) (w 0x2d2038c03111b2 0x2a7439b8031186a 0x21d40388ac5145a 0x14c21c40c791b2))) (q (q (w 0x524015809b0612 0x31c0898bb30296 0x8c01883bd1802 0x1c45628a9d0406) (w 0x1f52011c8d910ea 0x1f0436e87d911da 0x1ca42d9872480e3 0x88c596893c818f)) (q (w 0xc1c456832b08c6 0x1894619828d0e32 0x8c054874b12ca 0x29aa011c0310e6e) (w 0x2a60ba802305b2 0xab2093c2d90199 0x15e45908ae71732 0x49a09cc02305b2)))) (q (q (q (w 0x1b92093c023172a 0x5e406641ff80f2 0x2ce2146c02305b2 0x5d456183f917e6) (w 0xb641588031077a 0x1b6c09340318046 0x49e01182d914fa 0xfe409c8b7f1745)) (q (w 0x49c01182d90152 0x68c14c8a44824f 0x2a4093802305b2 0xa343a3825a8347) (w 0xb642bc81a316d6 0x4e20d1c0a90046 0x68c5bf819f0062 0x49c01182d90152))) (q (q (w 0xc1c59e81388063 0x49c0188a7d172a 0xc6c01140318046 0x49e1e488ec8153) (w 0x9ea0d1c3c90719 0x93c1298139026e 0x8e01880230152 0xe5c0ed856111c5)) (q (w 0x2b8c0e28aec8063 0x1e6c15f88028153 0x123c37941378f0e 0x91433b41398e06) (w 0x9ee1a78446849f 0x1eea146c0ef0e05 0x20443b2429994a2 0x8c03342d98862))))) (q (q (q (q (w 0xa343c1403f807e 0x1afa146c27b0892 0xbe4564431b92ba 0x2521ddc22503a2) (w 0x259a1fecc6d07fa 0x10e624c80a51342 0x2e2a247c9d30b59 0x158624a855594ea)) (q (w 0x16b2312c17b111a 0x152c286456b8ad6 0x27c429843838706 0x98404a830c8a63) (w 0x162c2d683250522 0x264a04ac1c5098e 0x131c44680950d3a 0x23fa04ac50109f6))) (q (q (w 0x24ec3ff4291800e 0x1ffa280c7990f0a 0x13b43ac87af1726 0x150425f84eb09de) (w 0x5ec5b346778a86 0x1af625484950922 0x5cc35e83830959 0x1b6e52b87cc8d7b)) (q (w 0x1af625486bd1175 0xf1a312c6250951 0xf0a39bc6c710e6 0xd3c5f24747872a) (w 0x1d963ca888c8e97 0x20c624c871f1119 0xc1c19586bd12dd 0x1e7241cc02302f2)))) (q (q (q (w 0xbec3c6483f930e 0x7643dc48418e2e 0x9c33885249087 0x19c611683aa8a4b) (w 0x27fa427c46b0b1d 0xe8419b485183b2 0x1bf415e8790866f 0x21c614a867890bb)) (q (w 0x1bf438486c90e05 0xc7c3b5813690eb 0x248c28b4137804e 0x1e443cc83950d8e) (w 0x8043fa476b804e 0x1f2c40087d90ff6 0x1f043a587d490f3 0x12b23e0c7dd0fae))) (q (q (w 0x134a43ecb5d16de 0x8c38a463d8c7a 0x21fe16282cf0e26 0x103c55d88c913d1) (w 0x226e0a9870a912f 0x7a405c827f1435 0x4cc098831f0642 0x175a05cc5e50c56)) (q (w 0x21fc375413181de 0x7a607888448267 0x9fe1d183a70a2d 0xe8e0dc81b109a9) (w 0xa422f2caf70f09 0x2641108949006a 0x211624d84aa8523 0xe54013884b0e6d)))))) (q (q (q (q (q (w 0x18ba39bc7910f32 0x102c5e8804d06a6 0xf1c13f83710826 0x1d1c38784b3093e) (w 0x1b1c4918873072a 0x257a1a9c5cd0cc6 0x20da205c3f107de 0x30bc4ff44138942)) (q (w 0xb3c3e7462f8c2e 0x143c1c3886c9097 0x2f543e1450b8a16 0x130c25e87d10fd6) (w 0x31ac3b084a88a1f 0xc601886c28ec3 0x1f0e37082010dc5 0x112243fc95d0085))) (q (q (w 0x8e41d5489f8cb2 0x22ae015891e9153 0x1ca204bc007012d 0x72440948b58266) (w 0x3ec33448c989be 0x46c0a248cd81ea 0x234e37e8709072a 0x19aa46bc0890355)) (q (w 0x1d1a46dc1250246 0x1e62471c3e100f2 0x2cea473c6e30472 0x20aa475cb9917b2) (w 0x44247bc19f150a 0x166c1c546418c82 0x291c154459b83e6 0x88c089821b0302)))) (q (q (q (w 0x240e2d886130f16 0x235419688b906cd 0x46c070872886cf 0x2f2c0a587dd1046) (w 0x44c04e823b0482 0x27601188d506ce 0x274070cc210dd1 0x38204ec8d50226)) (q (w 0x1c2a070c8d50226 0x88c1b3c6bf02ae 0xb40468c4e9047 0xd9c10d821d1206) (w 0x9c3cf80e11046 0x44c46a81cf013a 0x19ea04ec2e905d6 0xdd412c40e18c6a))) (q (q (w 0x127c2438543084a 0x192433188f50946 0xea41ca85cd0d8e 0x198c24f86c711ea) (w 0x1b45c1421d8b9a 0x285c5a584390286 0x872036c4990956 0x100c11c83b71432)) (q (w 0x1fac3d6806d0dce 0x4a41de87db0fda 0x26843ce80271002 0x50e24c84ab07b6) (w 0x8e437383fd1799 0x50c17a8321063e 0x1e7401288010fda 0x50e01385b10c56))))) (q (q (q (q (w 0xca414a858d0aed 0x12a41848a551896 0x20120a1c4990286 0x8763f685b30eda) (w 0xcb42c281c904ed 0x199c62541c99172 0xc2452a83850932 0x95c31a80b484b3)) (q (w 0x23640e487bd0446 0x964393811b0336 0x2d63b887fd0fb6 0x2d1429782510c69) (w 0x46c16f8867043a 0xc0c18387270b0a 0x1f6c3fe82f50612 0x20042d988050ee2))) (q (q (w 0x88c59641c9816a 0x2b7c3de863517c2 0xb742c2821d0656 0x1ff40e4832905be) (w 0x2d440085b3100a 0x317a05ac7db0ee2 0x3742df860f0cde 0x52c08989d504da)) (q (w 0x6240c1807300ea 0x1d542be877b041e 0x8c3c487eb0f5a 0x16c42e5860303b2) (w 0x84a03ac6c71246 0x47c06e818900ee 0xcac17a839d10a2 0x1d4111822b044e)))) (q (q (q (w 0x8c3c487eb0f5a 0x1d62d8860303b2 0x214408d83090e4d 0x5ba03bc32b05ea) (w 0x262208fc3f11632 0x69c5e8807b0c1e 0xca416e811f0f7a 0x2754428826d05ea)) (q (w 0x1fdc03982790eae 0x16140c081890306 0x9342be877b041e 0x1b9c03b822304a2) (w 0x1f6c011878900ea 0x172c30184b703b2 0x1d636389230b62 0x275c03bc2f51451))) (q (q (w 0x83c1088c2f0c5e 0xa9a08fc5b10c06 0xcb417a82b50c5e 0x184c08f82230656) (w 0x1d43fe411f8b62 0x30203ac0b50ee2 0xbe43ce40b58622 0x1dc411286bf00ea)) (q (w 0x5be03a80270f3a 0x72611482cb0085 0x2ab449985e710d9 0x12aa10ec4010f92) (w 0x8a6111822596f6 0xff4472422b8802 0x76406080b501c2 0x16c42e587ed0fd6))))))) (q (q (q (q (q (q (w 0xaf40b780270392 0x1dc43fe82cf100a 0x1d43ce8709004a 0x1b9c1158800816b) (w 0x2d447d836b0086 0x18ac3ce8025077a 0x1d401387710b62 0x1b9c10e8800816b)) (q (w 0x943f688fb06d6 0x9c2d8862b0f3a 0x1db2060c77100ea 0x30416788050fda) (w 0x1e7438480b50f7a 0xe9c293407580ea 0x306190879c816b 0x1d1a070c65b0f11))) (q (q (w 0x26403a416f80e6 0x87616282a68393 0x30611182490181 0x12b2115c46b0d49) (w 0x30403a42578c12 0x9665478bcc8183 0x161432d85470f12 0x9243ce8245047e)) (q (w 0x14145f6426d80ea 0x1c2416788050aea 0x9b412c82e98fda 0x2394021865b0f12) (w 0x8fc122879d0b0a 0xbd403a82230492 0x20142c480a484b3 0x1f32136c709059e)))) (q (q (q (w 0x2c3fb89db0d5e 0x13ec07185890526 0x1f6c1368583100a 0xf6c3fe85ad0aca) (w 0x29842a884e90936 0x173432487ed0a9e 0xf52071c6c50d66 0x69c3de81c907de)) (q (w 0xe3c3fe851f0fb6 0x38c28f87fd0a36 0x27fc17a825911ca 0x5fa071c6c71246) (w 0x146460a81a9099a 0x1d428f852d03ea 0x12742d641a78ffa 0x1a9c2f881a711de))) (q (q (w 0x13a42c184290aca 0x1b1435987ed04ee 0x201401186c71246 0x230444882b50976) (w 0x964071879d00ea 0x27fc4ea82f504fa 0x69e0b981be81c7 0x1d412488b90b09)) (q (w 0x6a447c8b7e8353 0x12ec1248277034e 0x1d407180270046 0x2fc41fc8bcc81c7) (w 0x98c15a865b0f12 0x1d42c289d50086 0x1e74013822301c6 0x1ef41f388448353))))) (q (q (q (q (w 0x15dc0a1899108f2 0x239424c84a90b5a 0x38c3f687fd10c2 0x5e43ce80270446) (w 0x6a60d481fb03ee 0x70402180a101c1 0x1d4013879d0352 0xc0c62540e18446)) (q (w 0x1d4120823b0b0a 0xc0c33341a981c2 0x1d4120823b0b0a 0xfac4c541bf81c2) (w 0x121424f838f0f7a 0x20142d985cd0cc6 0x1224446832905ba 0x1fb40df81a90fb6))) (q (q (w 0x90411d85850606 0x20043fe80e100ea 0x2f042a140e181c6 0xfc434386e70472) (w 0x1fb403640e387b6 0x8e437388e50a66 0x6a617a85b70086 0x6fe63384fb0429)) (q (w 0x23fa0e4c28b1161 0xf5a0fdc3d900c2 0x22ba12cc21f09b6 0xad44c3880508e6) (w 0x924013879d0086 0x88c3e6802500ea 0x1af425c809484db 0x2c2c208847307ae)))) (q (q (q (w 0x9f625b8361114a 0x29dc29880950a21 0x11cc56840958c4a 0x2fcc0a64095812a) (w 0xd7c10b888d0952 0x2a404a84dd09be 0x1c9c08d80e1039e 0x1f6c13e87bd0286)) (q (w 0x1fb413684b70ffa 0x3863e68075004a 0x21cc2518bbd17c1 0x2fcc40285b30d8e) (w 0xd7c44684a908e6 0x229426e87bd068e 0x1f343ed84b70fda 0x9b603a87fd1002))) (q (q (w 0x2a5a13ec47316b9 0x69c13e87ed14ee 0x1f34136807501c2 0x9b424e889884db) (w 0x38607087cd0fda 0x16c4309865f054d 0xc3c01380e10302 0x264415426d8cb6)) (q (w 0x1d4136821f0126 0x9b625b80e1087a 0x1e240cf885511ed 0x38421e807504da) (w 0x176c195426d896e 0x9f603a826d0f3a 0x9f40cc88ad0b09 0x9b43ce80751172)))))) (q (q (q (q (q (w 0x8ec46285848333 0x9b603a81990482 0x2584270427d856a 0x173c2d883470c26) (w 0x21f4077846b0b66 0x9b416e8709100a 0x1e24400858504fa 0x8c12482410476)) (q (w 0x66425b80e100ea 0xd9402f886e84db 0xad432d878911ee 0x12dc070843d00ea) (w 0x94021826d0f3a 0x1e7401381990446 0x9c330405f84da 0x16b2070c025061e))) (q (q (w 0x1614181888d0cce 0x3843ce82410476 0x1d43f682230972 0x22b444885848333) (w 0x9b603a832d1172 0x9b2098c1310f79 0x3bc55841998332 0x22643e687db0e12)) (q (w 0x118402f87ed07de 0x2f04209426d8952 0x9c02f8477100a 0x8e4070427d88c2) (w 0x200413e8b4b0dce 0x1fb444684a904da 0x173432c879d053a 0x2232070c199004e)))) (q (q (q (w 0x38607084ab0fda 0x1fdc3ed86af0db5 0xcec3fe819980be 0xe041ed85cd0c92) (w 0x3841f587bd06f2 0x1f34572813084db 0x12b45c5846106f6 0x1c2402f87f700ea)) (q (w 0x38413687ed0672 0x200412488f28263 0x12b456588050b66 0x9b601380750fda) (w 0x66432188c71791 0x122424c87270fb6 0xe041bc87bd1342 0x4c413683db07d6))) (q (q (w 0x3863fe80e10676 0x2392098c2c50f9d 0x10c2c282f505d2 0x88c122823f0182) (w 0x1e7401285510a9a 0x1d41f784370c46 0x3843c48023004e 0x25644be803a8183)) (q (w 0xfbc2d088df012e 0x163c384403b8a56 0x8c3ce802508c2 0x302136c0e10f12) (w 0x1d402f87ed0076 0x1c2201dc0e10f12 0x2644060c8051096 0x1e7402f87f70fda))))) (q (q (q (q (w 0x118407087890046 0x1fdc060879c84fb 0x129c230802300be 0x3843c4803b1002) (w 0x2c4c33e84588183 0x9f419c80c113da 0x3843c48075094e 0x1d602f803b1002)) (q (w 0x11d446f83e31175 0x145424240c19626 0xd1c4fa811b0b3a 0x198c3ce87fd11be) (w 0x1fdc362897f0b9a 0x1c9c2448023004e 0x9f406088050fb6 0x125424c803b1002))) (q (q (w 0x1e2403a87ed111a 0xbba03ac05f01c2 0x239408d859d0172 0x172c3ce80250fd6) (w 0x1e2401180270b62 0x1d205cc72701c2 0x200421b869501c6 0x9c02f87ed0076)) (q (w 0x3843c480230f3a 0x1afc0a188e48077 0x9c3fe879d004a 0x1ef407087890046) (w 0x29ca03ac5330076 0x8e43738b4b08ee 0x1e7402f87ed00ea 0x14cc07087890046)))) (q (q (q (w 0x3060d4806480eb 0x1d44028709059e 0x8c013879d004a 0x288203ac0e10f12) (w 0x128c3e6834712fa 0x20041fa87db0d5e 0x1ff42e6864900ea 0x1e2401180270fda)) (q (w 0x1fdc01d87bd01c2 0x30203ac3db00be 0x8c3ce8027004a 0x20fa012c0e10f12) (w 0x30607087890046 0x11cc3e686af0fb5 0x17c3fb803b0f7a 0xdf40cc405f8ffa))) (q (q (w 0x17c2538597111a 0x304402869d0ffa 0x1d43f68025056a 0x8c01385cd0c92) (w 0xec3de80e10f12 0x122424c80b8804b 0x17c05cc4a70fb6 0x9c2e6864900ea)) (q (w 0x17e07087890046 0x30619c852b0b69 0x17c402826d0171 0x10dc03a80251002) (w 0x3843c48023004e 0x17e03a84ac804b 0x9f419f849507f5 0x9401d87ed17c2)))))))) (q (q (q (q (q (q (w 0x9b4402402580be 0x8c013843700ea 0x200402f80e10f12 0x1d43f68acb004a) (w 0xee04c878c804b 0x1e643c686b7078d 0x8c3af80df068e 0x9c36388730132)) (q (w 0x8c3af84b700e6 0x67c5f98b6c80bf 0x11845b6407581be 0x1d458c878f0b9e) (w 0x12dc06f8347004e 0x39c011875f033e 0xf54302882a80eb 0x2a0c03a88130a96))) (q (q (w 0x1c006805d00c2 0x17c10f8921129e 0x21a40cf879507fe 0x17e011875f096e) (w 0x237203ac0230cb9 0x8c3af805f011a 0x2e407a81708173 0x86c409823f0d36)) (q (w 0x12dc32280a9033e 0x2e6011875f00be 0x1b5c070c6410d45 0x220c04880810f1a) (w 0x2e42bc886b01ea 0x13a42668027053a 0x191406f834710d2 0x88c46e8073096e)))) (q (q (q (w 0x1d7c0cf805f0436 0x38401d40818046 0x93c11e879b0dae 0x2c0c458828b0d36) (w 0x2a403982230102 0xd1c02f88dd0436 0x12dc43480df09d2 0x1d7c0cf8795004e)) (q (w 0x11ac1f9403b8046 0x20608d871480bf 0x158a048c95f10ad 0x16e4318826b081a) (w 0x14a423e868d0d1e 0x6c0f681b70a72 0x84c2be83750096 0x20cc2d886031612))) (q (q (w 0xe9436181db0d8e 0x27d200dc4b30842 0x16cc36388330d32 0x11b438086f9085e) (w 0xfa2025c4730e16 0x8140f840a98e02 0x6041b886770446 0x27d428b81cf03d6)) (q (w 0x248c31e842109aa 0x159c1c786951066 0x12c21b86c70ad2 0x1c1c2d984eb104e) (w 0x1c0c01284b30152 0x11c4230843d0dfe 0x25f41d084730e16 0x12e38287010df2))))) (q (q (q (q (w 0x11cc25b88991615 0x10bc0258889075e 0x1c044be86f908da 0xd1c43984a28097) (w 0x16cc1f0883d0d8e 0x226438340a98a66 0x26dc36684b70152 0x1c14239870b12fa)) (q (w 0x1c0444686fd0096 0x12dc05440b988e2 0x170c29189e08153 0x248c4fa834b0c72) (w 0x25fc14283a30ace 0x1b1441b88270d8e 0x16cc27580250966 0x1bfc37b86ed0e0e))) (q (q (w 0x1c044be83a108c2 0x2e4381804b0e0a 0x302025c4730e16 0x2e4025846d12ea) (w 0x12e239870112fa 0xf2425140c18952 0x12c380815881bf 0xbec4f9802481c7)) (q (w 0x52c08981250dd6 0x306c37a80270de6 0x8441dc86a28287 0x2f444a887309d2) (w 0x1bcc16887030d8e 0x1bc44ae83e11302 0x23402b86cd0df2 0x50c039807f011e)))) (q (q (q (w 0x1bd401380e30e0e 0x23458b8148811b 0x6665be86ee8287 0x6a60468b170299) (w 0x50c0d485af0331 0x236025808d162e 0x50e1d98a750805 0x3040a188291119)) (q (w 0x306071804b0e02 0x3040258701110d 0x30f4060c04b095a 0xe1c54c870681c7) (w 0x251c43a40e381c6 0x38c25d8991004e 0x1be406086fb0e02 0xbb2071c4610e0e))) (q (q (w 0x184c2e58b270b52 0x8c483419984de 0x1c1c07787868353 0x1bf423587dc83d7) (w 0x7c6225844d081e 0x93e3fd84bb004d 0x9ae0ac8c0b1131 0x9ac03380ef07d9)) (q (w 0xb143f2815908c2 0x1f5c01380230f0a 0x93c46a8705004a 0x243a127c7fb0406) (w 0x9b63b984e508e6 0x9c59380a30551 0x18042ea887b04de 0x1fcc5d2818b0bfa)))))) (q (q (q (q (q (w 0x1b8c03c802504da 0x300412881bb038a 0xcb431383290606 0x1ee4011878510ce) (w 0x1f9456583db0eda 0x6ee0138533127a 0xcac60184a50ad5 0x2e1c1838adf1072)) (q (w 0x80c38281bb05be 0x24f43f28acb004e 0x6ee0ec824f0a66 0x52c578802b0135) (w 0x3102015c0230292 0x8c0158a23189a 0x93e1c38c448057 0x8c3c385b30f15))) (q (q (w 0x20744b4426d804e 0xa2e4cc827d8bda 0x2c9a149c32b004d 0x225443d85ed13be) (w 0x9bc176861b0c32 0x2a02174c18b004e 0xe1c13b42eb896e 0x31e4013888d02b2)) (q (w 0x9da19dc8cf0643 0x9a1afc027098e 0xc242d6436584ee 0x29c421985450056) (w 0x24cc13581590956 0xcec101835f004e 0xbb219dc19b06ca 0xd961378b09123a)))) (q (q (q (w 0x9c13b854b0655 0xd9c255832106cf 0x24cc44c802a8643 0x9c1de820306be) (w 0x9c19083090b4a 0x159414543218676 0x14d433f81b3056a 0x1a0c28e85190662)) (q (w 0x12cc13e85fb097e 0x137a0d9c5790bda 0x25ec179427d8e22 0xa2e440868303b6) (w 0x15ac0bd8acf0d79 0x96e0e08c0304b6 0x80c190833b8652 0x254415435f804e))) (q (q (w 0x9f451f8b990eda 0xb740d98c1911a2 0xd7c12682510652 0x8c1118025096e) (w 0xc840dd8203004e 0xa4a04ac0270656 0x2644414824d8676 0x1f941018495111a)) (q (w 0x94604a80270642 0xa4c19480c904b5 0x2543f28251004e 0x93204ac3210406) (w 0x8c04a8781058e 0x2561908203004e 0xf6c03c8b2d0ef9 0x8c43b68acb0ef2))))) (q (q (q (w 0x1e143c382c70daa 0x9c19080230f02 0x12a4239802a8193 0x9340a1802a849b) (w 0x1db456580270612 0xae04a83210406 0x940d988d10fc1 0x1f943f486df0462)) (q (w 0xc840dd82030046 0xae01580c9004e 0x62c0d9853b06c9 0xb1c3f287e90fc2) (w 0x25417a83210376 0xb1a04ac02b0192 0x9c011809511a2 0xae012802b0406))) (q (q (w 0x5f40bb817b0e31 0xcb46048984812b 0xaa415a81810316 0xbcc30c887b15a6) (w 0x52c0a6811301ce 0x9bc25b81bb00e6 0xac013826d004a 0x232419640c98642)) (q (w 0x6040c58223130a 0x186c44a8213041e 0x9c25b826d0376 0x32606483210056) (w 0x324179811b12c9 0x9413781bb018e 0x19e4190802b04da 0x326015802702ea))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14499438098204019736582),(5,136905372663886),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,411078048925822023393198867443441444667426),(13,1427404240707645428194422476832271544059478050),(17,1581239),(18,114),(19,1572993),(20,544997684231667760),(21,16711163951),(24,8486078798438089809970),(25,96768768565387),(27,16616688715103144019930474951534026758),(29,127005874454574),(30,1704093),(31,1753174),(32,136904701575337),(33,576496490189815840),(34,6494010598407284031622),(37,14564384792),(44,12765664863547799822362),(45,75264635318065312367788238),(47,7084094707692833284118),(49,13651113095330674720818),(50,576496490458316832),(51,14362787926),(52,576519579531337754),(54,1080989267512238225),(56,827016490278277024780626026510),(58,1116994424695775370),(59,12952510521),(64,864776896469532699),(66,1040428282691068039),(69,113813010899089),(70,14429978648),(72,91282754682830183748460558),(74,136355549847681),(75,113811735830663),(78,136347495260187),(80,101167352111273),(81,673497714993779046120530518030),(82,1769629),(84,41210753670511944265621118922057703441),(85,1085492868750647441),(86,5030631862443092946351995080081464),(89,62871669594184056575180936),(90,269902968788146322503121567778),(92,127008157392920),(94,576522881690370096),(96,1761304),(98,103367400792108542871592982),(99,1117024659453255708),(100,11342454831),(102,101167352152230),(106,116010826260627),(107,10537255051),(109,12416524334),(110,247607957162471252242194317318),(111,4722848418062922276934),(112,316946806048740053836638593038),(113,977395482174029848),(118,12282282119),(124,8486470661088258408595),(129,896375582583990803756034416682),(132,12282085511),(134,12322888959833724805134),(135,119311374639250),(136,111225898279992691517685777),(139,4722659247634904195089),(142,14942272563556993163270),(143,3914821996380410157479472476110862),(147,38689795655747387625971726),(152,4464621029226359218201),(153,85770027606044),(154,4722884447410435317786),(155,6490985163970653630572395663581216),(156,69519949819175549807222808),(157,15827824379233628250182),(161,8855432569109761081488),(162,12765664862997775466522),(172,16175104216),(175,203417369329699),(177,74962256293718157952106630),(178,8523422704278848528588),(179,1040432681274704047),(180,124804368777350),(181,14905419600110310195234),(182,92918531571846),(183,12323069114814674108495),(184,99515601338502),(191,194621209362531),(195,13208413748962376736809),(198,2089335797133173826439968242941962),(200,10846928735012546469894),(201,10847144907794660253702),(202,10847144907794660253719),(203,8412539555311223431340),(204,130872714015390714659536951),(205,1974479),(209,8486466114600764563470),(210,69823804979453883109982342),(211,128104917229737),(212,9150666030585996492944),(213,8523422700980246069390),(221,8657428523),(223,75264524642109967228846253),(225,14362001441),(227,118761685926071),(228,8523229028602338467990),(229,1414189110893363247),(230,11142189231282564972561),(233,4722830383870988599310),(237,3416435),(240,11678351531),(241,11544125578),(244,1396163716931960851),(245,1080963973643952151),(248,12618689902352678830102),(250,130303940485286),(252,44131105699797613446176793),(253,113812742430862),(255,8855085735304879267855),(256,111829881547431942942285874),(260,3288653839),(262,11142342363015744405542),(266,8560329705974331482318),(268,15302590609),(270,11437526291493953937430),(274,16174940336),(276,16174940209),(277,12618117929805699014681),(282,11806461178465904492561),(291,106115221545105),(295,1085489020795486409),(299,1026942225035681934),(300,70427603770432002836521102),(302,316949224232465717916732882976),(303,1035933475129811008),(309,16175104215),(310,136355549028406),(313,96768768704678),(314,968375087236817043),(315,16175136961),(317,12618036865563303231567),(318,8560329705972183736494),(319,1630361895557537869),(320,828762946549137454),(324,126034796609696959604080660),(325,126034759927901086965710890),(326,103371643899028217363316815),(328,1035941725963935914),(329,12617908353),(331,990908476791406732),(332,8855473096552094556231),(335,59822521210098784730594229708680224808),(353,11437526291494759424041),(355,16711975057),(360,4722830383871055749134),(361,15200626059232449781792),(363,13651626560119993008178),(364,8892375604000712237256),(368,9187523502581048852648),(372,38992100897612494740512810),(373,1044962119358202024),(396,1360182748199043086),(397,72541969292404120854429728),(400,16174293039),(411,14795212040019890470978),(422,465523393786755840861655188370248951742470),(424,8412526041763293757582),(425,174243681686432774924282416076835116040206),(427,12027664488512367419398),(428,1035933475196633138),(430,828762948495360138),(433,125358755668172),(436,123324084731801904668377138),(437,4722875425365424463904),(443,297137347494756763937762803746),(447,1121528813870252208),(449,1049465171041722536),(453,8597218666330316988586),(454,12323460986805389221902),(459,576524531696025650),(462,576519580202450991),(465,1612345298024603689),(469,35737349365777),(470,113813212414094),(477,15975709130773584273453),(480,1504246261309063238),(481,1504246261309063182),(482,1504246261309030414),(483,1504245711217672206),(485,100616455241779),(486,32040297801453765893636102),(487,284754017687187865070553219097),(488,995409880751382726),(507,1121528813669032093),(508,9187559539074045223080),(509,125359091253393),(510,136904499765393),(511,127008761110697),(517,941366134459211823),(522,12470404365078758055954),(523,1085494517749383337),(525,594277717488728187212018090124),(526,121510397894802),(527,8486470661086043586694),(528,576519582752784426),(533,1035933472109625382),(534,85771571175457),(535,125358554357967),(539,3383424),(541,8486322025807343861928),(547,1540279456911474758),(548,1540279456911474710),(549,1540279456911376406),(551,8412692696942356586638),(556,8486466158037849686150),(561,1425454),(563,122408203798455938494070850),(576,1558296054712647754),(577,1558296054712647706),(578,1558296054712582170),(579,1558295504352788506),(583,75264524664624667032158396),(585,116010759012502),(589,125359158263965),(591,12765628834750780792858),(592,136352328237113),(600,188030850195478),(602,1639371844329496620),(603,227),(605,16712081601),(625,1769565),(632,1026942225639629000),(633,284753715345052496971002429465),(635,1121528813870055600),(636,4722911482202137485337),(638,132504104648877),(640,792356585627828932756778647584),(643,1121528812863414441),(644,1228815),(645,1117020816129253544),(646,1080992019110232232),(647,24832032869),(658,927847082193584154),(667,864791189852258327),(676,911181903773496907051444265040),(682,125358755643593),(685,60154584807748857885839356254906302490),(688,125359158386889),(693,1121526064352821433),(695,12765628834200420999194),(696,1675405039931916340),(699,136355885293748),(702,576487143736950822),(703,886434588447054839993682411584),(704,1693423836756484184),(716,1026926830530494635),(717,616566985941785177053134708909),(718,576510784444907549),(721,136351656190009),(723,4722875425365692776465),(725,136903694753973),(728,3539072),(732,14351864145614343323654),(733,8486466158039661658246),(734,14315123789751604543522),(736,15089733908562725388294),(737,15089887040847405711394),(738,132505044336838),(739,9187577558973267247304),(740,34759864332729215900639257),(741,3547451),(742,3506304),(743,576509136654090262),(745,1950141109204549679),(747,4722830402015615115286),(748,8412584591307564245127),(750,14429839495),(751,13651108582381641228307),(752,3186971),(754,1035927977571672118),(756,14499591230488700059682),(757,14794739135668052885538),(758,11142297321521979711530),(759,14499591248083033849922),(760,3187043),(761,11745312907),(762,3186983),(764,11208343687),(767,8412526042313250930856),(769,3547439),(770,118209782169742),(771,3187015),(773,4722884455657577725994),(774,136903694753961),(777,3547447),(778,136352327213111),(779,70372771119130),(783,66526493745207),(784,8892141388229699272872),(786,14497276077),(788,8412710711340395880598),(789,3547457),(790,1228827),(791,316942875637788180050570698778),(793,14942313105852063088706),(795,1035908187906162790),(796,15052993570294320398402),(797,1704141),(799,1080944184179867760),(803,4722848418062922276878),(804,3514703),(805,576490992228941846),(806,3187027),(808,103916131229862),(809,576523977913352218),(810,3449175),(811,1116971876250738704),(812,3514711),(817,3514715),(820,702641815480746012),(821,1116972981198831736),(822,80273610948714),(824,35737282256913),(825,8523364136590689583238),(826,508942496047685664),(828,136352395329693),(833,3416427),(834,13651626560120932646962),(835,9187559539077065351375),(836,846820507706404471017958989846),(837,3506368),(841,911187042852144603715137839207),(843,85767947296801),(845,864790096045736000),(846,16711852216),(847,132506520658095),(848,3449203),(849,12322933991431280402446),(853,13761568335255637671942),(857,3449209),(858,13892968595),(860,1745107),(861,1121523865866567864),(862,136903694622893),(863,576496490458251296),(864,7084382987553988771984),(865,3408000),(866,3440768),(867,3473536),(868,38689869442725882091987023),(869,11806492703664302719005),(872,1035945575932190859),(873,1445718706063073302),(887,80273610948632),(903,4722848418613416312911),(908,9150666023438097121409),(917,12618550336945597931607),(918,113811266027566),(920,819754099772031030),(922,8486326530506415587462),(923,8486466149785069420558),(925,927821796849270862),(926,9150404794861318774800),(927,963869287847886934),(929,80273610948698),(930,4722659247634904252433),(931,12322906976431257542670),(933,886401642377635721902182555727),(934,58278478815287),(935,1080899647985541163),(937,824243954093621272),(941,221199),(942,819733752497750062),(944,1121521665568268445),(945,7600923328665922953231),(946,121509458214976),(947,13892796561),(948,927808048926826553),(949,864750508660351040),(950,16711975119),(951,126456119541907),(957,11142315362309238030383),(978,100059182391339),(984,9150449851748246241302),(992,886440030015614491292758392911),(993,916145147618989501822013947920),(994,113260167282715),(995,1035945570160394329),(996,13893189777),(999,544997684231733304),(1027,13892706350),(1028,864786795631353905),(1029,196819561537603),(1030,1080930438539124793),(1031,196819561537571),(1032,125359158403281),(1033,9150666051479267508390),(1034,9150233644884560453681),(1035,792726998207307791),(1036,64080595611957619311370374),(1037,122407429003680743806222365),(1039,1035913683047817277),(1040,596758433233301074223644999712),(1042,3383599),(1043,544999334170386520),(1044,14497161361),(1045,8523413693231168536710),(1046,576527280542253112),(1047,12685000875),(1048,14832697372),(1049,3481959),(1050,4722884455657577693222),(1051,576527279736946744),(1053,100615380738099),(1054,74962256293719262832951494),(1056,927847086824210493),(1057,113254932537387),(1058,125358285848733),(1059,4722875446807444709393),(1060,1396217599444803639),(1062,1035894441594331193),(1063,1020135437826175645975857856537),(1064,576519580202426394),(1065,1080969474155085885),(1066,113811266068646),(1067,1360145914559586318),(1068,11437526296992653131814),(1069,132506722082992),(1070,105559156531255),(1071,648568379422629904),(1073,1121528814205984944),(1074,13651113095329869389879),(1075,12953518129),(1076,1044962122311065775),(1078,16175005903),(1079,13892968602),(1080,1117027410715811997),(1081,3481935),(1083,16175005897),(1084,13651671604913836523570),(1085,3449143),(1086,136355549880488),(1087,72541969292404120854396960),(1088,3416379),(1089,864771402066083904),(1090,27203930336646697224339496),(1091,15302590671),(1092,1040449725382910154),(1093,136904768463032),(1094,15302631624),(1095,78621121822766),(1096,12416573609),(1097,127008760193063),(1098,3481903),(1099,34760011924706101771345942),(1100,132506453770455),(1101,1116958682647896093),(1102,1080943082922844193),(1103,1932092624492707862),(1104,8117522258919379148940),(1105,49483862171671),(1107,1117025214175502509),(1108,62126769283089),(1109,114363102060679),(1110,12953444525),(1111,1121528813870317752),(1113,13892821131),(1114,136349911293980),(1115,14315123807345938333762),(1116,12953493680),(1118,96217603424395),(1119,113811198787734),(1121,810742502202146832),(1124,9150666051479267647654),(1125,136905372663992),(1126,824244503850336284),(1128,127008962429102),(1129,12765628832001196007448),(1131,8523422700980246069393),(1132,16174817453),(1133,1116979029653635192),(1134,1040432130981970062),(1135,114363102494918),(1136,1035891143059628115),(1137,100949475383917387656323089),(1139,864770300876505137),(1140,13208413754460270542886),(1141,75264524642111064458494120),(1142,100949475365900790123339790),(1144,16711983288),(1146,3481969),(1149,96718788228417968880746513),(1150,96218408771726),(1152,1035927975893524519),(1156,113812742193233),(1158,96718788444595699669467183),(1160,9150634525731381903510),(1161,1360145914492403726),(1163,1116998267818156087),(1164,1117024662808698958),(1165,4464621008333423632416),(1168,96218408665226),(1169,3481963),(1170,13208332681419566997542),(1171,74960116241692341310070841),(1172,136343804387383),(1173,810742502202245148),(1177,16175038609),(1178,1812127759),(1179,13208332681418425950255),(1180,13892763783),(1182,136355549028458),(1184,927808048926761015),(1185,13651108582384393183287),(1186,1666395090623021111),(1188,8486322025257252274310),(1190,1414193508939915290),(1191,1026919682966642856),(1196,132505916866767),(1197,117655865213017),(1199,1080969473349263407),(1202,136355549028442),(1204,108203104088588605979025455),(1205,12282183827),(1206,8855473083357954695207),(1207,1116998823077920948),(1208,8486470663288824971407),(1209,8486470663288824971398),(1210,132506453704913),(1211,105557411618859),(1212,12282282131),(1214,125358889951436),(1215,3449191),(1217,10335953035),(1218,1117024664419311718),(1221,114363102478511),(1222,113812943978638),(1224,136904500256972),(1227,544971292731113504),(1232,1802441),(1233,6774938895399978805198602399047727),(1234,13577312602188029632529),(1235,112712559599764),(1236,125904550895649),(1237,96217066496016),(1238,963886330949066886),(1239,614090803558139188981421162630),(1242,124807523311784),(1243,14765629585),(1244,126454307012635),(1245,16617114724944771795730637837180223498),(1246,2028466290842674116885172300431366),(1247,136347495292971),(1248,916185041101089603360561643547),(1252,1040449725517127830),(1253,1080930438539321431),(1254,96768164479022),(1259,576491542320398358),(1260,4722911466257004249113),(1261,8597218685024632193230),(1269,576524531696156754),(1271,8486331036855090659496),(1273,576523978249003034),(1274,13208413754460270772294),(1275,8486466157489234174016),(1279,70372771053594),(1280,1121530463808970968),(1283,120956816359563),(1284,1040450275608510671),(1286,96718234826095207838384153),(1289,131948911910955),(1290,576496489652813853),(1294,127006881423399),(1295,127000640020519),(1302,98967590600794),(1304,16617195862012337906097615151594356742),(1305,2028466291749552967052931537059858),(1308,12282110087),(1310,136128068501605072126751663321861440331782),(1312,188431),(1313,124526480408516941180502096),(1314,8855306451275415355536),(1315,1261591),(1316,221207),(1317,118209782104209),(1319,1666456664415027250),(1321,10537320595),(1324,132504104698001),(1326,1121523315976626377),(1329,14429692051),(1330,12953518237),(1331,222108463186019),(1332,118207567044679),(1334,127008761258150),(1336,132506453770452),(1338,14430118089),(1340,1666466566462398514),(1341,111226488575804151412940865),(1344,8560329705972183711912),(1345,100616455241874),(1346,15503646855),(1347,136905572950073),(1348,1121521666105204940),(1349,1121523315976560841),(1351,136904768413877),(1352,103371643597287042329468950),(1353,136903627743435),(1354,16616688715104353167133541411229655046),(1359,13892763793),(1360,123616834470152191827386402),(1361,127006881923177),(1362,13624287371),(1363,12766074746088867758106),(1365,1630361895557480459),(1366,114363102445713),(1367,14564352146),(1368,103371644007116257754800150),(1369,9150449852303505703046),(1370,9150666051479267909830),(1373,12618090910408166268950),(1374,12618090910408166268998),(1379,14564319433),(1380,130873009199294453656182826),(1381,16711975120),(1382,4103511361042210280158765329497078970909524002),(1385,1396179110161997846),(1386,819741454247182390),(1387,819690869933482001),(1388,136903694672053),(1389,11806492703664101392409),(1390,122105197422654854925770786),(1391,12953428113),(1393,1044962122311000233),(1394,114363102445743),(1396,14765645969),(1400,117659959222411),(1402,96218677100583),(1404,1396198905330729015),(1405,6715263390865646919705),(1407,111230326070596805665177648),(1408,75264524642109967430238414),(1409,1040432681274695830),(1410,788210208669253766),(1412,13208386729564038815782),(1413,9150666051479267893455),(1414,14429569159),(1415,117269494126181939113377821),(1416,14429577351),(1417,13893034119),(1418,1630427866859126826),(1421,8486326528305781686406),(1422,1445718706331508762),(1423,16711983320),(1424,15369437304),(1426,100953791849970842697588750),(1427,1396179110161997862),(1429,8855486620552029077654),(1431,8486326528305781686415),(1433,927808049665204302),(1434,824243403734728790),(1435,1040432681274458250),(1437,1121528813870399654),(1440,127008962691278),(1441,869298093920968847),(1442,136902151110825),(1443,761945),(1444,1040432123062132782),(1445,125358554357905),(1446,96768768532615),(1447,13577348635934797389872),(1448,1035886192102858791),(1450,1085492869287575764),(1451,1121526065158389941),(1452,1540348726412509251),(1455,131957033476281),(1456,1630362445917470767),(1457,1121523315976298665),(1460,1099008064873668765),(1462,1121515066753458342),(1464,9150242661980829327447),(1465,828762946549137542),(1468,1080981022584717456),(1471,106115221545133),(1472,96768768655499),(1473,1099010264769462444),(1476,8486321995566612815926),(1477,125358755676364),(1478,1040450275608486038),(1480,100617059221639),(1484,1026919682631073959),(1486,11437499296285676986415),(1487,1103483076057677966),(1488,8486470661086043488339),(1489,8486331036855224877224),(1490,11142869348493644128270),(1491,16175112368),(1493,100617193644201),(1494,589390329183402365469957920360253899292686),(1496,12349530247),(1497,12282208403),(1499,11745337483),(1500,2028374673607142817089751238328326),(1501,1121530463808970936),(1502,11745280145),(1503,6789226069126523469958),(1505,1117019159009247337),(1508,12765628834750780792861),(1509,1116991675178483832),(1511,1085494518152093871),(1512,13355924648408021327914),(1515,1026942225639727261),(1517,74962256293718160435437736),(1521,1121502422705234089),(1523,13872496542763753201720),(1524,103367622207080622914215958),(1525,136903225057464),(1527,1121528813870317781),(1528,1040432681274720431),(1530,1040437628540108969),(1531,1040449723772100783),(1532,16711868624),(1535,98967590600728),(1539,75264524642109965081100456),(1541,125359158403287),(1543,106115489980561),(1545,828762948562706598),(1547,1396207701423751223),(1548,1035926881885814886),(1549,14429905038),(1550,14429913271),(1552,11745312913),(1553,896302744545095595916033155121),(1555,932341891634380939),(1556,8523413693231168536719),(1557,10537279627),(1558,9150512881256066572303),(1559,30225580708309479234822183),(1560,963870386285666455),(1565,203543699298603833271004418297796624095009789440016390),(1566,136353804845256),(1567,9150666042132076757136),(1569,12323366350190788861966),(1570,132506722214096),(1571,136905372762333),(1573,134155184079025),(1576,9150292205975515480184),(1578,112443752355270242096021554),(1579,10884029392041627942946),(1582,109412029908202684592807978),(1584,136905372762332),(1585,7342742365850772844723108072390698),(1586,932341339932147846),(1587,1121528813870252205),(1588,136904500183244),(1590,136904500183197),(1592,10470146186),(1595,503637843795665278203456558679590902759458),(1597,12953296953),(1599,16711983319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394490 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ec19582230bd9 0x12cc174828b05ea 0x2a044b2898504de 0x6ec10180270046) (w 0x9425b893d04da 0x324190802b10fa 0xc1c18187188057 0x9a417740c9804e)) (q (w 0x16cc38341b385fa 0x10bc4c541bb8e16 0x118c1c783951232 0x19a126c0950056) (w 0x39c07781490c52 0x1214332861315a6 0x1264063811b049a 0x2e0c6258489092a))) (q (q (w 0x8c19482b5052a 0x1c640dd809504da 0x9449e823b0482 0x118c149824912ca) (w 0x19a04ac0270056 0x31e23084731576 0x2f8c2d580a51255 0x9c0158463012a)) (q (w 0xac45684628377 0x225c418423b804e 0x312c0778a2d0912 0x11cc23c858d00ce) (w 0x2232126c73108c2 0xf3c0338a75163e 0x12b42448a2d0236 0x1cc412681bb0952)))) (q (q (q (w 0xad416e802517fe 0x8c11d82930652 0x254015846317c6 0x20ac1c14095804e) (w 0x2e642ec876d08e6 0x23c425484ab0b26 0x32419285a50b3e 0x118c1248241136a)) (q (w 0x25418183070056 0x13cc03341bb804e 0x28b42308473056a 0x1c041378b1f11e2) (w 0x118c01185ff004a 0x25418183070056 0x222a11dc1bb004e 0x8ec16f8095034e))) (q (q (w 0x9c01584630376 0x118c31080c88477 0x25418183070056 0x69c13b40c9804e) (w 0x324448832c84a3 0x9c01584630476 0x90412840c98376 0x25418183070e62)) (q (w 0xac23180270046 0x6ec5a2826c8377 0x8c06487310482 0xc0c183802b08c6) (w 0x16c4013c027012a 0x1f7204ac6130057 0x32601387ff0c8e 0x5920ddc8151005))))) (q (q (q (q (w 0x11842244165892a 0x906013890c8477 0x2f2128c0270b99 0x2f0c3fd40bd804e) (w 0x9b62bf879a84b7 0x275a13bca330785 0x192a145c02701ce 0x9c329826f0416)) (q (w 0x7fe0ff87ba8527 0x53408980e70525 0xc8a149c0730296 0x9c18e42dd804e) (w 0xba6013858685bf 0x1502183c0270b05 0x9c29e431d804e 0xc8e013853e8643))) (q (q (w 0x150a18fc027063d 0x9c4eb4325804e 0xd7e01389d88677 0x20b21b2c027086d) (w 0x9c3624367804e 0xde601386c286eb 0x1c3a1bec0270d8d 0x9c3644383804e)) (q (w 0xe960138ada870b 0x27aa1d3c0271069 0x9c08843a9804e 0xece0138a148223) (w 0xe721dcc0270c2d 0x9c35f439d804e 0xf26013860a8787 0x16021ecc0270af9)))) (q (q (q (w 0x9c47d43e3804e 0xb4601382d087d3 0x27ca1f5c02713fd 0x9c42343ed804e) (w 0x2b601380ac87e7 0x1d121fac027106d 0x9c0e9440d804e 0x4d6013813483a7)) (q (w 0x10a208c0271599 0x9c5d64043804e 0x45e01381168827 0x1b2a212c0270ca5) (w 0x9c12e4429804e 0x10ce01385d684bb 0x173a210c0270841 0x9c1cb4437804e))) (q (q (w 0x49e0138126872f 0xc6a0d1c0270345 0x9c2ce431b804e 0x113601385a68873) (w 0x4e2032c02700c9 0x9c0344139804e 0x11d601384f880d3 0x214223bc0270a01)) (q (w 0x9c317447d804e 0xdae013836a890b 0xd4a24ec02710fd 0x9c0184353804e) (w 0x47e013811e8063 0x6a070c02701c1 0x9c06f401b804e 0x37e4048318804f)))))) (q (q (q (q (q (w 0x1f643eb81d90419 0x128e17d80648633 0x10920d5c0990355 0x318c3c844a5839e) (w 0xe542ad44b98f2e 0x90c11e800e89ab 0x8f609288bc801f 0x2c9a121c1570ddd)) (q (w 0xcea04ac181012a 0x180c01544db84de 0x7d42a384de89c3 0x13ce22e803e89cb) (w 0x1c8227cc3650c45 0xe5a280c723074e 0x172c13481cb050e 0x71419345058056))) (q (q (w 0x240417a881309be 0x172c3eb84b70396 0x943be826f0056 0x187c19d45118302) (w 0x943ee877d04de 0x10fc22b803e8a2f 0x221416682e908c2 0x18c2b18567080a)) (q (w 0x334156827904c6 0x9425980230f22 0x12b228ec3470fae 0x147415a82e908c2) (w 0xc941b8818107b6 0x148c29089f51612 0x1f5457f84b309d6 0x12dc1118bab17b6)))) (q (q (q (w 0x20cc47a87d90fae 0x1acc1bc81db06fa 0x147601287dd06ea 0xaac5c080750435) (w 0x6045c08bbe80eb 0x59c3ea84eb1612 0x1f5c28e8b4d00ea 0x1f741be88330fb2)) (q (w 0x1d60738517004a 0x12425985df0319 0x98c40980690faa 0x33415682f702ea) (w 0x1e8c25b83bb1592 0x6041bc81db0fa2 0x1e44117820f0632 0x1f6407385170046))) (q (q (w 0x1f5c03a846303b2 0x59e012802b0c06 0x27d41b885671109 0xa40c28be70a42) (w 0x2bfc17c82f70966 0xad446482410faa 0xc64117818102ce 0x8c3c8807508c6)) (q (w 0x1f5c25b80e70a2e 0xac301862b0fb2 0x1acc1be883311ea 0xa601287dd06ea) (w 0x110c2b183cb0a2d 0xd1c22e803f087e 0x12cc3e789f508c2 0x1f5c25b88c90faa))))) (q (q (q (q (w 0x76c1be88330fb2 0xa401287dd06f2 0x13ac5844075856a 0x118c5ed87d502cf) (w 0x1df401187910632 0x1d40c081bd164e 0x1f643eb84b7056a 0x20cc01586130c06)) (q (w 0x1d601287dd06fa 0x67c3c8831908c5 0x2c9a0c2c1810046 0x6143be82ab8c3e) (w 0x1f5c0c081670faa 0xac30986030fb2 0x943ee837d1066 0xac30982aa855b))) (q (q (w 0xab4158877d0fba 0xaae01280750052 0x1184220834709e5 0x12cc3e789f50ac6) (w 0x2a542094371804a 0x1e4405d82f9045e 0x15a428880690396 0x7140d3830708c6)) (q (w 0x204c26f81ad09d2 0x7415083710faa 0x1df428b826f0556 0xa403a82ad0562) (w 0x172c41981db0d66 0xac1be837906ea 0x1e8c01284b70fba 0x1f643eb87d10e82)))) (q (q (q (w 0x39c31680688053 0xbdc195879080eb 0x73c2fb82ed0bd2 0x86c0c981e503e6) (w 0x1d0411181af04e6 0xac2e5826f0fa2 0x118c0c084cd004a 0x21c07086dc83e7)) (q (w 0x44c49a814f111e 0x1f64231834701ce 0x2fc355857081c3 0x157c2b18427050e) (w 0x10941f6851303ba 0x1d40f9832301c2 0x7426f84e709d2 0x12dc59382a50302))) (q (q (w 0x1f643eb87410f46 0x184c13780290af2 0x76c1be88f50056 0x1aaa03ac02506f2) (w 0x3862b18c55017e 0x7ce18e83770645 0x1a9c079864d0829 0x38421380bf050f)) (q (w 0x144c2af856318aa 0x7740ea828303e6 0x23d4137842507da 0xaae1bc81db06fa) (w 0x31540708427050d 0x7cc289855f0ac6 0x28b45bf879081c3 0x7ce15a8279056e))))))) (q (q (q (q (q (q (w 0x9bc0ee81d501c1 0xde40ed837d11ea 0x217205dc2ab0176 0x2ec17682f50652) (w 0x15e43eb87410f46 0x133401585cb04de 0x12dc5b181f3056a 0xc0c51640bb804a)) (q (w 0x2174070cb7f064e 0x12dc5b180bb0446 0x24d403440bb856a 0xa8405d84631226) (w 0xac301826f0fae 0xc9c3c840bb804a 0x1d6c42b8223045e 0x180c03481cb05ea))) (q (q (w 0xa1e01582b50b96 0x1e440e7831105d9 0xad411180e10436 0xbec090842481c3) (w 0xbb417a83290f22 0x315400180010a26 0x17842fa86ad0326 0xc8c29185bd0b86)) (q (w 0xa1c23181f301c2 0x6c426f84e90a06 0xad405d82a90302 0x1d0425b84cd00ea) (w 0x15e43ec87d70fa2 0x172c309826f0052 0x76c1be88f50056 0x69a000c02506f2)))) (q (q (q (w 0x14342318003838a 0x1654274838712d2 0x20cc01487d70b26 0x1f54031856506fa) (w 0xde40ed826f0002 0x111401f4075804a 0x39c2748b2b09a6 0x111422f803e8177)) (q (w 0x3860738405068e 0x105454483370c9d 0x134c27688a3007e 0x224405d859101c2) (w 0xa9448080bf08c6 0x109c03a82b5164e 0x12cc03185630aca 0x20cc0ed80010faa))) (q (q (w 0xac1be83790c26 0x1f4c012829d04de 0x1f643eb87d10f46 0x2a841b440018052) (w 0x1b7203ac2dd074a 0x54c0ab871b07fa 0xad437e80750177 0x1f4c03185650b26)) (q (w 0x1e442bc87d10e82 0x1f5c01284b30046 0x1e443e980ba80c7 0x308c03240758dfa) (w 0x2ee1be892305ba 0x18ca070c02300e9 0x11cc1d0803f0812 0x28b40f2816b0d76))))) (q (q (q (q (w 0xea418c84630142 0x164c06685650302 0x38405d82b50b2e 0x13b4547806304d2) (w 0x1e8c3e984e909de 0xa43ec87d10e82 0x43be80230f22 0xd9431187d70966)) (q (w 0xde40ed802b0c06 0x5d41fc4063804a 0xdac0d78bb88177 0x1d40f283a505ba) (w 0xad416d8a2d0dfa 0x60401080bb019a 0x20cc0318b0909a6 0xd94259837d0c46))) (q (q (w 0x1f443a08025099a 0x1e4401487d90fae 0x86000877d0046 0x118c0fa8b690e35) (w 0x1941b5822305f6 0x137c536858b0086 0x28b415a87910fb2 0x843ea83ff05aa)) (q (w 0x1df40118075096e 0x118a031c0290002 0x6140cf882505a6 0x1f6415a807500c6) (w 0x1df401187910052 0x18e01087d50002 0x43be84e10309 0xfa03ac0210faa)))) (q (q (q (w 0x2db42308453086e 0xac4066834701ce 0x1f54031807509ce 0xa4000877d0042) (w 0x20442d64001896e 0x18e32c82508043 0x12dc2738347157a 0x401f802508c2)) (q (w 0xe1c001850c80eb 0xc413785e48007 0x15942ba80cd0752 0xa32070c025081e) (w 0x11841288659081e 0x2f403989088327 0x2a7c3e141a7974a 0x64c34281a70462))) (q (q (w 0x1a842f2826f10f2 0xd1c015860306ea 0x196422480e7157a 0x94000840f04a2) (w 0x6320c9c03f08c2 0xf24291818d8736 0x9c41348b0916c2 0x1e143c387830f4a)) (q (w 0x103c0c989430ac6 0x2d641be892312fe 0x118400082510cb2 0xfc1ba86a10a1e) (w 0x118c0ba80cd004a 0x13a41c380030a1a 0x403a80e10b26 0x3bc09c4003807e)))))) (q (q (q (q (q (w 0x196422482b504de 0x118c230802504a2 0x148c138818c80eb 0x2c245b082010792) (w 0x1e0c2f287a50a0a 0x103c03a87850f0e 0x2d641be892312fe 0x118400082510cb2)) (q (w 0xfc1ba86a10a1e 0x6a070c463004a 0x17943d28b61099e 0x1d43c2872f0f06) (w 0x118c012837d1246 0x1a842878b5901c2 0x94432c8abd06ea 0x11840128001081e))) (q (q (w 0x13443814075807e 0xad44a180ef164e 0x2af41ba86a110f6 0x103c12886590892) (w 0x38601f8461004a 0x80c3ae81fb0521 0xd1c3c183850ef2 0x941288659157a)) (q (w 0x1184000807501c2 0x25e45414075807e 0x94207844901ce 0x1184128865900ea) (w 0x2d7c26f8001007e 0xd62001c4b70006 0x1dd203ac77504de 0x3863cb879912d2)))) (q (q (q (w 0x1a2001c4730005 0x46c09a413984de 0x6363c08c0a82eb 0x1940a889b70da9) (w 0x11cc24a80c10942 0x64e38982fb061e 0x64e0c9878112f9 0x452180a91711)) (q (w 0xf6c21787790f0a 0x118453884ab0f0e 0xd943c5846d08e2 0x6344db86d508e6) (w 0x64c3ba878112fa 0x2ba457d86f28153 0x170431c83490ef2 0xbc40a2827100a2))) (q (q (w 0x1234245812b0772 0x1dfc0ba811b0912 0x94433187770e5e 0x4ae033802b0b96) (w 0xb2c0828037025d 0xbec08d8429074a 0x188c3bb872f0efe 0x7c09583650bc6)) (q (w 0x1bcc0758713157a 0x1df412886591576 0xde054806708c2 0x122433a89330f0d) (w 0x2ef4231817505f6 0x4ac07380370daa 0x196455e8abb003e 0x1df4033846104a2))))) (q (q (q (q (w 0x1de201bc7130152 0x1dfc57486f3147a 0x30ea082c01f0e5e 0x1e1c1fa823109ea) (w 0x1d743b6819b0f16 0xf6c0518a310ef2 0x3ac0a684ab00e6 0x1ddc397877f0de6)) (q (w 0xd942e884610f02 0x41436a801f01ce 0x122c0d9814500ce 0x1dd40ba811b0912) (w 0x2af400f812b006e 0x196433185cb1576 0x11843be82510056 0xde05480670e26))) (q (q (w 0x4d2051c09308c5 0xedc14b40a98c5a 0x29c0374105868a 0x4fc0a381fd00a6) (w 0x24e43bc406f827a 0x44c56a81451462 0x7c07380eb00de 0x196433184470892)) (q (w 0x10d40338251081e 0x1dfc19f842308da 0x1df437984610e5e 0x2aea00fc0370956) (w 0x3f4033806380c6 0x2a8c3c1406f81ce 0x2c440338385017a 0xb401784630462)))) (q (q (q (w 0x1b541ed814d0126 0x1de4538878707f6 0x1bc255801f085e 0xdc3c0877d15aa) (w 0x12ac00f810508c2 0x126401b87811342 0x1e04446401f806e 0xbe01b8024805b)) (q (w 0x1c4c0a886d51052 0xb6379802d0932 0xbe3c0802f0431 0x1be052801f0049) (w 0x1634438402f805e 0xb418484a91896 0xb6184832b14ca 0x1b540168ad70ee9))) (q (q (w 0x544379402d805e 0xbc36a802d0e26 0xbe20084ac805b 0x31b2053c3db0079) (w 0x27417640eb8ec2 0x4ae03c82d0813b 0x1ca2097c11307d9 0x56209ec79f1136)) (q (w 0x31142d6418d82f6 0x2da418583870702 0x64e0bc85770a5a 0x10c424a824f0689) (w 0xfd20d3c17b1022 0x16b40fb854f09d2 0x15dc0c9813d034e 0x14b40bc818d08c2)))))))) (q (q (q (q (q (q (q (w 0x1cc168418d91b2 0x6c641885ac834f 0x18520bfc17f0841 0x31820c6c18d11b2) (w 0x6360bd818d188e 0x15cc4ba848f16a9 0x14b40bd84990b5a 0x8fc60341c58616)) (q (w 0x64a0f2c17310c6 0xdf20c9c0a5038a 0xa7427e41c59066 0x1e34251871683e7) (w 0x10a417d8b1c83eb 0x1f5c39187990236 0x7ee145814883ef 0x73c11f80950435))) (q (q (w 0x44c09c82f308c6 0x64c0f981f703f6 0x256012826f031a 0x128404a888106f1) (w 0x309a04ac1f3053a 0x1d340fb41fb83be 0x7cc0c9818d0f32 0x2f4438d418d804a)) (q (w 0xbb425c84b305f6 0x10942e589231372 0x9bc1de802b06fa 0x2c2c4802083fb) (w 0x10ec2cd81cf03fa 0x7cc0c9817b02e6 0x9425b809503ca 0x153c2a8818d053a)))) (q (q (q (w 0x25fc4b4400b8a5a 0x118c09c83751372 0x64c2a784e90016 0x9425b809503ca) (w 0x2e0c6829d0a5a 0x7644dc818b07b1 0x88c11f84630272 0x2540f281930016)) (q (w 0xa742968025096e 0xa7c62a400b831a 0x17ac2e186a90d02 0x1c0a010c2b70576) (w 0x2043c84095857a 0x1ca408d87dc8103 0x1e343b1873682e7 0xa940ca82a2831b))) (q (q (w 0x65608580628327 0x79620783830f31 0x12240f28aad0f19 0x2d2c1bd897d0386) (w 0x1e440a886d71052 0x1e5438a86f50eca 0x79624c84950922 0x120437689bd0df1)) (q (w 0x3cc07784bf0ace 0xfd41b3866301e2 0x7ce207825100c6 0x2bc5788055028d) (w 0x2240f941478166 0x30f41b7829d028e 0xe2425684610af2 0x12b463485a3027a))))) (q (q (q (q (w 0xa740e189a9085a 0x51e0898134827b 0x2a603f88cd0151 0x2cc05780550295) (w 0x1bbc0a3896a815f 0x2bc03f80a902a6 0x70c09e802d1472 0x26a410c83891696)) (q (w 0x1a5c10c897d085a 0x79421689a9111a 0x12642448491092a 0x4d452480628153) (w 0x864230897d0386 0x225a057c4950912 0x46c07783cf0216 0xbac12685c68167))) (q (q (w 0x303c1948a5912de 0x9bc1dc82f50656 0x131c380871f0236 0x5f419e81770996) (w 0x2b7c011802d0932 0x136a057c0af0152 0x1f740e182c501de 0x1bf410c82c712fa)) (q (w 0x8c01680af0fa6 0x1bf2057c4950152 0x42e36e871b02a2 0x8c01680b30385) (w 0x54436f888d0aaa 0x42c24a80a90912 0x1c7c2b040b38932 0x2ce05988310932)))) (q (q (q (w 0x9bc07781950675 0x8c01680b30386 0x1264057810b0152 0x1bac0ba81c28167) (w 0x2bc08580b30182 0xa8a057c4990912 0x109418981cf15ea 0x22041ba887b129a)) (q (w 0x2b4a059c26f06f2 0x1a841ba413d81de 0x65617c8c76828f 0x24e04981a10441) (w 0x23aa0d0c2cf0819 0x8fc4578a01052a 0x10417041e5848a 0x7ce15f831e8083))) (q (q (w 0x1f4a0fec4f905bd 0xad460e421b80c6 0x2062126c241047f 0x5345d988c30106) (w 0x19407389a902ae 0xd0c1a0833d0436 0x5ec0be81770d36 0x5f40bd873f0e02)) (q (w 0xad458f846102ee 0xbec0d8408391e2 0x1324265833d05ea 0x6c404187ec8363) (w 0x5dc0be817b0d36 0xcf423d80a48107 0x12242d6421b8686 0x86c38f830d02ea)))))) (q (q (q (q (q (w 0x1cfc3e984c90996 0x5f40bb817b0fda 0x13e412640838106 0x2ecc11e835c8437) (w 0xeac0fe871f056a 0x118c5de86df0472 0x5dc34d81b10436 0x86e07f817b02fa)) (q (w 0x2e9c111823f03f9 0x1a6c0d8821b0fd2 0x20c0bd817d02ee 0xad447889268107) (w 0x86e0bd817702fa 0x6c41f68a4915a5 0x5f40bb869b0436 0x1e04015861302f6))) (q (q (w 0x2e42041c7ed0106 0x1a7c04141018202 0x20c01188d08363 0xfb403b8ad28437) (w 0x53408980e700ef 0x943c0809910de 0x20c011802b0c26 0xa4c0e98c18847f)) (q (w 0x8fc231821b03b2 0x5dc0be80250fca 0x20c011878102f6 0xac309807683a7) (w 0x31fc077873e80ef 0x5f415a82e3054e 0x8c3c0817b02ee 0xb4210dc7010106)))) (q (q (q (w 0x13ac47480bd077e 0x25fc0c58b2110ce 0x1ed4231878106ea 0x86c041802303a6) (w 0x1e040c5802b0c26 0x86e041802308c6 0x1004111812b0dbd 0x1324263854d174e)) (q (w 0x1ed404180230f02 0x118c10d87e903a6 0x4ac54087e08257 0x20c01184c5098e) (w 0xb8c123412b82ee 0x21cc35188c30437 0x13741be87e9068e 0x5dc262817d0362))) (q (q (w 0x20c01184c702f6 0x31fc09581d30f6a 0x11841b28a42847f 0x1b7c20183e1095a) (w 0x1fc40418341067a 0x14cc0e987b518fe 0x4ac01184eb0436 0x306463f87f10106)) (q (w 0x5f40bb817b047e 0x6c60d8812a8437 0x86e0d8821b0fd1 0x52c08983ed0049) (w 0x1e040be896f05ea 0x1cc63f80830046 0x74c5a0421b8436 0x39c5de423f8436))))) (q (q (q (q (w 0x230c25684610896 0x4ac0d887e911da 0xf6c1a783750caa 0x1cfc11f8c19021a) (w 0x1ed40bb817d02f6 0x74c10d837d10e6 0x39c2308432821b 0xcf4201814d095a)) (q (w 0x1cfc0e987b50682 0x5ec11f8c190436 0x1cc0d8817d02ee 0x4bc610410d821a) (w 0xbd401280230f02 0x20c095810d181e 0x43635c842e8107 0x1144256412b8106))) (q (q (w 0x4ae09588ab135a 0x3fc067841d094d 0x3fc067810f0256 0x17c3cf40cf8256) (w 0x434067405f8dea 0x20c1a240cf8106 0x43e0418886821b 0x10ba095c0831119)) (q (w 0x20c4be41778106 0x5f6041883c82f7 0x26420d8c08312e9 0x20c00841d38106) (w 0x86e0418a888023 0x29c211fc0831131 0x20c40842478106 0x93e0418aca849b)))) (q (q (q (w 0x2d2a134c083089d 0x20c27842718106 0xa2e04185fe850f 0x302a14ac08318d9) (w 0x20c5eb429f8106 0xa8e04183628543 0x2aa155c0830935 0x20c1a840ab8106)) (q (w 0x8660418218855b 0x2e2a0acc08302b1 0x20c2cc42cb8106 0xb86041894e85a7) (w 0x1a1a0cbc083032d 0x20c3b642eb8106 0xb6604182d885e3 0xff2181c0830d75))) (q (q (w 0x20c12b43078106 0xc2604188ea84af 0x235a185c0831089 0x20c036430d8106) (w 0xc3e0418c6080db 0xb1a135c08304d5 0x20c1fb42c78106 0x59604181648633)) (q (w 0x3a0d5c0830355 0x20c082400f8106 0x3ae04180ea820b 0x91a041c08303c9) (w 0x79619f83390556 0xe742dc82fd161d 0x4e41378119022a 0x87208cc1830312))))))) (q (q (q (q (q (q (w 0x2244145421d81de 0xf12145c8b9065a 0x764210427784ee 0xc9e19a833108c6) (w 0x33e50480cf1719 0x51c19983351289 0xcc623980ce8657 0x9219bc1470ac5)) (q (w 0x594253432b8656 0xc9e19387a8867b 0x941998335066d 0x111c13587a0866f) (w 0x202c4fa857b0f56 0xea41ba865912fe 0xccc19a832f04a2 0xd063d787a7004a))) (q (q (w 0x16b45f8865105c9 0x15742b1856504c6 0x4ac5ed84e5028e 0x67c25b8a6d07fe) (w 0x8c19983350682 0xcac3bb8327004a 0x4ac00184a8828f 0x67c25b8a6d1676)) (q (w 0x51c193832b0eee 0x39c23984b0864f 0x60427482b30b22 0x15944bf84d91016) (w 0xea41ba865904c6 0xc9c3d38251066e 0x941998335065e 0x51e1958777028e)))) (q (q (q (w 0xcec0318565150d 0x97c21042b3872e 0x28e46158882864f 0xc9c012432b9766) (w 0x1e3a197c1d9072a 0x26dc0bd43338a4a 0xcde0a98428866b 0x4da1a0c15707d1)) (q (w 0xdaa09bc3650c46 0x1ec2dc43438942 0xba203dc14700fa 0x24943a4407d89d6) (w 0x26ea0b0c15b02c2 0x214c0324345828e 0x80c39a43518f36 0x1fec270885686bb))) (q (q (w 0xd9e25987fa86c7 0x1fea1b4c6d30851 0x9da1b7c7bb0e8e 0xd0213bc2510c92) (w 0xaf41b44341857a 0x196411d84a886d3 0x2b4c1e786110912 0x138c241423b881e)) (q (w 0x187432c8663018e 0xca440182f5129a 0x1e6c11d82b5058a 0x1b940a8811b06d2) (w 0x293a063c40f0f0e 0x6964e481a5080a 0xb1440182eb049d 0x118c0d2896d164e))))) (q (q (q (q (w 0x184c13787070012 0x1e1c1bc81db0056 0x44c2528948834b 0x69445f80990356) (w 0x45a004c0090f0e 0xc3406a86e5056a 0x1ad4231876f1392 0x1c1c00480230f36)) (q (w 0x20ec1dc4009804a 0x214c08d8337022f 0x1e6c1b286230e4a 0x1c1c5d981a58046) (w 0xaf419b41ab8fb2 0x2a7c06380248477 0x243e5872503d6 0x294c38381ab0fb2))) (q (q (w 0x118c11188548013 0x1b9444e834105ba 0xaf415381810ece 0x17c40bf40c78e0e) (w 0x1fec2de80dd0736 0x6240c1820f044e 0xa9c1328c2f0316 0x1f9c3a88ad3054a)) (q (w 0xac30986030f0e 0x118c0398c7b028e 0x1d9c37286b50296 0xac30980c70f36) (w 0x1e1c3ec83650c46 0x2407380cb01ea 0x1cc08f846282ff 0x1c9408d8c710d6a)))) (q (q (q (w 0x34063879b02fe 0x188c06580e70fce 0x1e1c015861306ca 0x51c3ec800901ea) (w 0xd1c50e82988013 0xb1411582e9043a 0x1c1c183880308d6 0x184c1b286b10012)) (q (w 0x1f2c12886590056 0x17c408140c794c6 0xf741a288b703ba 0xd2420382770ff6) (w 0x2aec22584490866 0x19643dd87e70ea2 0x1f641be892304a2 0xf6c14a4103828e))) (q (q (w 0x11ac232880304ee 0x1b940a580730206 0x298c3e581eb018e 0x1c1c3f38751016e) (w 0x48c00487bb0fb2 0x2ecc3c340c7853a 0x3d40d240c7818e 0x48e3ec80c70e0e)) (q (w 0xd1c1e283db0c75 0x1eec22d845f02f6 0x52463880d300e6 0x3407b82510c92) (w 0x9da07bc0c70012 0x118423284ad07b6 0x118c04386e50206 0x1e6c6388073023e)))))) (q (q (q (q (q (w 0x7ac1b286230476 0x2dc00680f70f96 0x1eec38387e70ea2 0x31c392811b0012) (w 0x51c09187870fb2 0x2de31d82ca8013 0x18e2063c14708cd 0x51c2f740f7828e)) (q (w 0x47e0a385b88207 0x372002c1470009 0x51c08e40dd828e 0x48e0a38412823b) (w 0x12120bfc1471035 0x51c1a941a5828e 0x6e0a3801a8357 0xcaa08cc1470231))) (q (q (w 0xc6418741478046 0x8760118ab283d7 0xd42113c3ef05d5 0x2eac130422b901a) (w 0x8e439e423b8046 0xac31583c3063e 0x1f3c53488e884c3 0x9de490846284cb)) (q (w 0x2c220e6c22d0399 0xbdc20841c5838a 0x10c1e186950372 0x227a0dcc365017a) (w 0x11d419d82510ab2 0x12aa152c2c501de 0xe64555425784ae 0x3641338288854f)))) (q (q (q (w 0x17a417b82c90ada 0x6442fb80050206 0x47c0748706800b 0x1d443f382f70b7a) (w 0xbb402682ee81b3 0x20cc35080208207 0xdd402184b305f2 0x1fec4cb83c306fa)) (q (w 0x1efa0c8c7510fce 0x47c2de42679282 0xba62fc8c648513 0x172c569831305d9) (w 0x9bc1ba802b10f6 0xc3607380c485d7 0xbb40a582f51685 0x73c212826f0226))) (q (q (w 0xc661378786861f 0x2c0a18fc2b50085 0x2a8407b41c98392 0x95612a84168657) (w 0xaa2179c4d505e5 0x41e1378b27020e 0xcd203bc0770049 0x1da14fc219053e)) (q (w 0x15c0a6807781ce 0xcd6011802d0226 0xb4085811b00ed 0x4a419a81490046) (w 0x22bc5224077853e 0x62c239860d0e42 0xad416281070e52 0x9bc015833b0c26))))) (q (q (q (q (w 0x41e011802d0406 0x42e23682a1052d 0x12b41a0ca750555 0x41c08583458952) (w 0xa7c0608077004a 0x52c029814901ce 0x22242854077866a 0x11cc16c828704a6)) (q (w 0x21b411f822508e2 0x544392410787de 0x1f3c37042538dca 0x11cc44486e90cae) (w 0x12ac25683af08c2 0xf9c15142878596 0x69c3904287850e 0x5dc23680cf18e2))) (q (q (w 0x1ca40988720819f 0xebc23084731112 0x33c16584ab095a 0x94c14381510462) (w 0x304011802d020e 0x92067c077053e 0x26a083c4a9015e 0x80c0678c711622)) (q (w 0x842067c077053e 0x5b45868073034a 0x80c1968a450446 0x372098c02b0c06) (w 0xbbc1f581d103ae 0x5406ec02b0b96 0x4c417181ad02da 0x6a417a802307c6)))) (q (q (q (w 0x4c61b286b10406 0x2f2c00a81ad01b9 0xc14098866b0fde 0x6a408982f50602) (w 0xa8418581e5020a 0x11b4238847302f6 0x294531820308c2 0x8c0168077019e)) (q (w 0x5443744015853e 0x5c433c40778e52 0x2edc53184730bba 0xbd41f640cf868a) (w 0x11d42b280250b5a 0x52457c802481bb 0x37401581130c26 0xed406ec2c508c2))) (q (q (w 0x5ec03b80b7049a 0xb4067810708e6 0x5423180c10046 0x20bc1694015853e) (w 0x1174557845e80ef 0x1b5c0a88714819f 0x2c440a64107885a 0x70417040fd81fa)) (q (w 0x12a2098c21f0442 0x3020a8c17b0682 0x540a8816d820e 0x5b600a816c82a3) (w 0x1ae092806b0215 0x12c03581f91105 0x5424b8a63095e 0x12e0b682cb01fa))))))))) (q (q (q (q (q (q (q (q (w 0x220c00981570119 0x5653180fd002a 0x542035c23f0835 0x35c029806b092e) (w 0x12c00a81251166 0x136a00ac29f02da 0xf1a025c3ed0626 0x3da035c6a310be)) (q (w 0x92c23140f78b86 0x1ee03d85bc81fb 0x42e22e826908bd 0x136026804f0841) (w 0xcea027c2f90031 0x18c34441518942 0x4be17a812e82db 0x21e20b8c3ff17b5))) (q (q (w 0x5ee1bc81db0632 0x8420c9cc570325 0xcda0d2c2130e9e 0xf4446f41a7859e) (w 0xec423088208353 0x6a42e288df12b2 0x1cc48941a987de 0x6b627383d70302)) (q (w 0x70625f84c10645 0x1c4a00cc1d90031 0x118a0ebc06f0946 0x8dc0c9417182e2) (w 0x1920edc2f905ee 0x1bc38982fb0b46 0x7e622a849283cb 0x84e46e80611241)))) (q (q (q (w 0xbb20edc1db03e5 0x8343a8421f83aa 0xad4132424d82b6 0x107c24980d50302) (w 0xac2129c10112e6 0x1d2400c4265863e 0x76a00cc7f30fbe 0x9bc4cb82bf1236)) (q (w 0x1fd43ef87490f06 0xdd443d83650c46 0x146425a842083b7 0x1a443568c5505ce) (w 0x1a8417b82f90b86 0x7b428c426986ea 0x6bc0e241ed83aa 0x1940218269036e))) (q (q (w 0x7bc05a41b78966 0xb341888b4f064a 0x1c7405ac4eb0592 0x209a0e2c8530e1a) (w 0x14842d680c70aca 0xfc0b584990a3e 0x1bb43818133169e 0x1c14383808d0dfe)) (q (w 0x96c19287fa818f 0x9fc290832084b7 0xa1e110846284ff 0x2d633a80b506d5) (w 0x1f7204bc09708c5 0x1b02151c7f9018a 0x2c041bf88af0106 0x20e27d8215037e))))) (q (q (q (q (w 0xc241258a8f180d 0x13ec633837f04aa 0x8542378bee837f 0x2ae27d81bf0156) (w 0x3320dfc4b710d1 0x67c25b8c290262 0x8dc16e40cd95b2 0xb5413a42158576)) (q (w 0x12dc0558082846f 0x7e60fc84e68107 0x2aa050c2db0141 0x7c02040ab896e) (w 0x82125c4fb0083 0x64425981b703da 0x9d60ec872284ab 0x1a8a164cb330f7d))) (q (q (w 0xb2e1088111143e 0xb4e25589a10805 0x1efc13382c900f9 0x250a03ec7bb0f6e) (w 0x23f2133c0f3079a 0x21bc04c86b505d2 0x52442483288133 0x4e40e5811305ea)) (q (w 0x6c49b41cb84de 0xca409781488037 0x2c9c15482b501ce 0x474533412f84de) (w 0x17404c42db9286 0x78202ec86f0522 0x2d8203bc07702f2 0x924145401b8036)))) (q (q (q (w 0x244a0f0c46302f3 0xbf417f811500f6 0x9bc1ce81390232 0x4f203dc02b0c06) (w 0x4563ee86fd058a 0x184c0e58b51025d 0x118c09ec02b0b96 0x926012802300ba)) (q (w 0xa2e05b8a750255 0x8843df816f0ffd 0x4bc18780dd0302 0x12a416983b50002) (w 0x172c30982510c92 0xa7c06082490056 0x2de14580b707b6 0x12240ba83830e45))) (q (q (w 0xa3423084a9014a 0x5ec03e87c1081e 0x4f423180b7007e 0xd9435882510cb2) (w 0x924011837512fe 0x50c254407d804a 0x2fe4239829f016f 0xe34039822081bb)) (q (w 0x4bc18786850302 0xf6c09e846304de 0x1924178824f01ba 0xac2e5861304a2) (w 0x37601283750d42 0x2dc5fc407d80fa 0x4f401240b788e6 0x1f4005817908c6)))))) (q (q (q (q (q (w 0xa8443b82aa80fb 0x2ad422b413d847e 0x58e0b481628287 0x118a03bc30f00ed) (w 0x80c04d416f833a 0x5d612284628137 0x118a0bcc19f08c5 0x85c2314087810e)) (q (w 0x67e1018548833b 0x1a4a0efc1df08c5 0x80c58d42178406 0x8fe58284628443) (w 0x118a122c203165d 0x26ac2314249914e 0x22e04584628517 0x118a146cb8108c5))) (q (q (w 0x2b942314291917e 0xb165de84628543 0x118a16ec45908c5 0x2fdc23142e1979e) (w 0xb9e609846285c7 0x301a174c20313dd 0x80c5d142ef8406 0xc06101876e85fb)) (q (w 0x19ca182c5f308c5 0x2d8c231430f8406 0x21604284628633 0x118a18fc38b08c5) (w 0x80c07c43219842 0xab6156846281f3 0x118a019c03308c5 0x2b8c231432390de)))) (q (q (q (w 0x65e0cb84628653 0x127218dc2030635 0x2edc231432d8406 0x9f6101827c866b) (w 0x118a12cc25908c5 0x80c06f41998332 0x2ce059846281bf 0x118a007c00f08c5)) (q (w 0x24c23141fb83f6 0x80e11e84628127 0x118a11ec8fd08c5 0x8ec231427384e6) (w 0x4c609884628477 0x118a1a0cbf508c5 0x177423141c98392 0x6fe0df8462868b))) (q (q (w 0x118a050c0a108c5 0x94c23140cd819a 0x84e109846284a7 0x118a04cc09908c5) (w 0x404231405d80ba 0x70e00a81c28203 0x2af2159c40f0565 0x19c08a812f1126)) (q (w 0x66c0878b0b08c2 0x196425b802305e2 0x94015861304a2 0xa94382435180fa) (w 0x204a1a9c1cb0ffe 0xd0625b807d0682 0x8c408883471545 0x19a035c6e300d6))))) (q (q (q (q (w 0xa7c2308705054a 0x1fec3eb806b0432 0xa4c0e587b90ffe 0x4bc03b81810682) (w 0x19241b2869506a2 0xac2e5861304a2 0x1ae012807d0046 0x564033846106a5)) (q (w 0x2c0f0802504d6 0xac2e5861300d6 0x3bc159406b8046 0x20aa03ec7d70e0a) (w 0x60403e81cb0126 0x172c137812f00ee 0x2dc01580670c26 0xb1c06e8025096e))) (q (q (w 0x12ec035802306a2 0x2f243bc406b80d6 0x12a4244810f0efa 0x1e140378713006e) (w 0x94433180250046 0x14dc033402380d6 0x201c12b4037827a 0x29e44ed406b87de)) (q (w 0x157a03bc5970b2a 0x31da03ec4c3097a 0xbe459382f70306 0x9045ce874904de) (w 0xaa400b811e8127 0x16f40c582d103d2 0xbb40ae81d118ee 0xc4c15d82b70206)))) (q (q (q (w 0x1f40e1822f0126 0x44c059401784de 0x58a049c8070646 0x2ce1a2833514c6) (w 0x2de033835f0de9 0xbdc0d7815b0325 0x1940218b2705f2 0x1a8403e802b0c26)) (q (w 0xc8206ec26f06ea 0x5421682c51862 0x66411182de8207 0x82c091410f8c56) (w 0x44c1dc8425062a 0x2c9c03e815b0292 0x184c35080e701e2 0x70c01583750676))) (q (q (w 0x624154411184de 0x291c15940f381e6 0xadc0ca41238226 0x4be1b58675042a) (w 0x1720c9c1130095 0x76c3fc4195853a 0x25604a80dc8333 0x2fc11982f70511)) (q (w 0x10c032815b031e 0xac3098b2715a6 0xdd4350826f00fa 0x6be1b28623042a) (w 0x25fc3a882550fe9 0x9bc03e83790d06 0x64a0e5c3750d42 0x64e0a6814b01ce))))))) (q (q (q (q (q (q (w 0x16a0e8c3670fe9 0xd2c07b405b88e6 0x1e7c4fa81870ad2 0x1484202842700b6) (w 0xb5c2b185650a46 0x1e6412f80750ed6 0x1ccc3cb879b0f1a 0x9bc03e897f053a)) (q (w 0x1b203ac3750d42 0x1940fb88e705ea 0xa74011891708ee 0x7da07bc3650c46) (w 0x11cc03b80a5056a 0x3bc38240778046 0x3dc03b8067018a 0xa743dc87f30fae))) (q (q (w 0x1a8413782510cb2 0x1de011807506ea 0x63c1b982a706ad 0x59c4fa87cf035e) (w 0x181c3548c55057e 0x1a0c4bf85bd0bd6 0x188c10a807d06f2 0x1a84259856306ca)) (q (w 0xbe417b826f06ea 0x1d0462e873881df 0x2741f640f782ba 0x172c1b2862303e6) (w 0x1a1204ec26f0056 0x3bc21e82010f82 0xa740cc80f7013a 0x1a0c1ba86a112fe)))) (q (q (q (w 0x6ba077c26f06f2 0x1a1410082a710ba 0x10142b2805b00ce 0xa7425985630abe) (w 0xde434183750d42 0x1dc077809504de 0x16e011819500ea 0xa9c569818f01b1)) (q (w 0x61c15f81f310b2 0x1eec0e581d103da 0x16c3fa87fb0322 0xd94311802300ea) (w 0xdd44bf802b0c26 0x65413783790d06 0x8c13782d680b7 0x1a8400a809300eb))) (q (q (w 0xf843e1407786ea 0x1cc043838d00e2 0x1dc13786850326 0x192414e817b00ea) (w 0x541ba86a104a2 0x2d8202dc05b0386 0x97c070877b0a72 0xa743cb879b0f32)) (q (w 0x1fec506870480e3 0x16c03883650c46 0xdd44bf83790d06 0x24e011802b0c06) (w 0x62c3bd8311164d 0x204ac26f073a 0x8340b58189023a 0x2543fa80d9842a))))) (q (q (q (q (w 0xe7412682f705f2 0x1c404981d90272 0x188c011826f00fa 0xac309860306ca) (w 0x1a0c1ba86a112fe 0x1c2049c05b06f2 0x25fc01586030046 0x16c1bc868306ea)) (q (w 0x5c15f8b9c80e3 0xd9431187fb0fe6 0x1a8401585cb0c26 0x24c038805b06ea) (w 0x4e452482ea802f 0x5c077c1d901c3 0x5e038805b0126 0x2c2c03385370f61))) (q (q (w 0xd1c202814280b7 0x46c1f083c1154e 0x1c5401486d7072a 0x1e6c3cc80b3053e) (w 0x20419940298f1a 0x16c01480b680e3 0x5c25b829d0f3e 0x944331864904de)) (q (w 0x14dc15940298046 0x11cc09584a88127 0x24c00040b394ba 0xa7401480b300ce) (w 0x8c1378017096e 0x133449480dc8053 0xeb4395833c8127 0x201c0bb810d00ce)))) (q (q (q (w 0x2ce25b8a8b0662 0x1c1c37c89a50d99 0x39c2c982c509d2 0x19c43282b30aca) (w 0x1a7400080b3011a 0x37415a82bd0126 0x1a5432c86a104de 0x8c1b2825106ea)) (q (w 0xa400b84cd053a 0x2de08a81c28167 0x144078851504cd 0x198c212804b028a) (w 0x103c0af894304a2 0x12e1ba86a10386 0x12c0898a4702a1 0xac309829d016e))) (q (q (w 0x48c025405184de 0x8c13780510002 0x70c0148017099a 0x57412640298166) (w 0x2de44d081048167 0x1c5401e849900da 0x16c161878d00f6 0x184c25b829d0f3e)) (q (w 0xdd4350807d0056 0xbd409c81130e66 0x16e1378799073a 0x1b5a03dc0eb0101) (w 0x1e4404088e300da 0xbd402d807b0f1a 0x1e6c3cc8139073a 0x94432480170046)))))) (q (q (q (q (q (w 0x11da02dc26f0052 0x1fea03dc7fb045e 0x1f41b28623025e 0x2cc1ba86a104de) (w 0x36206ec02b0c06 0x1a8403e83650c46 0xac30180b306ea 0xbe417b813903b2)) (q (w 0x265a06cc26f073a 0x1c94401806d12be 0x1ec17a82fb01b2 0xd94311829d026e) (w 0xf6c0ff836e80f7 0xf4075806d0fb2 0x36417a82fb0e4a 0x1ec2bc80dd073a))) (q (q (w 0x5c266802300b6 0x9bc01482510c92 0x3c40c1828880db 0xbac10682f705f2) (w 0xb6c02540498092 0x70c1ba86a10fae 0xe7402488568097 0x8bc02581d90272)) (q (w 0xdd4350807d0c06 0xac309826f01e6 0x284c07040498386 0x16c05980490ff6) (w 0xac3018017099a 0x5e012806d0052 0x1c8a014c3350131 0x2682024c6e302aa)))) (q (q (q (w 0x542168c3f0932 0x264552808a8097 0x9cc2508c1680b7 0x5c14e80fd00db) (w 0xbfc176407b8046 0x88c03640d983aa 0x1b63098023053a 0x376403823d0521)) (q (w 0x1cc2de8039013d 0x73c0ee8287023e 0x109424f82ff025a 0x9e43c8808107da) (w 0x3740ba878d0d36 0x6040e1871504e6 0x39c01b801d01d2 0x1b5c3d88b2706be))) (q (q (w 0x184c036866300f6 0xd9401582510ba2 0x1e643c987330016 0xa74250826f0f3e) (w 0x9401180170dea 0xdc08c8714803b 0x1ccc14e8ad3164e 0x9401586130f26)) (q (w 0xa743cc801d0942 0x9ca00ec0170046 0x265c01bc1810446 0x840db403990b2) (w 0x1ffc3ac87f90966 0x14cc04e82f90072 0xac309801d0016 0x1f41bc868312fe))))) (q (q (q (q (w 0x5c13783750d42 0x12201cc01d0126 0x12cc3428b25014e 0x2dc4a18051099a) (w 0x19243508073010e 0x9441ba81930c26 0x70c00a826f0056 0x74011803900d6)) (q (w 0xa740814039802e 0xe601c802480a3 0x39c102862d0849 0x184c15f8ad3164e) (w 0x7401c89970056 0x444012406b804a 0x91c21a813e80db 0x44c3948499014a))) (q (q (w 0x27409c82f505f6 0x1ac3ff8017003a 0xe2035c0250072 0x7415f806b00da) (w 0x1ffc077802480db 0x7401c806b00da 0x9f40de84f6803b 0xe627d84df05de)) (q (w 0x80c033897104ed 0x604073853701ba 0x8c14e8b2715a6 0x134061812080d7) (w 0x754193842508fe 0x1a9c35485e10bd6 0x1ac15c82c118aa 0x184c2bc81290dea)))) (q (q (q (w 0x1e64399807d0056 0x8c12f8563080a 0x741ba86a104de 0x47c3538c54809b) (w 0x1e3434d82a704f2 0x2fc13980dd02ea 0x2b4c0c0818f01ce 0x184c2bc800b164e)) (q (w 0x1ccc1bc86830056 0x9bc2b180230f32 0x7400b83750d42 0x1aa406c85ea80d7) (w 0x1ac14283a318aa 0x1e5c12f804d0e2a 0x8c399879906b2 0x25fc01585cb0af2))) (q (q (w 0xdd4350826f00fa 0x87c010404d803a 0x2c9c01b80428043 0x5c01586130016) (w 0x12cc1348020806f 0x1a0c4bf802b0b96 0x1a84137807d06f2 0x14cc38182bb06ea)) (q (w 0xaf400b801d0af2 0xaf43a686ed006e 0x86012804d006e 0x15d459382b51775) (w 0xc6426f83090302 0xde27d800b096e 0xac3098021004a 0x6a010c01d002e)))))))) (q (q (q (q (q (q (w 0x1e5c12f81d90316 0x1a0c4bf87330f32 0x1a84137807d06f2 0x4743ea401b86ea) (w 0xbdc1028add084a 0x10c0ad818b0312 0xac3098b2700ca 0xdd4350826f00fa)) (q (w 0x13601180210036 0x184c30180950e09 0xaf438182bd0056 0x84011801b009a) (w 0x12dc01c401b804a 0x5c14e80210036 0x4ec37e401b803a 0x19c01b85c90c22))) (q (q (w 0xb645ab852b0436 0x2eec230837b056a 0xd1c18485751402 0x12dc01c84dd0652) (w 0x7427d800b053a 0xbd4625401d802e 0x14408782730932 0x2c59381110302)) (q (w 0xc42b2802b0c26 0xdd4350807504de 0x6c00b81c3002a 0xf41ed838c8017) (w 0xa1c028868500e6 0x73c128864900ee 0xbb452382a90302 0xc4c1f681130b96)))) (q (q (q (w 0x1a8403a826f0016 0xac309801506ea 0x82c5d240178036 0x44c52382a9002e) (w 0xc5c18983ed05da 0x1a8403a826f0016 0xdd430186130b96 0x6c00a829d0056)) (q (w 0x2e012801d004a 0x5e20080fd0449 0x6e37181570e09 0x51200ec23d0645) (w 0x1a8412886631382 0x103c1bc868306ea 0x6041a3842a8043 0x8c07f80dd0216))) (q (q (w 0xe3c0104037900e 0x97c01b803f0b76 0xe640380230f32 0x65a026c8071835) (w 0x1b44182405183f6 0x2c4c02682dd00cf 0x201c00e404d80ba 0x19c04c401d82f2)) (q (w 0x69c38d4067802a 0xe7c35e805080d7 0x2a4c1b6405183a6 0xf5c1ea80510672) (w 0x25c05d8227055a 0x6ec1e140518142 0xd1c28082fb034e 0x30406e810b0302))))) (q (q (q (q (w 0xa407f8037053e 0x201c028802b0c56 0x974429403780ba 0x18c1ed83c302e6) (w 0x41508039028a 0x39c11181f1068e 0x1b4403082910e5a 0xfc2dd82dd071e)) (q (w 0x25c0148023006e 0x14412886630cb2 0x19c012805d100e 0x1e1c02d82608003) (w 0x1dd4037871305f6 0x962014c00b0046 0x8e42cb86d507e2 0x75c1e182b50446))) (q (q (w 0x1c4c17d8787003e 0x201c011877500de 0xa601280290016 0x8ea01bc4b702e1) (w 0x273410981df0116 0x5e4403828704ee 0xb2014c0010052 0x2c0008029003a)) (q (w 0x7c1f7833c8003 0x9402e800b0002 0x400e804c8003 0xd7406882208003) (w 0x1e1a00ec0ff0c0a 0x2c3ba802d0686 0x67a014c0010046 0xd1c3e483d307b6)))) (q (q (q (w 0x7641e4826d071e 0x1e643cb879f04be 0xd9434a80230f36 0xe6000837512fe) (w 0x1f8c3fd80b50fe5 0x180c05983650d2a 0xb3c063404d8056 0xbd417b82f9059a)) (q (w 0x8bc33a836b0766 0x1461b286950046 0x1443ec8be90e0d 0x94432c814d01ce) (w 0xa400e8039007e 0x236c0a5401d8002 0x200c11783b30e52 0x760008039003a))) (q (q (w 0x13201cc02312ed 0x83c4df803910ae 0x74039808912be 0x401586030046) (w 0x745898028803b 0x44c1318068803b 0x3fc302804d86ba 0x136026814e80a3)) (q (w 0xd3429083930a35 0xd54023846b0f22 0x3d402f88830dea 0x14401f804d01ce) (w 0x1e643cd87930e66 0x196401c879f0f2e 0x8c1bc868304a2 0x242023c0290002)))))) (q (q (q (q (w 0x11a026c0730112 0xac301804d0212 0xa400080230f32 0x7600e8024808f) (w 0x19b4028caa50f91 0x6e0a680f50036 0x23c0248bb30cd9 0x2b200dc01b0112)) (q (w 0x52c46d80d708d6 0x10b402888cc8093 0xc4c17d87530092 0x52c07a811308fa) (w 0x11c00d81c3029a 0x134014801d0002 0x7401586030036 0x11c01180010052))) (q (q (w 0x1b3a00ec0291626 0x188c16781a7081a 0x8b4107402986ca 0x72023c9bf0dd2) (w 0xbdc027401d8336 0xac33a836b0c06 0xe3c58a4049845e 0x7641b08889035a)) (q (w 0x2af41a381ac809b 0xfbc114404f896e 0xbec33a87870766 0x8c3ba806f0e26) (w 0x2ba2028c0010016 0xf644af840b02ca 0x60400080230072 0x7425b83ff1026)))) (q (q (w 0x764024870680b7 0x5f202ec95b08d6 0x17455e4061931a 0x6940398061068e) (w 0x143c207815f00b6 0x196430186a1030a 0xac1ba803f0302 0x2c585881304a2)) (w 0x12dc1ff84cd0002 0x28c051003a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1695790),(1,136905305563302),(2,312047499297970129331924016660392214184135655245824006),(4,16107331696),(5,55),(7,810745249437671470),(8,98967590600851),(9,657604719695413264),(10,1761313),(11,16174424110),(12,6125857183550587315178940731351084),(13,7637776278921956302881),(14,16644882639),(15,119309226369078),(16,4243233075995502895178),(17,193),(18,114),(19,481935193277063238),(20,47153420172235058358517785),(21,432),(22,12214255649),(23,16175005841),(24,1035891693687857202),(25,96767426256942),(27,1117024664486862894),(28,4295352363),(29,127005874454574),(30,1704093),(31,1753174),(32,75264192600697946611015734),(33,35737886392352),(34,6494010598407284031622),(35,91283049614549384029397006),(36,2292164855206196785797651646136352),(37,9150666037729868390433),(38,896359870865360373866455457839),(39,465556460990436362658131565938564380942383),(40,9150666038278081110048),(44,12765664863547799822362),(45,1117024662876250176),(47,9150449799521846689814),(49,517963990832963606),(50,35738154893344),(53,11806618835242476642329),(55,12215099446),(56,963883582841126976),(64,105563585773595),(65,9187564043225508987072),(66,1040428280677720110),(67,9731956782),(70,14429978648),(77,7600707155339020124207),(80,136901479964718),(81,9597673518),(82,1769629),(84,121508920713249),(85,1121528813870235793),(87,14832001057),(89,1360219033223684131),(92,127008157392920),(93,1121528264047124661),(94,62129386946608),(98,103367400792108542871592982),(100,1116958683654905870),(102,75264155639667901020430382),(103,118210788769938),(106,116010826260627),(107,10537255051),(109,12416524334),(111,91280983579209279060885518),(113,977395482174029848),(118,12282282119),(124,8486470661088258187311),(128,118209782013998),(131,864776900026048537),(134,14228750536),(139,824241199207882778),(147,4169428079254035374094),(149,1810632),(152,833264898251276334),(153,85770027606044),(154,517964540790104090),(158,16174997661),(163,100615851221056),(172,1974488),(176,1612415116274950179),(177,9150666051473898553478),(179,108203325485551235583762470),(180,124804368777350),(181,14905419600110310195234),(182,103371644007129451894333462),(183,100616522227758),(185,136349911810075),(188,127005875298350),(191,14942313110800872046621),(194,11142914411437013393498),(198,69521130762151811252486191),(205,1974479),(206,97317987409966),(208,4464404825654161514513),(209,1035945567408742414),(211,1441218405574352921),(212,72845418475607174565789728),(213,2332742054721878788405404268511246),(216,16174973137),(217,1414193508469940250),(219,492748808054210104164368166968831091425312),(220,2434168957717639150335545359745056),(223,127558852468782),(224,202317723639856),(225,704545),(226,500935524842103883461569513387670792249372),(227,118761685926071),(228,1040432131384459310),(230,11142189240628413808657),(241,11544125578),(242,1116992767508529184),(245,16712081565),(248,12618689902352678830102),(250,7600923335263932317728),(252,8523413693781260034214),(254,35738154893360),(255,8855364976076176875535),(260,3288653839),(262,11142342363015744405542),(267,911187042852144574577542750255),(268,1769617),(270,1116993322700849286),(272,8486326515111373619247),(277,72542633429230124790194208),(282,11806461178465904492561),(283,1121514516997644435),(287,657603620183785518),(289,5387070839943407607825),(290,8486326515111373692975),(291,16175038676),(292,1117025214175485998),(293,75264524642091273382944822),(295,2040016),(296,428),(297,59487618297960308521250482874301079598),(301,111230326070596805530878000),(306,6752256010983573946400),(312,14228791441),(314,85765061435420),(315,91268995694638),(317,12618036865563303231567),(319,111234531356220838533414989),(320,828762946549137454),(323,93469629595694),(325,80273945772048),(326,96768164454446),(330,16711811229),(331,990908476791406732),(332,8855473096552094556231),(335,1761425),(337,846825948758058984129268670486),(341,14832697501),(354,10067517486),(355,2039953),(356,1117005963258945614),(357,61151262878699353175269125449089949710),(361,1080984870674071696),(367,1441187618913452080),(368,1085494518152093742),(369,1040449723772100654),(371,828762948562632750),(372,8486331036855090610223),(376,2040015),(377,7343089025934010249439671780458522),(382,8486331036855224827951),(384,126456119320623),(385,136904768585912),(387,16711393425),(389,13960282269),(390,103368729011731642826022991),(391,8523364136588810436655),(397,8855085709465080946720),(398,1657386792527724592),(399,8597218666330316947502),(400,10335952942),(402,1657386792259289136),(405,2292159898610742275262346529480738),(406,8855085709464812511264),(407,69520318659500675223257135),(409,963883582840373274),(410,10537230382),(411,1441187618644795417),(414,127008090226895),(433,1080925486441685006),(434,413),(437,508942495779250208),(442,420),(444,416),(446,424),(449,481935743771099215),(450,4243215057748501389391),(466,1441187618443493401),(467,517972787932479526),(469,35737349365777),(481,35738154827808),(501,4026875930),(505,508963937799495697),(511,127008761110697),(527,8486470661086043586694),(532,1441187618644819997),(534,85771571175457),(540,50032141484061),(548,1540279456911474710),(550,508942496047562769),(579,1558295504352788506),(585,116010759012502),(603,227),(636,321),(643,1121528812863414441),(644,1228815),(647,24832032869),(693,1121526064352821433),(695,12765628834200420999194),(741,3547451),(745,1950141109204549679),(769,3547439),(786,14497276077),(789,3547457),(795,1035908187906162790),(799,1080944184179867760),(804,3514703),(812,3514711),(817,3514715),(820,702641815480746012),(824,35737282256913),(826,508942496047685664),(833,3416427),(837,3506368),(843,85767947296801),(846,16711852216),(848,3449203),(849,12322933991431280402446),(925,927821796849270862),(929,80273610948698),(933,886401642377635721902182555727),(945,7600923328665922953231),(948,927808048926826553),(994,113260167282715),(995,1035945570160394329),(1031,196819561537571),(1033,9150666051479267508390),(1035,792726998207307791),(1039,1035913683047817277),(1049,3481959),(1053,100615380738099),(1056,927847086824210493),(1057,113254932537387),(1062,1035894441594331193),(1063,1020135437826175645975857856537),(1065,1080969474155085885),(1069,132506722082992),(1081,3481935),(1089,864771402066083904),(1098,3481903),(1102,1080943082922844193),(1104,8117522258919379148940),(1108,62126769283089),(1113,13892821131),(1114,136349911293980),(1125,136905372663992),(1129,12765628832001196007448),(1135,114363102494918),(1136,1035891143059628115),(1137,100949475383917387656323089),(1146,3481969),(1160,9150634525731381903510),(1169,3481963),(1177,16175038609),(1199,1080969473349263407),(1209,8486470663288824971398),(1217,10335953035),(1233,6774938895399978805198602399047727),(1234,13577312602188029632529),(1235,112712559599764),(1239,614090803558139188981421162630),(1244,126454307012635),(1247,136347495292971),(1253,1080930438539321431),(1254,96768164479022),(1274,13208413754460270772294),(1275,8486466157489234174016),(1283,120956816359563),(1289,131948911910955),(1308,12282110087),(1312,188431),(1317,118209782104209),(1341,111226488575804151412940865),(1345,100616455241874),(1346,15503646855),(1352,103371643597287042329468950),(1363,12766074746088867758106),(1366,114363102445713),(1368,103371644007116257754800150),(1374,12618090910408166268998),(1379,14564319433),(1412,13208386729564038815782),(1417,13893034119),(1434,824243403734728790),(1435,1040432681274458250),(1443,761945),(1444,1040432123062132782),(1447,13577348635934797389872),(1464,9150242661980829327447),(1465,828762946549137542),(1468,1080981022584717456),(1487,1103483076057677966),(1488,8486470661086043488339),(1496,12349530247),(1497,12282208403),(1524,103367622207080622914215958),(1525,136903225057464),(1556,8523413693231168536719),(1557,10537279627),(1558,9150512881256066572303),(1569,12323366350190788861966),(1576,9150292205975515480184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2394490 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1e4419e8461009d 0x180c341804d007e 0x94401583790cb2 0xfbc00080230f32) (w 0xb3c0d4404d803a 0x1bf2027c3610172 0xd9432c884f157a 0xcfc46f834704a2)) (q (w 0x2b1c027803f08f6 0xfbc026833d08c2 0x136012801d00a2 0xc2c39484390fb9) (w 0x11a027c3ef06b6 0x13c1eb8aad00e6 0x124301880307de 0x1e7c3ac89bf0056))) (q (q (w 0x2c011804d0fde 0x13600e84cd0002 0x2c4c5d988b302c5 0x10e41068724809f) (w 0x61402d801b03b2 0x12dc1ff88130302 0x180c00e804f1626 0x13401680010056)) (q (w 0x19d2000c19b0016 0x1e1c037871305f6 0x6e00580230eea 0x122000c2f10001) (w 0x71a00ec2fb04ea 0x9da024c17903f2 0x136003816f0146 0x3fc5418179083d)))) (q (q (q (w 0x210a027c0010202 0xb5409840518002 0x18dc140816f0146 0x2c0f2877480b7) (w 0x82426b405d8046 0x49c34a8833064a 0xd941be84eb07c2 0x1e5c3cf86d713ee)) (q (w 0xfc00080230f1a 0x1e5c129879e80c3 0x1b3a033c0010046 0x19c02183370472) (w 0x3545d982b5011a 0x3fc4b982c5083e 0x20cc02e80230202 0x4015862b06fa))) (q (q (w 0x1e4418682c480cf 0x8c3c6879700c2 0xfc12886590002 0xe6c1aa800480d3) (w 0x27d413f81ef07ca 0x2d3c1e183250042 0x8e411a84b302ce 0x2c36c87b90f66)) (q (w 0x248c47a83790002 0x13ac407802b0c56 0x29ea002c37d1066 0x23d427580050e96) (w 0x49a002c37d1066 0x1efc37480218a12 0x161628001000a 0x1b8411c884d0085))))) (q (q (q (q (w 0x1616280050ff2 0x1b63d982c91561 0xd3c15187c71521 0x1407381f100da) (w 0x19c01f850f00d2 0x9441ba86590d42 0x28c31f40058002 0x19e004828d139a)) (q (w 0x1e6c033822304c9 0x272c1c240678046 0x200c3ec804f007e 0x1400487bb0fea) (w 0xf0a002c00100ba 0x1b52034c239103e 0xbec1e182390432 0x1dd4037801f0e26))) (q (q (w 0x1e4203ac00b0046 0x4011878d018a 0x1d0c062873a80ef 0x11405d800e80f7) (w 0x3fc01f807b00aa 0x21c07380fb01ea 0x94432c82c50642 0x3e00280a10002)) (q (w 0x13c11b86250021 0x82008c0a108e6 0x1dc36b802181ce 0x11600080230f1a) (w 0x1ec39d80210025 0x1132009cbb3066a 0x401186d91082 0x46c08b84288043)))) (q (q (q (w 0x1de36e86cf05f6 0x13a415a8b9f0b25 0x49c4d2804300e6 0x1a5431180770472) (w 0x1b72021c02106ca 0x39c062871b1152 0x13400980210086 0x3c008803f008a)) (q (w 0x4128865900ea 0x1a403b400f800a 0x13c07f8bb3058a 0x8c3cb800b0f06) (w 0xcaa021c02b0c56 0x119423483c30722 0x207c2248487074a 0xc1c07381130e06))) (q (q (w 0x8c3cb82c50642 0x43db87df0e92 0x198c32c802b0c56 0xd24013404584a2) (w 0x8e41f081b90fe6 0xfc47080450dc2 0x8c3cb85790086 0x1f5400087b70e92)) (q (w 0x1f62002c005001e 0x60403380e7018a 0x196414c87fb074e 0x1fd40278251007e) (w 0x143c380090f76 0x872002c0010016 0x3e5d98335009a 0x6c002c0050049)))))) (q (q (q (q (q (w 0x37c26786a2804f 0x10e36b876307e6 0x1fc0a680e700bd 0x292c441803f13ee) (w 0xfcc36b8a390602 0x1e343cb879f09d6 0x11600080230f36 0x19d41b582fb1169)) (q (w 0x17c115880280bf 0x28e4180821d1856 0x1401380450046 0x107c01a8a8280cf) (w 0x407f80f9019e 0xb4c10b8018806b 0xa0c0058499007a 0x8c4af88f506d6))) (q (q (w 0xbe4000837d112a 0x1c6a00cc0050cea 0x207c0e2802111c6 0xfc4d180190d9e) (w 0x23d443982fb006a 0x8c1be867506d6 0x6601380050002 0x64034c1ff06c5)) (q (w 0x8c022806712be 0x6601380050002 0x1e343c8832f0f31 0x9c2033c0010046) (w 0xdac15a824f0d3a 0x15462180b080e7 0x260c03f8223040e 0x1c9431f83c30872)))) (q (q (q (w 0x1eec3fa87d910a6 0x292c01f806700e6 0x8c1838a390602 0xdf44398027000a) (w 0xfca013c0010032 0x10c3cb4055899e 0x4011879b0f1a 0x228414d85928087)) (q (w 0xaac27489a7076e 0x2de45f580bd021a 0x207a033c29507b6 0x1e4351821100aa) (w 0xbec03386cf0042 0xcb415a802312be 0x21cc021831b05ea 0x64013837d112a))) (q (q (w 0x257c0348001000a 0x140008023004e 0x6602e8037000b 0xc25b80490199) (w 0xe00281790002 0x2140658033047d 0x1b541628321010e 0xbec1e182230472)) (q (w 0x1dd43c3806f0e26 0x86002800b0046 0x13c11f81691851 0x3b40008bb3066a) (w 0xc00c402782f2 0x6600d80038042 0x51c040829f0665 0xb2a00dc0230002))))) (q (q (q (q (w 0x257c010c6d70ec6 0x1e3400280190036 0x23d4011868b0c92 0x4001837d112a) (w 0x14c24c81408067 0x2ecc59b80d700ae 0xdac17a82b500be 0xcc00c80050cea)) (q (w 0x69c38340378006 0x1a2024cc2b0e4a 0x14e011800112be 0x14c51c80490c7d) (w 0x8c3cd83650c46 0xc01b88030012 0x7433a40198032 0xdf447a822f0382))) (q (q (w 0xbd415a807300ce 0x8bc059867506d6 0x14266800b0066 0xc00c837d112a) (w 0x284c21c40058002 0x14c18387250fb2 0xc00c80050f36 0x2a4403640038046)) (q (w 0x160e1821908c2 0x39c00082510cb2 0x660128003058a 0xc00580450059) (w 0xf6c2e9825a803b 0x2a400284ab01ce 0xdf447a802b0046 0xc00082510cb2)))) (q (q (q (w 0x9400c801d045e 0x66007842c800b 0xb4002801500c2 0x12a019c00b0006) (w 0x7400280030002 0x30ac10e40058066 0x26bc10c401d9766 0x451c84b7002a)) (q (w 0x2c001802d000a 0x6600c803a8067 0x401180210f19 0x2254439804b0043) (w 0x257c000837d11ea 0x2c01680050032 0x1601180330006 0x28e431f84f90091))) (q (q (w 0x8c00488030f36 0x22740058003005a 0x1400180230f36 0x18c5a38134800b) (w 0x260c0a6811301ce 0xb1c002400980fe 0x4945d88b728033 0x100c15583b7052e)) (q (w 0xa545bc8bb317d6 0xcd4009805a8067 0xb45d981c30002 0x2a416940138016) (w 0x10c16f82f5134e 0x39415a802312be 0xb45d9803305aa 0x6414a8b790016))))))) (q (q (q (q (q (q (w 0x188c1be8873112a 0x4002800306ca 0xdc0268012806f 0x1964005802d0032) (w 0x4e002800304a2 0x9201bc89d0f35 0x6400180370026 0x2a42b540138046)) (q (w 0x8428f81fd05ea 0x1a5444a8873063a 0x9c4af836506fa 0xa541ed8023006e) (w 0x1400c8033056a 0x4001800b005a 0x1bd2002c0250026 0x14009c42d020e))) (q (q (w 0xe00180230032 0x160328b490785 0x1dd200cc85b0605 0x8600580230076) (w 0x2c01181bf0495 0xa1a013c00309f6 0x1c0b780a303c6 0x1c8c0d38704800f)) (q (w 0x1b8c33887228067 0x1b643388716806f 0x10a441d82ec8077 0xec0e686cf05f6) (w 0xd94311803703b2 0x401585cb0c06 0x1e7c61680468087 0x632022c0010046)))) (q (q (q (w 0x1b62023c0010046 0xb92024c6f90342 0x12e07f82e30392 0x1443e2884107d5) (w 0x7a028c0010046 0xc20084ad0036 0x28e400e401b8016 0xcc2078382803b)) (q (w 0x24cc244829f007e 0x144071806b0006 0x12b400b85330002 0xd94311801b0802) (w 0x12b400f801d0006 0x6e00580030802 0x5cc02c829f007d 0x198c00e801b0fba))) (q (q (w 0x12b400f848904a2 0xc499800b0802 0x18dc5b883848037 0xcd401f87430e76) (w 0x409e8bb3009a 0x3fc5d0401d8006 0x9240038333154e 0xc00080230102)) (q (w 0x674488855280a7 0x34c59a80db0362 0x3406a84190926 0x10f407f804f12e6) (w 0x7d2027c0030002 0x15600080230ed2 0x1c6c02cc46b0709 0x194214881f0dd6))))) (q (q (q (q (w 0x16e02a83650c46 0x16c16788d30265 0x924003804f007e 0x14c02a86230066) (w 0xc1b282510cc6 0x12a003c05d003a 0x1c0df82e109fe 0x1e02e80030046)) (q (w 0x3240d583df02fd 0x6d440b816b0ffe 0x10a40e781e70446 0x172c0d984390756) (w 0xac0b987290c46 0x1743fc801d06ca 0x1d64011879f0fde 0x1ba43ee80010f7e))) (q (q (w 0x1200ec01b000e 0x74007872905f6 0x17401180070f3e 0x1e5c02c86f4800b) (w 0x4011878d0f22 0x68c5208a90800f 0xf405283db08c2 0x6c00080070092)) (q (w 0xd401f82510cb2 0x1b32007c00500ba 0xdc01481d9039a 0xd400780470076) (w 0x174002801b0002 0x1bd2007c02b0c06 0x281a00ec79117d2 0xa60528247086a)))) (q (q (q (w 0xc5d9821d0932 0x3e02e800f150a 0x20401c82f30f31 0x4011878d0f22) (w 0x1b7421c86ce8067 0xe60158603039a 0xec01c81d9006d 0x248c331800f0066)) (q (w 0xac1be82510b96 0x3e002801b0002 0x6c01586030089 0xa2a002c005001e) (w 0xcd411f88830486 0xb402680231766 0x198c029400f8016 0x2c016802104a2))) (q (q (w 0x10b200dc005001e 0xc007801b002e 0x15c10e400f800a 0x39c542814d0292) (w 0x1a2c32c801d000e 0x2ecc0e180230f3e 0x1e0058005005a 0x7c4548834f0f8d)) (q (w 0x9140a6401b80da 0x1a2c32c801b01ce 0x2ecc00a81c30046 0x2c002802d0002) (w 0x2a4014400f801e 0x2a1410e80030046 0x140168bb3001e 0x28e4628400f8016)))))) (q (q (q (q (q (w 0x3c38581570dd2 0x140168bb3000e 0x2bc49940078016 0x1401180130006) (w 0x28e40094005800e 0x1e005802d0046 0x1be437e80c50e05 0x94432c816c801f)) (q (w 0x140f580028037 0x73c21c877c803b 0x88c15a8597063e 0x9c17d83c300ca) (w 0x1dd4016801f0e26 0x44010c00b0046 0x1ee2008c005003a 0x640c084e91612))) (q (q (w 0xf0c15a822305ce 0x1e343db884103ea 0x7401080010046 0x141be88330006) (w 0x401180708033 0xae0db87228053 0x248c1b286230852 0x155c13d403386fa)) (q (w 0x98c23084d90062 0xac415788cb0302 0x14cc1a78033056a 0x58412886590af2) (w 0x1fca018c37d1066 0x1f544dc88e10ade 0x8400180290062 0x944331803f003a)))) (q (q (q (w 0xdd4350850f0032 0x562010c011000a 0x840738a9108c2 0xc12886590032) (w 0x4a008c011007e 0xc0118011002e 0x460028027003a 0xf0c116802f0da9)) (q (w 0xb400f871305f6 0xc00580230eea 0xbf2009c011003a 0x141c2ca82e9051e) (w 0xac39040178006 0xd9431184290e3a 0x6615a837d1246 0x4ac07389330085))) (q (q (w 0xfc23084790036 0xc00980350052 0x1400e80110002 0x6c00c80168037) (w 0xc299805102c2 0xfc1be88330af2 0x4400980350052 0x19a200bc005003a)) (q (w 0x10b434b81530012 0x19640738029001e 0xc0400382510442 0x4c00b80150386) (w 0x1e008801d0002 0x13ec00580230081 0x3404d40098006 0x3fc000830f029a))))) (q (w 0xc54280010156 0x1400880070012 0x401180828013 0x1400380090006) (w 0x4a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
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
  intro h29 h31 h55 h59 h61 h76 h79 h80 h95 h97 h112 h125 h126 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have good : Claims4 f s2394490 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4162 u121 121),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1121 82),(R u112 Z2057 112),Z3542⟩,⟨Z329,(R u18 Z1297 18),(R Z2297 u61 61),Z3800⟩,⟨Z558,Z1538,Z2681,(R Z3933 u76 76)⟩,⟨Z917,(R u98 Z1836 98),(R Z3092 u59 59),Z4043⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1181 u95 95) u119 119),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3613⟩,⟨Z377,Z1349,(R u63 Z2396 63),Z3837⟩,⟨(R Z640 u15 15),(R Z1630 u31 31),Z2756,Z3955⟩,⟨Z962,Z1905,(R u126 (R u125 Z3211 125) 126),Z4081⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1213,Z2174,Z3680⟩,⟨(R u1 Z423 1),Z1402,(R u34 (R u18 Z2560 18) 34),Z3881⟩,⟨(R Z721 u80 80),(R u98 Z1740 98),(R Z2883 u55 55),(R Z3997 u109 109)⟩,⟨(R u82 Z1007 82),(R Z1979 u55 55),Z3327,(R Z4114 u109 109)⟩⟩,⟨⟨(R u65 Z239 65),Z1234,Z2223,Z3738⟩,⟨Z491,(R Z1441 u76 76),(R Z2643 u119 119),Z3912⟩,⟨(R u18 (R u1 Z840 1) 18),Z1789,(R (R Z2935 u59 59) u61 61),Z4022⟩,⟨(R (R Z1071 u93 93) u117 117),Z2021,Z3441,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1135,Z2067,Z3572⟩,⟨(R u79 Z335 79),Z1311,Z2329,Z3808⟩,⟨Z573,(R u126 Z1542 126),Z2693,(R (R Z3937 u76 76) u121 121)⟩,⟨Z934,(R u98 Z1840 98),Z3111,(R Z4047 u121 121)⟩⟩,⟨⟨(R u65 Z118 65),Z1187,(R u34 Z2131 34),Z3618⟩,⟨Z389,(R (R Z1367 u31 31) u59 59),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3847⟩,⟨Z671,(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z2779 u62 62),Z3959⟩,⟨Z967,(R u34 Z1922 34),(R u126 Z3221 126),(R Z4093 u117 117)⟩⟩,⟨⟨(R u1 Z205 1),Z1217,(R Z2193 u59 59),Z3686⟩,⟨(R u65 Z437 65),Z1407,(R u98 (R u82 Z2586 82) 98),Z3885⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1751,Z2901,Z4005⟩,⟨(R u82 Z1011 82),Z1985,Z3337,(R Z4119 u117 117)⟩⟩,⟨⟨Z275,(R u29 Z1242 29),Z2232,Z3756⟩,⟨Z515,(R u29 Z1455 29),Z2647,Z3916⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1794 u97 97),Z2969,Z4027⟩,⟨(R u18 Z1082 18),Z2040,Z3488,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1154 u31 31) u55 55),Z2077,Z3578⟩,⟨Z342,(R u82 Z1325 82),(R u126 (R u112 Z2367 112) 126),Z3817⟩,⟨Z590,Z1617,Z2699,Z3943⟩,⟨Z938,Z1854,(R (R Z3118 u123 123) u128 128),(R Z4069 u109 109)⟩⟩,⟨⟨(R u65 Z128 65),Z1192,(R u98 Z2154 98),Z3633⟩,⟨(R Z403 u80 80),(R (R Z1392 u95 95) u123 123),Z2488,Z3858⟩,⟨Z694,(R u34 (R u1 Z1666 1) 34),(R Z2802 u117 117),Z3984⟩,⟨(R u18 Z972 18),(R u98 Z1937 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4103⟩⟩,⟨⟨(R u1 Z213 1),Z1225,Z2200,Z3706⟩,⟨(R u65 Z449 65),Z1414,Z2610,Z3899⟩,⟨Z788,Z1764,(R (R Z2909 u119 119) u128 128),Z4009⟩,⟨(R u29 Z1025 29),(R (R Z2005 u111 111) u119 119),Z3392,(R Z4125 u109 109)⟩⟩,⟨⟨(R Z298 u66 66),(R u29 Z1254 29),(R u112 Z2254 112),Z3774⟩,⟨Z528,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2656,(R Z3922 u76 76)⟩,⟨(R u82 Z903 82),(R u34 Z1800 34),(R Z2991 u62 62),(R Z4031 u121 121)⟩,⟨(R u82 Z1103 82),(R u112 Z2046 112),Z3495,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1176 u95 95),Z2094,Z3593⟩,⟨(R u79 Z346 79),(R u82 Z1332 82),(R u126 (R u112 Z2371 112) 126),Z3830⟩,⟨(R u29 Z626 29),Z1626,(R (R Z2722 u55 55) u61 61),Z3950⟩,⟨Z950,Z1868,(R Z3123 u128 128),(R Z4074 u117 117)⟩⟩,⟨⟨Z158,Z1202,(R u98 Z2161 98),Z3641⟩,⟨(R u1 Z414 1),Z1397,(R (R (R Z2539 u97 97) u117 117) u121 121),Z3866⟩,⟨Z717,(R u98 Z1735 98),Z2872,Z3993⟩,⟨(R u18 Z985 18),(R u98 Z1948 98),Z3317,(R Z4109 u117 117)⟩⟩,⟨⟨(R u65 Z232 65),Z1229,(R Z2218 u111 111),Z3722⟩,⟨Z469,Z1427,(R (R Z2620 u55 55) u59 59),Z3906⟩,⟨(R (R Z801 u15 15) u48 48),Z1777,Z2922,Z4013⟩,⟨(R u29 Z1038 29),(R (R Z2010 u111 111) u119 119),Z3432,(R Z4129 u109 109)⟩⟩,⟨⟨Z310,Z1288,(R u112 Z2266 112),Z3789⟩,⟨Z554,(R u29 Z1502 29),Z2673,(R Z3928 u76 76)⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),Z3071,Z4038⟩,⟨(R u82 Z1114 82),Z2053,Z3536,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4163,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1129,Z2060,Z3543⟩,⟨(R u79 Z331 79),(R u18 Z1299 18),(R Z2299 u61 61),Z3803⟩,⟨(R Z562 u76 76),(R u126 Z1539 126),Z2682,(R Z3934 u76 76)⟩,⟨Z922,(R u98 Z1837 98),(R Z3093 u59 59),Z4044⟩⟩,⟨⟨(R u65 Z115 65),Z1182,Z2117,Z3614⟩,⟨Z378,(R (R Z1363 u31 31) u59 59),(R u63 Z2399 63),Z3839⟩,⟨(R u79 Z645 79),(R Z1631 u31 31),Z2757,(R Z3956 u117 117)⟩,⟨Z963,(R u34 Z1906 34),(R u126 (R u125 Z3212 125) 126),(R Z4083 u109 109)⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),Z1214,Z2179,Z3682⟩,⟨(R u1 Z424 1),Z1403,(R u34 (R u18 Z2561 18) 34),Z3882⟩,⟨(R Z723 u80 80),(R u98 Z1742 98),(R Z2884 u55 55),(R Z3998 u109 109)⟩,⟨(R u82 Z1008 82),(R Z1982 u55 55),Z3328,Z4116⟩⟩,⟨⟨Z249,Z1235,Z2226,Z3739⟩,⟨(R (R Z506 u66 66) u76 76),(R Z1444 u76 76),(R Z2644 u123 123),(R Z3913 u117 117)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1790,(R (R Z2938 u59 59) u61 61),Z4023⟩,⟨(R (R Z1074 u93 93) u117 117),Z2027,Z3451,(R Z4143 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1141,Z2070,Z3574⟩,⟨Z336,(R u82 Z1316 82),Z2336,Z3809⟩,⟨Z584,(R u126 Z1546 126),Z2695,(R Z3938 u76 76)⟩,⟨Z935,(R u98 Z1841 98),Z3112,Z4048⟩⟩,⟨⟨(R u65 Z125 65),Z1188,(R u98 Z2145 98),Z3619⟩,⟨Z395,Z1375,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3848⟩,⟨Z687,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u126 Z2793 126),Z3981⟩,⟨Z969,Z1929,(R u126 Z3222 126),Z4095⟩⟩,⟨⟨(R u1 Z207 1),Z1218,(R Z2195 u59 59),Z3688⟩,⟨(R u65 Z443 65),Z1411,(R u98 (R u82 Z2587 82) 98),Z3886⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1752,Z2904,Z4006⟩,⟨(R u82 Z1012 82),Z1988,Z3339,Z4120⟩⟩,⟨⟨Z282,Z1245,Z2233,Z3763⟩,⟨Z516,(R u29 Z1464 29),Z2652,(R Z3918 u76 76)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1795 u97 97),Z2975,Z4028⟩,⟨(R u18 Z1083 18),(R u112 Z2042 112),Z3489,(R Z4147 u121 121)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1155 u31 31) u55 55),Z2083,Z3579⟩,⟨(R u79 Z343 79),(R u82 Z1328 82),(R u112 Z2368 112),Z3823⟩,⟨Z618,Z1618,Z2707,Z3944⟩,⟨Z940,Z1860,(R (R Z3119 u123 123) u128 128),Z4071⟩⟩,⟨⟨(R u65 Z129 65),Z1197,(R u98 Z2157 98),Z3635⟩,⟨(R Z404 u80 80),(R (R Z1393 u95 95) u123 123),Z2499,Z3860⟩,⟨Z695,(R u34 (R u1 Z1668 1) 34),Z2859,Z3987⟩,⟨(R u18 Z974 18),(R u98 Z1942 98),(R u63 Z3269 63),(R Z4104 u109 109)⟩⟩,⟨⟨(R u65 Z221 65),Z1226,Z2205,Z3718⟩,⟨(R u65 Z450 65),Z1421,(R (R Z2615 u55 55) u59 59),Z3900⟩,⟨Z789,Z1765,(R (R Z2910 u119 119) u128 128),Z4010⟩,⟨Z1027,(R Z2006 u111 111),Z3395,(R Z4126 u109 109)⟩⟩,⟨⟨Z300,Z1259,(R u112 Z2255 112),Z3784⟩,⟨Z532,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2664,(R Z3923 u76 76)⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),(R u126 Z3003 126),Z4032⟩,⟨(R u82 Z1107 82),Z2047,Z3496,(R Z4153 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1177 u95 95) u119 119),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3594⟩,⟨Z349,(R u82 Z1334 82),(R u126 Z2374 126),Z3832⟩,⟨(R u29 Z628 29),(R Z1627 u31 31),(R (R Z2724 u55 55) u61 61),(R Z3951 u109 109)⟩,⟨Z952,Z1872,(R u126 (R u125 Z3208 125) 126),Z4075⟩⟩,⟨⟨Z159,Z1210,Z2166,Z3642⟩,⟨(R u1 Z417 1),Z1399,Z2541,Z3868⟩,⟨(R Z718 u80 80),(R u98 Z1736 98),Z2877,Z3994⟩,⟨(R u82 Z997 82),(R u98 Z1949 98),Z3318,Z4110⟩⟩,⟨⟨(R u65 Z233 65),Z1231,(R (R Z2219 u111 111) u123 123),Z3724⟩,⟨Z471,Z1429,Z2630,Z3907⟩,⟨(R u18 (R u1 Z833 1) 18),Z1778,Z2932,Z4014⟩,⟨Z1039,Z2011,Z3434,(R (R Z4130 u109 109) u121 121)⟩⟩,⟨⟨Z316,(R u18 Z1290 18),(R Z2273 u76 76),Z3791⟩,⟨(R u79 Z555 79),(R u29 Z1503 29),Z2678,(R Z3929 u76 76)⟩,⟨(R u82 Z912 82),(R u98 Z1827 98),Z3085,Z4039⟩,⟨(R u82 Z1115 82),(R u112 Z2054 112),Z3538,(R Z4158 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4165 u121 121),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1130,Z2064,Z3553⟩,⟨Z332,(R u18 Z1303 18),(R Z2300 u61 61),Z3805⟩,⟨Z568,Z1540,Z2690,(R (R Z3935 u76 76) u117 117)⟩,⟨Z924,(R u98 Z1838 98),(R Z3094 u59 59),(R Z4045 u117 117)⟩⟩,⟨⟨(R u65 Z116 65),Z1184,(R u34 Z2122 34),Z3616⟩,⟨Z382,(R (R Z1364 u31 31) u59 59),(R u112 Z2472 112),Z3840⟩,⟨(R u79 Z646 79),Z1643,Z2769,Z3957⟩,⟨Z964,(R u34 Z1911 34),(R u126 (R u125 Z3213 125) 126),Z4088⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1215,Z2185,Z3683⟩,⟨(R u1 Z426 1),Z1404,(R u98 (R u82 Z2577 82) 98),Z3883⟩,⟨(R u79 Z761 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2897,Z4003⟩,⟨(R u82 Z1009 82),(R Z1983 u55 55),Z3333,Z4117⟩⟩,⟨⟨Z255,(R u29 Z1236 29),Z2227,Z3741⟩,⟨(R (R Z509 u66 66) u76 76),(R Z1446 u76 76),(R (R Z2645 u119 119) u123 123),Z3914⟩,⟨(R u82 (R u65 Z862 65) 82),Z1791,Z2965,(R Z4024 u109 109)⟩,⟨Z1076,Z2030,Z3458,(R Z4144 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1151 u31 31) u55 55),Z2074,Z3575⟩,⟨(R u79 Z340 79),(R u82 Z1319 82),Z2338,Z3810⟩,⟨Z588,(R Z1547 u93 93),Z2696,Z3941⟩,⟨Z936,Z1850,Z3113,Z4067⟩⟩,⟨⟨(R u65 Z126 65),Z1190,(R u98 Z2148 98),Z3620⟩,⟨(R Z400 u80 80),(R (R Z1389 u95 95) u123 123),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3849⟩,⟨Z691,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u126 Z2794 126),Z3982⟩,⟨Z970,(R u98 Z1932 98),(R (R u126 Z3229 126) u128 128),(R Z4097 u121 121)⟩⟩,⟨⟨(R u1 Z211 1),Z1222,(R Z2196 u59 59),Z3697⟩,⟨(R u65 Z446 65),Z1412,Z2594,(R Z3895 u76 76)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1754,(R (R Z2906 u119 119) u128 128),(R Z4007 u117 117)⟩,⟨Z1021,Z1991,Z3341,(R Z4121 u121 121)⟩⟩,⟨⟨Z287,(R u29 Z1247 29),(R u112 Z2250 112),Z3765⟩,⟨Z521,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2653,(R Z3920 u76 76)⟩,⟨(R u82 Z901 82),(R Z1796 u97 97),Z2981,(R Z4029 u117 117)⟩,⟨(R u18 Z1089 18),Z2043,Z3491,(R Z4148 u121 121)⟩⟩⟩,⟨⟨⟨Z88,Z1158,Z2086,Z3589⟩,⟨(R u79 Z344 79),(R u82 Z1329 82),(R u126 (R u112 Z2369 112) 126),Z3826⟩,⟨(R u29 Z624 29),Z1620,Z2719,Z3946⟩,⟨Z941,Z1866,(R (R Z3120 u123 123) u128 128),Z4072⟩⟩,⟨⟨(R u65 Z130 65),Z1199,(R u98 Z2158 98),Z3637⟩,⟨(R Z405 u80 80),Z1394,Z2511,Z3861⟩,⟨Z705,(R u34 (R u1 Z1669 1) 34),Z2870,Z3988⟩,⟨(R u18 Z981 18),(R u98 Z1943 98),(R u63 Z3271 63),Z4107⟩⟩,⟨⟨(R u65 Z225 65),Z1227,Z2211,Z3719⟩,⟨(R u65 Z452 65),Z1424,(R (R Z2616 u55 55) u59 59),Z3901⟩,⟨Z791,Z1766,(R Z2911 u128 128),(R Z4011 u121 121)⟩,⟨(R u29 Z1032 29),(R (R Z2008 u111 111) u119 119),Z3397,(R Z4127 u109 109)⟩⟩,⟨⟨Z303,Z1264,Z2257,Z3786⟩,⟨(R u79 Z550 79),Z1500,Z2665,(R Z3925 u76 76)⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),(R u126 Z3004 126),Z4035⟩,⟨(R u82 Z1109 82),(R u112 Z2051 112),Z3498,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1179 u95 95) u119 119),(R (R Z2112 u97 97) u109 109),Z3595⟩,⟨Z353,Z1341,(R u126 Z2375 126),Z3833⟩,⟨(R u29 Z637 29),(R Z1628 u31 31),(R (R Z2726 u55 55) u61 61),Z3953⟩,⟨Z960,Z1882,(R u126 (R u125 Z3209 125) 126),(R Z4076 u121 121)⟩⟩,⟨⟨(R Z164 u2 2),Z1211,Z2170,Z3644⟩,⟨(R u1 Z420 1),Z1400,(R u34 (R u18 Z2551 18) 34),Z3875⟩,⟨(R Z719 u80 80),(R u98 Z1737 98),(R Z2880 u55 55),Z3995⟩,⟨(R u82 Z998 82),Z1958,Z3319,(R Z4111 u121 121)⟩⟩,⟨⟨(R u65 Z237 65),Z1232,(R (R Z2221 u111 111) u123 123),Z3735⟩,⟨Z472,Z1433,(R (R Z2641 u119 119) u123 123),(R Z3908 u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1779,(R (R Z2933 u59 59) u61 61),Z4017⟩,⟨(R u29 Z1043 29),Z2015,Z3437,(R Z4131 u109 109)⟩⟩,⟨⟨Z319,(R u18 Z1293 18),Z2289,Z3795⟩,⟨(R u79 Z556 79),(R u29 Z1506 29),Z2679,(R (R Z3930 u76 76) u109 109)⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),Z3086,(R Z4040 u109 109)⟩,⟨(R u82 Z1119 82),(R u112 Z2055 112),Z3539,(R (R Z4159 u117 117) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1132,Z2065,Z3564⟩,⟨(R u79 Z334 79),(R u18 Z1306 18),(R Z2302 u61 61),Z3806⟩,⟨Z571,(R u126 Z1541 126),Z2691,(R Z3936 u76 76)⟩,⟨Z926,(R u98 Z1839 98),(R Z3096 u59 59),Z4046⟩⟩,⟨⟨(R u65 Z117 65),Z1185,(R u34 Z2125 34),Z3617⟩,⟨Z383,(R (R Z1366 u31 31) u59 59),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3842⟩,⟨(R (R Z669 u93 93) u109 109),(R (R Z1654 u95 95) u128 128),(R Z2778 u62 62),(R Z3958 u121 121)⟩,⟨Z966,(R u34 Z1917 34),(R u126 Z3220 126),Z4091⟩⟩,⟨⟨Z194,Z1216,(R Z2191 u59 59),Z3684⟩,⟨(R u65 Z434 65),Z1406,(R u98 (R u82 Z2583 82) 98),Z3884⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1746,Z2898,Z4004⟩,⟨(R u82 Z1010 82),(R Z1984 u55 55),Z3335,Z4118⟩⟩,⟨⟨Z261,(R u29 Z1241 29),Z2231,Z3745⟩,⟨Z512,(R u29 Z1452 29),(R (R Z2646 u119 119) u123 123),(R Z3915 u121 121)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1792,Z2968,Z4026⟩,⟨(R u18 Z1077 18),(R u112 Z2039 112),Z3471,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1153 u31 31) u55 55),Z2076,Z3577⟩,⟨(R u79 Z341 79),(R u82 Z1323 82),(R (R Z2355 u48 48) u62 62),Z3813⟩,⟨Z589,Z1606,Z2697,Z3942⟩,⟨Z937,Z1852,Z3117,Z4068⟩⟩,⟨⟨(R u65 Z127 65),Z1191,(R u98 Z2151 98),Z3632⟩,⟨(R Z401 u80 80),(R (R Z1390 u95 95) u123 123),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3854⟩,⟨Z692,(R u34 (R u1 Z1663 1) 34),Z2795,Z3983⟩,⟨(R u18 Z971 18),(R u98 Z1936 98),(R u63 Z3235 63),Z4099⟩⟩,⟨⟨(R u1 Z212 1),Z1223,Z2198,Z3703⟩,⟨(R u65 Z447 65),Z1413,Z2604,Z3896⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1763,(R (R Z2907 u119 119) u128 128),(R Z4008 u117 117)⟩,⟨Z1023,Z1997,Z3353,Z4122⟩⟩,⟨⟨(R Z296 u66 66),(R u29 Z1248 29),Z2252,Z3773⟩,⟨Z522,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2654,(R Z3921 u76 76)⟩,⟨(R u82 Z902 82),Z1799,(R Z2990 u62 62),Z4030⟩,⟨(R u18 Z1094 18),(R u112 Z2045 112),Z3493,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1161,Z2089,Z3591⟩,⟨Z345,(R u82 Z1331 82),(R u112 Z2370 112),Z3829⟩,⟨Z625,Z1623,(R (R Z2721 u55 55) u61 61),Z3949⟩,⟨Z948,Z1867,(R (R Z3122 u123 123) u128 128),Z4073⟩⟩,⟨⟨Z146,Z1200,(R u98 Z2160 98),Z3639⟩,⟨Z406,Z1395,Z2512,Z3863⟩,⟨Z706,(R u34 (R Z1729 u2 2) 34),Z2871,Z3991⟩,⟨(R u18 Z983 18),(R u98 Z1944 98),(R u63 Z3273 63),Z4108⟩⟩,⟨⟨(R u65 Z231 65),Z1228,(R (R Z2217 u111 111) u123 123),Z3721⟩,⟨Z460,Z1425,(R (R Z2619 u55 55) u59 59),Z3903⟩,⟨Z794,Z1768,Z2920,(R Z4012 u121 121)⟩,⟨(R u29 Z1037 29),(R (R Z2009 u111 111) u119 119),Z3415,(R (R Z4128 u109 109) u117 117)⟩⟩,⟨⟨Z306,(R (R Z1286 u93 93) u121 121),(R u112 Z2261 112),Z3787⟩,⟨(R u79 Z551 79),(R u29 Z1501 29),Z2671,(R Z3926 u76 76)⟩,⟨(R u82 Z909 82),(R u34 Z1811 34),(R Z3015 u121 121),Z4036⟩,⟨(R u82 Z1113 82),(R u112 Z2052 112),Z3500,(R Z4155 u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1180 u95 95) u119 119),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3596⟩,⟨Z374,Z1343,(R u63 Z2394 63),Z3835⟩,⟨(R u29 Z638 29),(R Z1629 u31 31),Z2753,Z3954⟩,⟨Z961,(R (R (R Z1903 u97 97) u109 109) u117 117),(R u126 (R u125 Z3210 125) 126),Z4077⟩⟩,⟨⟨Z173,Z1212,Z2172,Z3671⟩,⟨(R u1 Z421 1),Z1401,(R u34 (R u18 Z2557 18) 34),Z3880⟩,⟨(R Z720 u80 80),(R u98 Z1739 98),(R Z2881 u55 55),Z3996⟩,⟨(R u82 Z1000 82),Z1965,Z3325,Z4112⟩⟩,⟨⟨(R u65 Z238 65),Z1233,(R (R Z2222 u111 111) u123 123),Z3737⟩,⟨(R Z484 u2 2),Z1438,(R (R Z2642 u119 119) u123 123),Z3911⟩,⟨(R u18 (R u1 Z838 1) 18),Z1780,(R (R Z2934 u59 59) u61 61),Z4019⟩,⟨Z1052,Z2018,Z3439,Z4141⟩⟩,⟨⟨(R u79 Z328 79),(R u18 Z1296 18),Z2294,Z3799⟩,⟨(R u79 Z557 79),(R u29 Z1508 29),Z2680,(R Z3932 u76 76)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1829 98),Z3091,Z4042⟩,⟨(R u82 Z1120 82),Z2056,Z3540,(R Z4160 u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
