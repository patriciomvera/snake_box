import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2536538 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15369683030) (lf 155655) (lf 155655)) (lf 1482805) (lf 972895731106496662) (lf 3359023)) (node (lf 47832447049751) (lf 846779546229620890) (lf 9298167940976408625308) (lf 3342685)) (node (lf 1417385) (lf 14564335817) (lf 1049465172316979368) (lf 123154966773776)) (node (lf 3288702989) (lf 53331750412305) (lf 1693419988130267224) (lf 15435874339))) (node (node (node (lf 1663119) (lf 126458870415456) (lf 1663119) (lf 1663119)) (lf 16443154581) (lf 66526963769369) (lf 3473723)) (node (lf 14698127515) (lf 139100906021037) (lf 12986944728738600452128) (lf 3342697)) (node (lf 88859811120682653817520134) (lf 14698520779) (lf 1941613) (lf 15033171992)) (node (lf 1360113478899384334) (lf 1008921229187940496) (lf 16980484285) (lf 136351119769646))) (node (node (node (lf 43432789794823) (lf 136354877866086) (lf 43432789794823) (lf 43432789794823)) (lf 101167352037526) (lf 121510733439131) (lf 3342661)) (node (lf 17044242358287) (lf 11953940565911115726914) (lf 860261) (lf 3473779)) (node (lf 11342766217) (lf 15906480331) (lf 202317119488048) (lf 123155772080156)) (node (lf 401455) (lf 119861130461395) (lf 3318163) (lf 117660227125306))) (node (node (lf 5570224147) (lf 136901614297257) (lf 123709890977949) (lf 3342673)) (node (lf 18143888220177) (lf 118211393167559) (lf 127008828350631) (lf 3383707)) (node (lf 102816082665643) (lf 114912858300615) (lf 66528306159701) (lf 15033171998)) (node (lf 32439150206995) (lf 16443449557) (lf 3440927) (lf 15704342595)))) (node (node (node (node (lf 4764852231) (lf 136353804124246) (lf 4764852231) (lf 4764852231)) (lf 4094107701) (lf 1777753) (lf 3522863)) (node (lf 31338296188951) (lf 102816283967642) (lf 6510338079) (lf 3473761)) (node (lf 1876141) (lf 15638012041) (lf 59930565173291) (lf 128652524994576)) (node (lf 12684992683) (lf 6510223377) (lf 13872496542763149099064) (lf 100067235512366))) (node (node (node (lf 909820593553129612) (lf 16913268832) (lf 909820593553129612) (lf 909820593553129612)) (lf 30239992635415) (lf 123709622509769) (lf 3350935)) (node (lf 85837127663781805736280084) (lf 1135011022429913260) (lf 1013430876934635680) (lf 3178861)) (node (lf 127005875364007) (lf 15772278987) (lf 139104127639757) (lf 16241279000)) (node (lf 792729753094504590) (lf 63228026200147) (lf 3129438) (lf 113261912113206))) (node (node (node (lf 13892722831) (lf 136355683172466) (lf 13892722831) (lf 13892722831)) (lf 3825655849) (lf 120960977551514) (lf 3342663)) (node (lf 10551960965571011592206) (lf 1745101) (lf 1908965) (lf 3277173)) (node (lf 15637815465) (lf 15906611405) (lf 1666395641519816754) (lf 128653330300956)) (node (lf 3288670225) (lf 5973385299) (lf 3482023) (lf 15369453626))) (node (node (lf 46732801122323) (lf 33539064487979) (lf 121510733389981) (lf 3359063)) (node (lf 2214797329) (lf 117661570236615) (lf 127008761233574) (lf 3506559)) (node (lf 129205167038635) (lf 936862535504150670) (lf 13724918087123332661300) (lf 15704342558)) (node (lf 63225610002451) (lf 1761367) (lf 3178789) (lf 119860592590926)))) (node (node (node (node (lf 13422952585) (lf 15369715802) (lf 13422952585) (lf 13422952585)) (lf 93091568025198314593337364) (lf 66526963769431) (lf 3391797)) (node (lf 32437673631771) (lf 4094124061) (lf 6376054863) (lf 3162467)) (node (lf 30239724216359) (lf 58829979639883) (lf 1630361895557480490) (lf 245784)) (node (lf 15906250925) (lf 123709085573321) (lf 16712016089) (lf 117659421818926))) (node (node (node (lf 13758603405) (lf 15705350250) (lf 13758603405) (lf 13758603405)) (lf 1396146124410372118) (lf 51133398278219) (lf 3473729)) (node (lf 121508719730829) (lf 175925887434800) (lf 106994141352965631956762658) (lf 3441009)) (node (lf 1384489) (lf 5436448843) (lf 1135037413527748780) (lf 10469269532)) (node (lf 96768768655502) (lf 63228026183699) (lf 16913465568) (lf 12214640694))) (node (node (lf 26940249612303) (lf 66524279136281) (lf 53332555817037) (lf 3293515)) (node (lf 2214846493) (lf 1630279) (lf 57731273482279) (lf 3375481)) (node (lf 8560118009301034123400) (lf 1695823) (lf 134706483716275) (lf 286750)) (node (lf 97318524493969) (lf 7852466261) (lf 3162383) (lf 16912957498))) (node (node (lf 17044108140551) (lf 11584825526706189451290) (lf 139103322218653) (lf 3490135)) (node (lf 15033704604) (lf 5973286983) (lf 7047274537) (lf 9663922192)) (node (lf 15772016811) (lf 1712209) (lf 139104664576181) (lf 11677319203)) (node (lf 92487031319405306755432466) (lf 12617996333166656897046) (lf 3309861) (lf 126457662455886)))) (node (node (node (node (lf 1400973) (lf 136354072559706) (lf 1400973) (lf 1400973)) (lf 16443154611) (lf 66526963769429) (lf 3522871)) (node (lf 50029859659795) (lf 11658617006051033448476) (lf 53332555800657) (lf 3424615)) (node (lf 56628003266567) (lf 120410416455883) (lf 129758144512202) (lf 548888)) (node (lf 26941189316623) (lf 123709085524113) (lf 16980549869) (lf 15369355310))) (node (node (node (lf 25840603766799) (lf 2064485) (lf 25840603766799) (lf 25840603766799)) (lf 100617327796375) (lf 12765570287955625000986) (lf 3178821)) (node (lf 8117414157133615939724) (lf 581699) (lf 133056343867619) (lf 3539313)) (node (lf 7046832169) (lf 5436448781) (lf 7047094321) (lf 10469531676)) (node (lf 3288719405) (lf 120410953392339) (lf 3227907) (lf 136351656640566))) (node (node (lf 7674638256168252850316) (lf 8120639529) (lf 12839352759550854397980) (lf 3440975)) (node (lf 53328528793625) (lf 56630687883271) (lf 1612345848116068390) (lf 3187075)) (node (lf 58827831894059) (lf 12322848423588720623686) (lf 134156727894194) (lf 548894)) (node (lf 97318323159184) (lf 14832804051) (lf 3391773) (lf 15033172035))) (node (node (lf 30238650327059) (lf 1414162721943142426) (lf 8265136760400524181660) (lf 3391835)) (node (lf 417827) (lf 14027399367) (lf 108807751456828358694338600) (lf 9664225296)) (node (lf 3288703019) (lf 53331750412361) (lf 9298276040562678857908) (lf 14362001443)) (node (lf 133603213631667) (lf 119311441748119) (lf 3309863) (lf 16913121358))))) (node (node (node (node (node (lf 1161964990027153414) (lf 126458199326806) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 3825639475) (lf 118761685926038) (lf 3408175)) (node (lf 84023517546404981246148614) (lf 103366643826858) (lf 6510338139) (lf 3318163)) (node (lf 1482921) (lf 15638077641) (lf 1117020815994978472) (lf 9664503824)) (node (lf 7315267629) (lf 5436465169) (lf 1693419988130267192) (lf 15704342563))) (node (node (node (lf 1400987) (lf 128657893703776) (lf 1400987) (lf 1400987)) (lf 1499191) (lf 103972048106303450790821912) (lf 3506491)) (node (lf 120409073885339) (lf 139100906021021) (lf 12986944728738332016672) (lf 3359083)) (node (lf 100617059377319) (lf 15772262603) (lf 7315742797) (lf 1875992)) (node (lf 1360112928808026126) (lf 1728595) (lf 16980353213) (lf 16912859182))) (node (node (node (lf 43433863667727) (lf 16913317990) (lf 43433863667727) (lf 43433863667727)) (lf 100617260679318) (lf 120960977617098) (lf 3162439)) (node (lf 10551960966121102983190) (lf 1679561) (lf 893029) (lf 3506547)) (node (lf 15637749927) (lf 14832771277) (lf 1990771) (lf 10469810204)) (node (lf 3288719377) (lf 133055269994707) (lf 3326211) (lf 119859250413626))) (node (node (lf 3422773267) (lf 101717040857256) (lf 139103053766869) (lf 3162451)) (node (lf 2214830105) (lf 127007486189767) (lf 127558852821190) (lf 3408255)) (node (lf 11745468587) (lf 114912858267791) (lf 66528306159669) (lf 827422)) (node (lf 63225878454323) (lf 16443482325) (lf 3473695) (lf 16643981379)))) (node (node (node (node (lf 2617434119) (lf 16913186902) (lf 2617434119) (lf 2617434119)) (lf 3825639445) (lf 53332287348821) (lf 3162419)) (node (lf 48932092846103) (lf 1548349) (lf 6376087639) (lf 3490145)) (node (lf 1876149) (lf 1663051) (lf 1630362445917470794) (lf 136349106503696)) (node (lf 15906218155) (lf 101553310987325458780586000) (lf 16712114393) (lf 102266258800686))) (node (node (node (lf 10537279629) (lf 15435874405) (lf 10537279629) (lf 10537279629)) (lf 1396146674501828646) (lf 136903762043081) (lf 3375425)) (node (lf 85837127663781805736280076) (lf 1135011022027194524) (lf 1859683) (lf 3244397)) (node (lf 100067236446375) (lf 15772377291) (lf 139104127639725) (lf 16643981336)) (node (lf 96768768688294) (lf 63228026216531) (lf 2072825) (lf 117659958689846))) (node (node (node (lf 113811198713999) (lf 16913416306) (lf 113811198713999) (lf 113811198713999)) (lf 3825655833) (lf 120410617757850) (lf 3162443)) (node (lf 1318945) (lf 1876173) (lf 1941733) (lf 3309941)) (node (lf 12416524425) (lf 14832738445) (lf 1666395641519685682) (lf 133051376877596)) (node (lf 401449) (lf 6241820755) (lf 3514795) (lf 126456320278586))) (node (node (lf 14228553877) (lf 33539064487963) (lf 139103053766813) (lf 3408215)) (node (lf 6509830169) (lf 126457663258823) (lf 1908841) (lf 3539327)) (node (lf 15772000427) (lf 114363102478478) (lf 136905641320661) (lf 16241279006)) (node (lf 63225878437907) (lf 48934106587159) (lf 3195173) (lf 123159127523406)))) (node (node (node (node (lf 13423149193) (lf 126458467762266) (lf 13423149193) (lf 13423149193)) (lf 12416622771) (lf 53332287348761) (lf 3408183)) (node (lf 50029859676187) (lf 33539064504349) (lf 6376054815) (lf 3309923)) (node (lf 56628003282983) (lf 12175256455500821782594) (lf 130307900334283) (lf 11677319192)) (node (lf 15906349229) (lf 114912858284177) (lf 16712016057) (lf 119858445107246))) (node (node (node (lf 112710479126669) (lf 16241279077) (lf 112710479126669) (lf 112710479126669)) (lf 101717107957927) (lf 51133398278171) (lf 3506497)) (node (lf 6936696433977169445004) (lf 175925887434784) (lf 106994141370980030466244642) (lf 3457393)) (node (lf 3288670247) (lf 6241755211) (lf 7315726417) (lf 95667980976156)) (node (lf 96218677297294) (lf 102157552558725185994768402) (lf 3162371) (lf 15369420854))) (node (node (lf 6493974569610265067656) (lf 3825639449) (lf 53332555816989) (lf 3342667)) (node (lf 53328528793629) (lf 56630151028807) (lf 56631493189671) (lf 3424633)) (node (lf 1400875) (lf 44535523139599) (lf 134706483585203) (lf 11677319198)) (node (lf 97318457409704) (lf 5973385237) (lf 3211535) (lf 13825065027))) (node (node (lf 30238650343447) (lf 1414163272303001642) (lf 139103053717661) (lf 3539287)) (node (lf 15033704592) (lf 5973352521) (lf 66527500754985) (lf 95667175669776)) (node (lf 15772115115) (lf 53331750412365) (lf 134706483601589) (lf 12214255651)) (node (lf 102816619602099) (lf 12617996333166656798742) (lf 3326245) (lf 128656685744206)))) (node (node (node (node (lf 1663117) (lf 16913219674) (lf 1663117) (lf 1663117)) (lf 12685090997) (lf 53332287332377) (lf 3211577)) (node (lf 50031738740763) (lf 103916399665309) (lf 53332287299617) (lf 3457383)) (node (lf 56628540137479) (lf 129206509478091) (lf 129758144512170) (lf 13825064984)) (node (lf 25841409253391) (lf 1008921229322191048) (lf 16980549853) (lf 126455514972206))) (node (node (node (lf 43432789811215) (lf 2064613) (lf 43432789811215) (lf 43432789811215)) (lf 101167352135846) (lf 12765570287955624935450) (lf 3195205)) (node (lf 8117414155484147122316) (lf 614467) (lf 133056612303075) (lf 3359091)) (node (lf 7046897705) (lf 7315628109) (lf 202317388120144) (lf 113260167282716)) (node (lf 3288719401) (lf 133605092925651) (lf 3260675) (lf 16912924726))) (node (node (lf 5570207763) (lf 8120639513) (lf 123709890978005) (lf 3457359)) (node (lf 2214846481) (lf 98530627489893313900199942) (lf 1612345298024710182) (lf 3219847)) (node (lf 10994520702001000833058) (lf 12322848423588720623630) (lf 134156727763122) (lf 13825064990)) (node (lf 1466419) (lf 16443416787) (lf 3490077) (lf 827459))) (node (node (lf 47830836371475) (lf 103916399648939) (lf 9298167940976811344028) (lf 3440987)) (node (lf 811043) (lf 14564270279) (lf 136904835915977) (lf 113259361976336)) (node (lf 4094009387) (lf 5436465225) (lf 2039929) (lf 14630469667)) (node (lf 102266796671155) (lf 119311441649815) (lf 3162411) (lf 119861129461846))))) (node (node (node (node (node (lf 1543626759) (lf 128657222615126) (lf 1543626759) (lf 1543626759)) (lf 4094074931) (lf 118761685827734) (lf 3457327)) (node (lf 1491095) (lf 103366643826842) (lf 6510338135) (lf 3375457)) (node (lf 1876137) (lf 14027399305) (lf 1925227) (lf 15369109520)) (node (lf 7315365933) (lf 6510223437) (lf 1693419988130136120) (lf 16643981347))) (node (node (node (lf 1663131) (lf 133055940280416) (lf 1663131) (lf 1663131)) (lf 31339772796951) (lf 123709622509781) (lf 3522875)) (node (lf 14698373275) (lf 139100905971869) (lf 15101305049) (lf 3391851)) (node (lf 127005338443943) (lf 129207314800843) (lf 7315742765) (lf 15435874328)) (node (lf 97318524477583) (lf 50033618231379) (lf 139104664395965) (lf 102266795671606))) (node (node (node (lf 9961593105863934074886) (lf 136355146301546) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1515577) (lf 990912328639266970) (lf 3211591)) (node (lf 10551960966121102983182) (lf 1745097) (lf 958565) (lf 3178869)) (node (lf 12416589993) (lf 15906513101) (lf 64329148555315) (lf 15369207836)) (node (lf 3288702993) (lf 133055538430163) (lf 3350935) (lf 123157785346106))) (node (node (lf 5570256915) (lf 136351858458792) (lf 121510733455517) (lf 3293523)) (node (lf 53328528777241) (lf 127008023060679) (lf 127558852821158) (lf 3441023)) (node (lf 129204361732267) (lf 113813078204559) (lf 66528305913909) (lf 1875998)) (node (lf 32439284424723) (lf 14832803989) (lf 3490079) (lf 2064451)))) (node (node (node (node (lf 4764917767) (lf 123159932829786) (lf 4764917767) (lf 4764917767)) (lf 7852204085) (lf 66526426882133) (lf 3277107)) (node (lf 1269787) (lf 4094124085) (lf 6376087631) (lf 3514795)) (node (lf 125356406571176) (lf 50033081294923) (lf 1630362445917470762) (lf 16912613392)) (node (lf 12685025453) (lf 123709085573325) (lf 16712114361) (lf 11677491246))) (node (node (node (lf 11611021453) (lf 15436914790) (lf 11611021453) (lf 11611021453)) (lf 1396146674501828630) (lf 1117015867454554312) (lf 3408193)) (node (lf 121508719730843) (lf 4094107697) (lf 63229100089443) (lf 3285391)) (node (lf 126455515512999) (lf 1053962173398221003) (lf 1135037413930598572) (lf 2064408)) (node (lf 792729753094504590) (lf 50033618214931) (lf 2072801) (lf 119858981978166))) (node (node (node (lf 13892968591) (lf 16913465464) (lf 13892968591) (lf 13892968591)) (lf 8120639543) (lf 1810525) (lf 3195211)) (node (lf 18144022470681) (lf 1876181) (lf 2007269) (lf 3342709)) (node (lf 15637881001) (lf 15906480269) (lf 1666395090623021106) (lf 136349911810076)) (node (lf 401425) (lf 7852433491) (lf 3547567) (lf 128655343566906))) (node (node (lf 1237015) (lf 33539064422427) (lf 123709890928797) (lf 3424599)) (node (lf 6509830161) (lf 126458200129735) (lf 8121032807) (lf 9663873040)) (node (lf 12550791339) (lf 114363102445710) (lf 136905641320629) (lf 16643981342)) (node (lf 92484965266054652776169490) (lf 48934106488855) (lf 3227941) (lf 13825253454)))) (node (node (node (node (lf 1171597) (lf 128657491050586) (lf 1171597) (lf 1171597)) (lf 12685058227) (lf 66526426882121) (lf 3424567)) (node (lf 50031738724379) (lf 4094074909) (lf 6375989279) (lf 3342691)) (node (lf 56628540153895) (lf 12175328513094859710530) (lf 130307900137643) (lf 12214255640)) (node (lf 1433647) (lf 123709085573265) (lf 136904835801273) (lf 123156980039726))) (node (node (node (lf 1171471) (lf 16643981413) (lf 1171471) (lf 1171471)) (lf 101717107957911) (lf 51133398212635) (lf 3522881)) (node (lf 8117288054694580748428) (lf 175925887369248) (lf 133606435250403) (lf 3482023)) (node (lf 3825541159) (lf 6241787981) (lf 7315726385) (lf 100066027552796)) (node (lf 1450033) (lf 102158438002440724053245970) (lf 3187075) (lf 126456051843126))) (node (node (lf 7674566190327676371080) (lf 8120639541) (lf 53332555767837) (lf 3359055)) (node (lf 18144022437905) (lf 56630687948871) (lf 1612345848116297798) (lf 3449251)) (node (lf 58827026571307) (lf 44535523106831) (lf 133605898215603) (lf 12214255646)) (node (lf 97318457409680) (lf 7852499029) (lf 3244303) (lf 14362001475))) (node (node (lf 47830836387863) (lf 1414163272303001626) (lf 139103053652125) (lf 3211609)) (node (lf 319523) (lf 7047094345) (lf 8121032777) (lf 100065222246416)) (node (lf 1053944579064430763) (lf 5436465229) (lf 9150688575524852891828) (lf 12482723875)) (node (lf 133602945179827) (lf 12617996332616565440534) (lf 3162407) (lf 133054732320846)))) (node (node (node (node (lf 1269903) (lf 15033213024) (lf 1269903) (lf 1269903)) (lf 16443187381) (lf 66526963769417) (lf 3359035)) (node (lf 50031738707987) (lf 139100906021045) (lf 12986944728738600517712) (lf 3539303)) (node (lf 88858040197222780681601030) (lf 13893214411) (lf 129758144315562) (lf 14362001432)) (node (lf 1360113478899417126) (lf 1008921229322190992) (lf 16980549821) (lf 128654538260526))) (node (node (node (lf 43433863553039) (lf 128658296356966) (lf 43433863553039) (lf 43433863553039)) (lf 101167352135830) (lf 12765570287405265141786) (lf 3227973)) (node (lf 8117414157133615890572) (lf 680003) (lf 1876069) (lf 3391859)) (node (lf 11879653543) (lf 14027432139) (lf 202317388120112) (lf 117658213859356)) (node (lf 3288719401) (lf 133605361361107) (lf 3285391) (lf 12482797626))) (node (node (lf 1812127763) (lf 94300641405253634983526424) (lf 123709890977997) (lf 3490127)) (node (lf 53328528793617) (lf 98531217785703672605851654) (lf 128108608643271) (lf 3416479)) (node (lf 10994736874783114616866) (lf 12322848423588720590862) (lf 133605831098546) (lf 14362001438)) (node (lf 32439284441139) (lf 14295916693) (lf 3359007) (lf 1876035))) (node (node (lf 30238650327047) (lf 103916399583387) (lf 9298167940976811278492) (lf 3490139)) (node (lf 368681) (lf 15638012103) (lf 136904835915945) (lf 117657408552976)) (node (lf 7315234859) (lf 44535523123217) (lf 66528306077785) (lf 15033172003)) (node (lf 133053122248883) (lf 118211661586583) (lf 3244331) (lf 123159664394326))))) (node (node (node (node (node (lf 2617368583) (lf 133055269191766) (lf 2617368583) (lf 2617368583)) (lf 7852171315) (lf 118211594469526) (lf 3506479)) (node (lf 1753239) (lf 103366643761306) (lf 6510338127) (lf 3440993)) (node (lf 1482925) (lf 15638143177) (lf 59930565173323) (lf 126453501706256)) (node (lf 11879686315) (lf 6510223433) (lf 1693419987324829752) (lf 2064419))) (node (node (node (lf 1663147) (lf 136354475212896) (lf 1663147) (lf 1663147)) (lf 31339772698647) (lf 136903762043093) (lf 3277117)) (node (lf 1286173) (lf 139100905906333) (lf 15101305041) (lf 3457387)) (node (lf 127005875314855) (lf 14698537163) (lf 13429720636300764741676) (lf 15704342552)) (node (lf 96218744414351) (lf 63227757764691) (lf 1139544861982818492) (lf 12214362166))) (node (node (node (lf 11745239183) (lf 16913350762) (lf 11745239183) (lf 11745239183)) (lf 3825655861) (lf 120960977617050) (lf 3293511)) (node (lf 10551960966121102950414) (lf 1876169) (lf 1876195) (lf 3228021)) (node (lf 11879653513) (lf 14027432077) (lf 1666395641519816786) (lf 126454307012636)) (node (lf 401453) (lf 1744981) (lf 3449251) (lf 12483076154))) (node (node (lf 5570453523) (lf 1531963) (lf 139103053766861) (lf 3342675)) (node (lf 6509830173) (lf 127008023109831) (lf 127558852591782) (lf 3473791)) (node (lf 12550774955) (lf 114363102478534) (lf 13724904574675183108148) (lf 15435874334)) (node (lf 63225878470707) (lf 16443416725) (lf 3522847) (lf 117661569302606)))) (node (node (node (node (lf 4765048839) (lf 14630559834) (lf 4765048839) (lf 4765048839)) (lf 7852236853) (lf 53332287348809) (lf 3309875)) (node (lf 17044376608787) (lf 4094124077) (lf 6376087583) (lf 3539297)) (node (lf 1368103) (lf 58829174317131) (lf 1630362445917274154) (lf 10469212184)) (node (lf 11879686285) (lf 114912858316945) (lf 136905641107641) (lf 113261375242286))) (node (node (node (lf 13758505101) (lf 15704342629) (lf 13758505101) (lf 13758505101)) (lf 1396146674501730326) (lf 1794139) (lf 3440961)) (node (lf 121508719763613) (lf 4094042145) (lf 106993846205060452603936802) (lf 3375473)) (node (lf 126456052383911) (lf 1679437) (lf 1067481769849749676) (lf 10469228572)) (node (lf 96768768688270) (lf 63227757748243) (lf 2040033) (lf 123157516910646))) (node (node (lf 1187857) (lf 66524279136297) (lf 53332555817045) (lf 3244363)) (node (lf 18144022470673) (lf 125358554317000) (lf 1892455) (lf 3252619)) (node (lf 15637749897) (lf 8707854109071898132620) (lf 134706483716307) (lf 16912711708)) (node (lf 97318524526737) (lf 6241853525) (lf 3383707) (lf 136351925076026))) (node (node (lf 17044108140563) (lf 32439015923739) (lf 123709890863261) (lf 3473751)) (node (lf 123705863938193) (lf 5436416071) (lf 7047274569) (lf 85771570872336)) (node (lf 129205167055019) (lf 113813011087502) (lf 139104664576213) (lf 2064414)) (node (lf 92487031301390908245950482) (lf 12617996333166656897094) (lf 3260709) (lf 15369617486)))) (node (node (node (node (lf 1269901) (lf 133055537627226) (lf 1269901) (lf 1269901)) (lf 12148170901) (lf 66526426882073) (lf 3506487)) (node (lf 32437673615379) (lf 4094009373) (lf 1843297) (lf 3359079)) (node (lf 56628540203047) (lf 12175328519691929477186) (lf 129207851638955) (lf 12482723864)) (node (lf 26941189349391) (lf 123709085556881) (lf 1121530463204868280) (lf 11677769774))) (node (node (node (lf 17043571204103) (lf 16644874360) (lf 17043571204103) (lf 17043571204103)) (lf 101717107859607) (lf 12765570287955625001034) (lf 3547567)) (node (lf 8117414157133615939732) (lf 175925618933792) (lf 128658297356515) (lf 3506545)) (node (lf 3825606697) (lf 7315529805) (lf 7315529777) (lf 102265050841116)) (node (lf 3288719405) (lf 102158438020455122562727954) (lf 3195139) (lf 128655075131446))) (node (node (lf 7674638247921714299016) (lf 3825541145) (lf 53332555702301) (lf 3408207)) (node (lf 2214846489) (lf 56630151012359) (lf 1612345848116297766) (lf 3473785)) (node (lf 58827831877675) (lf 43435743043599) (lf 134156727894226) (lf 12482723870)) (node (lf 97318457376912) (lf 14564368595) (lf 3211543) (lf 14630469699))) (node (node (lf 47832447000599) (lf 1414163272302936090) (lf 9298167940976811344076) (lf 3359067)) (node (lf 352291) (lf 7047159881) (lf 8121032745) (lf 102264245534736)) (node (lf 1417261) (lf 44535523155985) (lf 9298262528114529304756) (lf 13825064995)) (node (lf 133603213615283) (lf 119311441748167) (lf 3211559) (lf 136353267253326)))) (node (node (node (node (lf 1400975) (lf 15369764960) (lf 1400975) (lf 1400975)) (lf 16443220149) (lf 53332287234073) (lf 3391803)) (node (lf 12550643867) (lf 103916399599773) (lf 12986944728738600517664) (lf 3309929)) (node (lf 88859811084653856798556166) (lf 129207314784459) (lf 129207784521898) (lf 14630469656)) (node (lf 1360113478899417102) (lf 1008921229322158224) (lf 16980484317) (lf 133052584837166))) (node (node (node (lf 25840603750407) (lf 133056342933606) (lf 25840603750407) (lf 25840603750407)) (lf 828762948696850582) (lf 121510733439179) (lf 3293509)) (node (lf 18144022421519) (lf 811075) (lf 827491) (lf 3424627)) (node (lf 12416524455) (lf 14832738507) (lf 202317387923504) (lf 119857237147676)) (node (lf 3288719377) (lf 133605361377491) (lf 3293443) (lf 113262180548666))) (node (node (lf 3422740499) (lf 136901614297269) (lf 139103322218715) (lf 3539279)) (node (lf 6509830175) (lf 98531217821732469624815622) (lf 128108608413863) (lf 3359103)) (node (lf 10994736881380184383522) (lf 12322848423038629232654) (lf 2007157) (lf 14630469662)) (node (lf 63225610018867) (lf 14832836821) (lf 3408159) (lf 15435874371))) (node (node (lf 47830836371463) (lf 102816351084699) (lf 9298154428528259072156) (lf 3244381)) (node (lf 10773348927599370633250) (lf 13490512009) (lf 136904835670185) (lf 119856431841296)) (node (lf 4094042157) (lf 6510223439) (lf 66527500640313) (lf 1876003)) (node (lf 133053390684339) (lf 118761685926086) (lf 3309867) (lf 14362124374))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e52427c3bf07fd 0x149a428c7010386 0x70437948538986 0x60c2934855839a) (w 0xd6242bc53b0a82 0x215a42cc37f090e 0x135242bc53b0986 0x100a42dc2b9057e)) (q (w 0x135a42ec23d0aa6 0xb3a42fc0f501f6 0xbe41b548618602 0x21542a0486386de) (w 0xe40cf48658d66 0x21a6370869690cf 0x18ac435c6e10bb9 0x2084276882690db))) (q (q (w 0x21c6210872490df 0x1b84315487389da 0x30c43682b490eb 0x120c06f809b0522) (w 0x20643b687cf0e9a 0xe3c42a886f10e6 0x5cc00c836b0176 0x1474035801f0046)) (q (w 0x30a439c06d0636 0x120c06f88778136 0x21e640c876d0f9e 0x21e421084d50e49) (w 0x21ec26a882090f7 0x1abc2f185cf0d2e 0x215443285410b92 0x7c1b5837102e6)))) (q (q (q (w 0x21962d585ad00da 0xe3c43dc01f06d5 0x12ac2d5887310ca 0x16b418d851d0a32) (w 0x21ce1c7836a90cb 0xadc31ac5cd0c69 0x2104438882090fb 0xadc2e5863290e3)) (q (w 0x5c4432487f8bca 0x14642a784030886 0xb84167831b0a3a 0x166426682d105ce) (w 0x15c42b7859d0b36 0x23414248658812 0x173c2ee80c310f2 0x92c0e682b70c56))) (q (q (w 0x1cac385848301be 0x220640c87b90eda 0x18bc441c6d50da5 0x221e1948518910b) (w 0x102443283ff0a9e 0x73415b48658b32 0x222e04d87c49113 0xffc446c3010859)) (q (w 0x16ac28c83670a9e 0x223e2b785990b5a 0x223a448c4b509c5 0x1b84300488f8652) (w 0x1b4c36a86869127 0x122425148958946 0x7342a0489781be 0x225c3b386f109da))))) (q (q (q (q (w 0x162244cc6870d62 0x1d9c38884ed04b6 0x226e27685808b13 0x226c409809b0f95) (w 0x1774061808d050a 0x122444b86850b9e 0x171c369858901be 0x1a12440c8811132)) (q (w 0x225c063889d90d6 0x1c943b3848301d6 0x7043a9489f9026 0x226444b85410096) (w 0x1b4c2e386870d62 0x16a244cc4ed1136 0x22862e586e98dd2 0x229606388a38bca))) (q (q (w 0x16a2453c0df0912 0x22ae2e788a98dbe 0x162424188ad8da2 0x1626453875f0eda) (w 0xdac1b8838f1101 0x100c0368589006a 0x225a2c4c443085a 0x1db443c8881913a)) (q (w 0x1a1437086de914f 0x22c625188af8b52 0x1354459c8690da1 0x187245ac4ed1136) (w 0xe24378461d8dc2 0x16ac2af8588916f 0x166c173859d0b5a 0x133417082cf0636)))) (q (q (q (w 0x22e62e4869a8b13 0x4fc11e48bb89b6 0x4340b2812c917b 0x596121823d027e) (w 0x1c1a440c8810185 0x1e6c3b3889f0072 0xdc41c788a7116a 0x1b400f817106d6)) (q (w 0x157c2c4817302ca 0x147417382d10b56 0x110c2cc85190956 0xb84167831b0b36) (w 0x22d44104165899a 0x153c2a88165104e 0xb3c18d85190956 0x223c16882e705c2))) (q (q (w 0x16ac2af84cd10ca 0x15c42b785990b5a 0x16262cc888682cb 0x1802432c8ad1135) (w 0x108438e488790ea 0xdba44fc89b111f 0x22b444f48a7803e 0x22fe1928442913f)) (q (w 0x230612688ad0b05 0x22fc3fd8483113d 0x162425a854f1006 0x157c0b288090ffa) (w 0x5962cd85ad0b56 0x1da41b88421112d 0x16261fe83670e4e 0x10141b884091131)))))) (q (q (q (q (q (w 0x1364168836f06ce 0x13b42678243021e 0xd407580c69133 0xff41b787270ed2) (w 0x177434b889900da 0x2266122823c8bbb 0x1a1436885890b06 0x162627685dd0b9e)) (q (w 0xd9c09383030a05 0x20f417384e909c6 0x21142af84cd0b12 0x16262d688230b56) (w 0xc0c2eec1430a05 0xb9c27484e306ce 0x23043db489f8b56 0x13b42af855d0b12))) (q (q (w 0x227c41e85ab108a 0x208c24184cd100a 0xd9a2c4c5ad02ca 0x23061ff888d911a) (w 0x230e44d84210e4d 0x113c3b480df093d 0x215c1c382c10832 0x1a442da86390d52)) (q (w 0x1a1c35884d50966 0x1b4c2e785c70d2e 0xb3c19788c30da2 0x154c46082d105c2) (w 0x150c2af84830b12 0x20bc3f087830ade 0x211427685ad1046 0x201444f883d0b56)))) (q (q (q (w 0x110a2c4c165099a 0x162440a86b1877e 0x16260b288050b36 0xdb442bc33d10c1) (w 0x23061ff8021113f 0xb84461c31d059d 0x15bc26688c1118b 0x231e2c48165100a)) (q (w 0x150436f86e10d5d 0x20f4464c4ed0b52 0xc0c38484e3039a 0x841b683710726) (w 0x120c462831d059e 0x162446383bf102a 0x16ac422856f099a 0x59440285ad1046))) (q (q (w 0x2316010836c8b13 0xb9c1ff88c11119 0x20142c484b70a9e 0x16b42d584cd02ca) (w 0x6843ce41658ade 0x1edc273810f0252 0x160441e824d09d6 0x1804369889b0b0a)) (q (w 0x1a1434385cf0b8e 0x162607681cd0946 0x18061c78393059d 0xd41b885890e12) (w 0x157c266836f06ce 0x4340bb80fe8b13 0x9042e081270be2 0x13d416087b70c7e))))) (q (q (q (q (w 0x4ec122824d04aa 0x16041d2806d107a 0xfbc1f9889b0b0a 0x173c2e386690da6) (w 0x3b425186850d0e 0xb3c197838f0e12 0x157c266837105f2 0x104441787e10f06)) (q (w 0x225a0bbc2d1090a 0x12142088769115e 0x223612d87268b83 0x22a42e7862b056e) (w 0x1e743b481c101be 0x17041c487090096 0x20542c4817706d6 0x15c42b7859b0886))) (q (q (w 0x12142d588450822 0x5de0b285ad1046 0x157c368888d0b09 0x20f417188c28b83) (w 0x1a4425988b5111b 0xe1416086390b6a 0x150c2af84cd070e 0xb4441787e10f06)) (q (w 0x1b4c44d888c9153 0x22a425186870b8e 0x173c33483ef074a 0x15bc2af84cd0b82) (w 0x12142d588450822 0x5dc0b285ad1046 0x37c3b445c185a2 0xc9c40a85c10da7)))) (q (q (q (w 0x17060bb85ad1046 0xe4c38480ed1161 0xc741b682cf06e2 0x5dc2e084cd0042) (w 0x16ac42284110ade 0x5942d68823090a 0x173c34284a282ef 0xdac33480df06e2)) (q (w 0xb4400e83ef0ed2 0xf0419385890892 0x104424281770746 0x16b42d588451046) (w 0x5941f4856f0b36 0xdbc43182ec82ef 0x146400f84b50b13 0x179a2cdc3290a3a))) (q (q (w 0x1b3c35545c18b9a 0x3fc29385ed0b9f 0x149c2e7863c8bcf 0x5bc0d945278582) (w 0x223608b819c8b9f 0x1f12454c25b0e49 0x224c35748c1850e 0x231e20b87209187)) (q (w 0x5da465c1f90505 0x16640b283e90b36 0x5de0e082b682cb 0x178a2c2c8ad0b09) (w 0xdba2cdc6050d6a 0x1b411e48cd85a2 0x136c0878242919f 0x234e04d80c491a3))))))) (q (q (q (q (q (q (w 0x112244fc89f06dd 0xc9c46ac36f003a 0x139c0a6823a91af 0x12243af48d9824e) (w 0x123c3b048db8906 0x67a46dc8db101a 0x36c38048dd82b2 0x104445848df81be)) (q (w 0x23863e087c50f9e 0x128c471c57f0a81 0x18ac34286af056e 0x239e1ca836c91cb) (w 0x7bc2f486d90c15 0x934115460b81fe 0x87610e857891d3 0x23ae17c83010809))) (q (q (w 0x18aa476c21303f5 0xf5c42b48ef8c3a 0x23c609484e490af 0x31a479c5ad0e59) (w 0x1a2a47ac2b510da 0x23e631988f78d1a 0x1ad432d48fb8942 0x1976346865c8cb7)) (q (w 0x171c30a48fd8c0e 0x185644e84a08b8f 0x19da47fc48b0ebd 0x240634286778dc2) (w 0xad2481c6dd0c3d 0x171432048fb91f6 0xb3a482c5f30582 0xb9c1b349078722)))) (q (q (q (w 0x241e22e89069213 0x1122372c6e50b51 0x1812485c4670632 0xe34167490d8b92) (w 0x1dbc249880a921f 0x1d6c24987e69223 0x1254248875c9227 0x18d415a44919226)) (q (w 0x185e2e586169227 0x19b248ac5e5045e 0x24662f089178daa 0x178248dc6e10cd1) (w 0x185c118491d8b8e 0x1ad4373491f8bca 0x18162d486051243 0x173430449238342))) (q (q (w 0x1eac12688088c13 0x249e0948242924b 0x1ee2494c467059d 0x24ae3d787ab0822) (w 0x209a2e5c5cb0bc9 0x17aa2f2c7af049a 0x186e07f861b0db6 0x17bc0f885bd0c19)) (q (w 0x24b6400810c8b7b 0x432497c6390581 0x17142f949319076 0x82c32085c581fe) (w 0x1340d945f38582 0x8cc00e81b29267 0x8ce0b082870506 0x1d8249ac3270891))))) (q (q (q (q (w 0x156249bc493090a 0x24ee2638939899a 0x24f614280230505 0x1f0249fc8f90569) (w 0x6aa4a0c7c5090a 0x5bc28e494382de 0x251e2d68720928b 0x111a4a4c4b50a35)) (q (w 0x1b8432a494b88be 0xd744a6c6850cab 0x254636e8678929f 0xb841b6466b8cd6) (w 0x255632d85e292a7 0x255e1b6802106cd 0x25663c784950ea5 0x1fea47fc8ff0eb9))) (q (q (w 0x23fe47f8493091e 0x139a4adc3270885 0x4a40d9495d8252 0xbb44b0c02712bf) (w 0x258e026836d06d6 0x20fe41f83ab1025 0x1b7a4b2c2910e9d 0x21d62d482b510ea)) (q (w 0x31a4b3c4ed09b1 0x186c12e487f90fe 0x12243ae425d906a 0x1d9a30dc9370ffa) (w 0x1da249bc8210912 0x25ae3b58969895a 0x20944b6c4ad1045 0x207a4b5c96b0912)))) (q (q (q (w 0x20324b7c7650912 0x155a4b8c7410126 0x6ba4b9c4c7099a 0x31a4bac04d02da) (w 0x1aca4bbc1a10b36 0x147425d49798b92 0x10443d0497b804a 0x64c28e497d8f22)) (q (w 0xd14298497f8312 0xb241d049818996 0x1b843514983858a 0x1afe36a86be8d47) (w 0x261600c801f00a5 0x184a35dc6e10d75 0xa12309c6bd0dba 0x1c724c3c2130436))) (q (q (w 0x1b642d9498981d6 0x3fc00185e91317 0x1af24c7c155131b 0x5640d146bd8dba) (w 0x264e08784da9323 0xad24cac25b0e41 0xa4cbc19f110e 0x1c722d9c5b50b66)) (q (w 0x93439545b584b6 0x23bc13b49998496 0x1f3c0ac87a09337 0x267e1268788933b) (w 0x1c42200c2d10801 0x173431249a184a2 0x12e626384b88b9b 0x8c312c0250a3d)))))) (q (q (q (q (q (w 0x2696192836e9347 0x269e00f80210a3d 0x18c24d4c24d056d 0x12243ad45c98b92) (w 0x12543b049ab890e 0xc944d5c9ab0fd6 0x5bc0d749ad91b6 0x17262e486b2935f)) (q (w 0x26c638884890e41 0x26ce3d784890ea9 0x1c824dac1e70a99 0x118c49449b78496) (w 0x1d4a4dcc4431253 0x1da24ddc7950912 0x1a9a4dec8230912 0x6340d746a78d6a))) (q (q (w 0x4f40d749bf8312 0x270e0f382749383 0x9ca352c6dd0d49 0x230c0cf49c58b9a) (w 0x198e36c86629187 0x1b6432549c78c72 0x241e22d89068c97 0x1aba4e4c3250895)) (q (w 0x109416749cb9236 0x2736203840305c2 0x101c20182fb05d5 0x27461df844a939f) (w 0x4b234cc6d50d31 0xb9c1b748bd917a 0x275600e836a93a7 0xb3a4ebc45d059d)))) (q (q (q (w 0x23ac20189d987be 0xb841b349db8686 0x277e17d840293bb 0x7624f0c33f088d) (w 0x215c20249e3820e 0x109421482ce90af 0x279e0ed824293cb 0xb3a4f4c10104c9)) (q (w 0x116c4eb49eb87b2 0x75c08081d493db 0x75e1b083fe83ab 0x143a1b0c55f0b05) (w 0xe4448749ef8d4e 0x230e461853e8723 0x90a487c13f0259 0x262c31c49f1917a))) (q (q (w 0x263231cc2c10006 0x15620eec1dd03ca 0x7e4121498b8956 0x27d60fc828893e7) (w 0x1e4a482c90501fd 0x12da4fbc7910916 0xbec17444b7898e 0x24fe49f849e93f3)) (q (w 0x11ee23d82c908f9 0x1ada23ec3890945 0xefc20146b78d1a 0x27f61f1855693f7) (w 0x101a4ffc32506cd 0xe437a49df93be 0x16f407f4a018f12 0x27864f0844a8b7b))))) (q (q (q (q (w 0x280e24980750185 0x12e2502c1f90ab9 0x1b742ef4a0789c2 0x282e457849e9413) (w 0x10dc506c9510dc5 0xc3431c4a0f8b52 0xc0c17c84e6861b 0x111c01284429423)) (q (w 0x8642a985749427 0x1444137854c8aeb 0x19e6504867884df 0xe961d683a50c71) (w 0xeb618880930875 0x282610c821f0505 0x161a50ac0910185 0x22562768421112a))) (q (q (w 0x285e41485ab104d 0x286637680cf0e1d 0x6ca50dc2e7080d 0x16b415549c19382) (w 0x275601289d4943b 0x287e21c8901093d 0xc542e186290ca5 0x7e43c54a218006)) (q (w 0x1c4c12d85869447 0x289e2948518944b 0x22b42c34a298636 0x1a2e35b868a9457) (w 0x156235bc31910e5 0x15ac2814a2d83f2 0x185e30b8670945f 0x8b2518c28b050d)))) (q (q (q (w 0xdfc29d4a33923a 0x28de06c8752946b 0x128a51cc17313e9 0xdfc2514a3b86f2) (w 0x16a436f86e10d0a 0x28f609e812c8dbf 0x16a251fc8a310ed 0x28fc3c546e38dc6)) (q (w 0x10843894a418ea6 0x2916345853a9487 0x1c4a320c6410581 0x3ac38940898112) (w 0x292620b8712948f 0x16ac29881010a01 0x156c20182350b2e 0x292e164856b084e))) (q (q (w 0x1d4c24780d91481 0x2936255851e9483 0x99428f85510475 0x14c4080816b025a) (w 0xb243cc85730ade 0x2286450867c8ae7 0x287c2288a21087a 0x170c3148667076a)) (q (w 0x364038806f0006 0x1dc43c687131482 0x120c1f483c70a0a 0xd443c587530136) (w 0x16a4490869a943f 0x123c34dc4ed09aa 0x27941ff82d10ea6 0x287a490c79b0f32)))))))) (q (q (q (q (q (q (q (w 0x7e449087951486 0x15cc2ab855b0956 0x150c3cc8a4b0f42 0x14042cb45738592) (w 0x24860fd88ed0206 0x40428082630b2d 0x24840fb85ab0a62 0xb242b584270ab6)) (q (w 0x22d40c58a4c84c7 0x160a45ac7990a62 0x1a5c37086d1133e 0x62c28f84ab09aa) (w 0xffc168853109da 0x1e642af83e10ade 0x161a34bc79b0592 0x1e6c27684d51166))) (q (q (w 0x94420382d11167 0x1e242048713010a 0x248634b85570956 0x1ad4373c6e70b51) (w 0x1a6e34d879a943f 0x1e2438982511165 0x248452183ff05a2 0x1e8434b85570956)) (q (w 0x1e4c2b9879904c6 0x1e5404289cc84c7 0xb243cc857304c6 0x1241d042638f26) (w 0xd9c1b782c90b5e 0x287c359457385da 0x1e8427686978a76 0xbb41b383710ae6)))) (q (q (q (w 0x1e6c290826313ee 0x123407586de84c7 0x10244f287950e26 0x15ce164879907fe) (w 0x1c4a3c4c5ab0f45 0x1a3433848b38826 0x157c2b788b48ce3 0x12ac34d48b58592)) (q (w 0xb5424688b50aae 0x15cc3c887890f42 0x1e4c131878f05d6 0x1e243d08a490f36) (w 0x1e3c17585730f22 0x1baa131c79304c6 0x15ce2d482790b9a 0x98c22184630f45))) (q (q (w 0x1a6e194878e84c7 0x144c2ab856f0f45 0x18dc30c426384c6 0x16a411686eb0a27) (w 0x18de0758a0a8c33 0x25f245ac8b30f21 0x1a2c24e49218b56 0x8e409549cd8a76)) (q (w 0x287e25a8a2f09ca 0x100c50f81010a61 0x15741f087990592 0x98c25a85570ade) (w 0x138c19482e8943f 0x62c5178a418a3e 0x8c2517c4b50202 0x28bc2984a4b8a26))))) (q (q (q (q (w 0x15bc3cc82c9143e 0x98e13184b50aae 0x1bca50fc2eb07fd 0x14406581b500b2) (w 0x1243794051806a 0x29361768366945f 0x374250889d0189 0x1d4c379809b0712)) (q (w 0x120c1b580350092 0x1b74371478b8f16 0x293e29487a2913b 0x1e641318a51859e) (w 0x294e3cc8a5084c7 0x1394093817303f5 0x240648084a094ab 0xb5429d89cb07dd))) (q (q (w 0x22425149cb86fe 0x19bc344858707e2 0x14ec35986b50dae 0x272c3c78a4d06e2) (w 0xb3c1dd879112fa 0x1e243d084ed149e 0x98c1d185210f32 0x2263ca84830f36)) (q (w 0x25f427689cb0d35 0xe8c29087890f42 0xb3c1dd87910906 0x1e6c13187990682) (w 0xd72044c7950112 0x1964251853f00a2 0x1b8436a86850d5e 0x12141f786690cda)))) (q (q (q (w 0x30a028c8b306fe 0xe8c02844858102 0xd34526878f05aa 0xb3c3ca8341068a) (w 0xefc3c88799077a 0x1e6c13180890f26 0x1c4a028c5af0a42 0x1b44512408984b6)) (q (w 0x19661758404869b 0xb3c1dd83291499 0x19b63cc8a4f04c6 0x29241f7891b0699) (w 0x13b4336878f05aa 0xef41dd89f70f22 0x1e845278799059e 0x98c1d1879b00a2))) (q (q (w 0x19b62d687a2869b 0x148427683710d2d 0xef41dd89f7069a 0x98c3cc8a4f059e) (w 0x1463cd80510f42 0x9021a6c4ed09a9 0x245c1f84697828a 0x49c272469b8d0e)) (q (w 0x156236bc4fd0dab 0x11224e5c56d03ea 0xd041a4851f0046 0x12d44fbc3bd059e) (w 0x18f41604a498f26 0x27de4fb87928c7b 0x29361bf88af0939 0x4040c585031481)))))) (q (q (q (q (q (w 0x13940fa812a9483 0x2952527c503021a 0x127252ac103096a 0x1e2c37083710d0a) (w 0xb441f781730cd2 0x293c52a814309d2 0x12d428f84830f32 0x1e2e17484e2893b)) (q (w 0x1e3c1bf89cd09d6 0x2734194849c939b 0x1e4424183a30a42 0x29041ed855912fa) (w 0x1e241318a530776 0x12763cc8051096a 0x2d434280cb0945 0x8c00c86e106e2))) (q (q (w 0xfbc00f866906d6 0x29540a184e905a2 0x293c19484b50a3e 0x19bc1f74669896a) (w 0x13a435982d10d6a 0x13ac28181430a76 0x19a43c7837f0f16 0x290424e84530e66)) (q (w 0xf643c8897d0ab2 0x294c1dd83dd07b6 0x98c1d185210f32 0x120c3c48051096a) (w 0x138c2ee84e8893b 0x98c24e8a488bbb 0x187a24ec79900a2 0x19a613b861f913a)))) (q (q (q (w 0x98c3cc83bb14a1 0x1ad610f82848d67 0x1acc21783c104c5 0x29042d685308dc3) (w 0x1e5435986e10592 0x1443cc84b5093a 0x98c3cc89f70f12 0x8f2028c051096a)) (q (w 0x26c13c42638b1e 0x14060a18500893b 0xffa2c7c09b0875 0x18fc16046b3885a) (w 0x1b8643d851c8c7f 0x155c2ae82190af1 0x60e0c18526913b 0x128a4e3c9c70581))) (q (q (w 0x1a3433e494f929e 0x2736052844a8cfb 0x1e6a4fbc0810459 0x109450f4a4190ca) (w 0x293e01385189493 0x187c13a4a518a36 0x16a450684388c3f 0x22fa529c095141b)) (q (w 0xb5442c4a5588b6 0x2966275858094af 0x293a52dc2e707fd 0x312527c949096a) (w 0x92c15b4a5d8076 0x15de266857694bf 0x15e210ec4cd0439 0x132c2974579899a))))) (q (q (q (q (w 0x140e26485028a5f 0x14b2298c4cb0a61 0x13342ba452d8996 0x57607b815c8aeb) (w 0xb7a2b3c4c50acd 0xaec18b42df8572 0xc5615d8314862f 0x57a189c2bb0625)) (q (w 0x130427c415f81ee 0x15a6262856889f3 0x7ba0f8c0f903e1 0x3e40f641ef81f2) (w 0x47607a811c83db 0xeca1dbc2bd076d 0xaf41da43b3857a 0x56e07b815a876b))) (q (q (w 0x47a090c0f50241 0xae416e411f81ea 0xb6e15c82da85bb 0x12ba258c0fb0961) (w 0x3ec25944af81f6 0x21de24788768967 0x972305c0f90c15 0xaec510425d8f0a)) (q (w 0x263e07b898e9443 0xe92186c2bb0619 0x122444043a5857a 0x16fe2df80029103) (w 0xa2e1c5c30005 0x16e400145b78b6e 0xe2dd80028b73 0x3fa2ddc5e901fd)))) (q (q (q (w 0x17b407f45e98bd6 0x17b62f780fe8bd7 0x84207fc5f101fd 0x18ec16042118c22) (w 0x16a637585a88583 0x8422ecc6dd0bb1 0x1a342ed42118dba 0x17be36c86908bb7)) (q (w 0x17422f8c6d90c85 0x1b642fa45d18db2 0x17ee36c85fa8beb 0x16da308c6db0c99) (w 0x1b6c2f445b78db6 0xb0636d82c08bd3 0x16e231dc6cf0d8d 0x1b3c2f545b98d9e))) (q (q (w 0x18f6367863c8bd7 0x17b2001c6ad0005 0x1a0c32345ed8d5a 0x191e34186508c87) (w 0x16fa326c6830cc9 0x1a0c31f45bf8d06 0x170e31485c28c7f 0x12ba258c2bf0961)) (q (w 0xafc25944af857e 0x12c625f84b08967 0x12ca257c4bf095d 0x131c25d44b3897e) (w 0x15d61ed85748977 0x1212297c3450a5d 0x8c4bd44858926 0x19464a088e08c53))))))) (q (q (q (q (q (q (w 0xaca32bc9510cad 0xc4450746658522 0x1a36455862a8d07 0x183a2e4c5c90a7d) (w 0xc8422446918b7e 0x1b1e1ec89fc8d5b 0x1b3e2ac83db0ab9 0x1d4a36cc9550189)) (q (w 0x1a3415b46db818a 0x1bae45083ac8dbb 0xad22e4c5c90569 0x170c33348e1836a) (w 0x25ee12c860a9283 0xd6a451c8a30185 0x1b6601d83830db2 0x22624c5c1db1315))) (q (q (w 0xe8c223489983b6 0x18d415949fd811a 0x22604482b2941f 0x14c2530c68d0565) (w 0x299628f8a638316 0xc32467c1db119d 0xee45094a6780f6 0x170c32482dc94d3)) (q (w 0x29b6046844894d7 0x2f2537c3a30805 0x1e6408640bd80d6 0x271e4e383b494e3) (w 0x11ce2398475059d 0xaca23ac3a3086d 0x291c2514a7381d6 0xb441d183fe94eb)))) (q (q (q (w 0xffa53bc859086e 0x290c3d04a79878a 0x29f617284e294f7 0x146253fc4b51139) (w 0x8342b34a81896a 0xeec2ab420d8b0e 0x8342c04a838ade 0x2a162b88558841b)) (q (w 0x1aca044c28b0111 0xccc1ac4a878a9e 0x142e14a89866a 0xcac2244a8b86ba) (w 0x8940f64a8d8142 0x18f433f8458951f 0x151c03383b28cff 0xefc5094a918a92))) (q (q (w 0x29d254ac44d1527 0x29d637488f706fe 0x60a54bc2fb0859 0x13b429d85410676) (w 0x2a6616884048307 0x2a6e19d83330a15 0x29d63d08a4314e9 0xffa350c5c50d41)) (q (w 0x23e424f4a9d85ca 0x13a417e84e4953f 0x1a6e34d849e9543 0x7f2551c21f0af1) (w 0x2a961448287042a 0x156230ac6150185 0xa1a553c57103ee 0x2aae0b98aa9813e))))) (q (q (q (q (w 0x138a556c62b056d 0xc2c23a4aaf85a2 0xb141728a7888eb 0x2ace0368a6e9563) (w 0x8ea55ac30b0891 0x17143664ab783f2 0x29d433687949573 0x11a423282ce94eb)) (q (w 0x147c1a48a6288cb 0x17f40ae44698a32 0x22bc2504a638bd6 0x152a55ec37f1577) (w 0xdfc2504abf83d6 0x2b0e09584e49583 0x90c120821303fd 0x29d63c48a74958b))) (q (q (w 0xfd2563c245056d 0xb3a564c3af00f6 0x29f2565c42b084e 0xd0c4304a7d89f6) (w 0xc7c513486187be 0x7f60fe8282863f 0x289e2dd85fb02b5 0x2b3637286bf0a8d)) (q (w 0x138a567c03b10fd 0x87c2bb4ad189d6 0xa941538a70843f 0x98e1318558854b) (w 0x29da538c26d0a21 0x110a32ac6550cee 0xb3a33bc3490682 0x11345364a778686)))) (q (q (q (w 0x2b4e0fc828494db 0x2b562b681f70ab5 0x138a56bc3c10aad 0xf5c45f4ad985ce) (w 0x1b6e01a86da95b7 0x2b76497864b0629 0x151c2a682070ad1 0x2b86024836a95bf)) (q (w 0x231617388c51211 0xb72571c4650891 0x2b961f883ef001a 0x2b9e16282e114f1) (w 0x21ee194887b0a3d 0x127a56dc3df15b5 0x1ba447b8a471486 0x1e263c487a10f2a))) (q (q (w 0xc94574c9d50891 0xfbc36d88cc95d7 0x22fc22483a3011a 0xc9c48446db864a) (w 0x14f40bc850c919b 0x18fc09a80ff0a4a 0x15842b1858709ae 0x29042768387070a)) (q (w 0x12b43b8878d0f2e 0x1a6445586d10d5e 0x1e6c37186a50dca 0x2bb616086449483) (w 0x1712577c2c508f1 0x135a578c1c70396 0x31a08ac4f3022a 0xfe42cb44f38102)))))) (q (q (q (q (q (w 0x2bd619f89d895e7 0x28dc43b8a230ab5 0x1acc38987530ade 0x296c50d830100da) (w 0x2892389c2e70f2a 0xdaa343c6871106 0x28960248a238652 0x15ae1dd856b0aad)) (q (w 0xd9a439c31b10e5 0x153c56c4a378636 0x21f4347454f94b6 0x2bde040887690fb) (w 0x7ea57cc2e112ad 0xcfc4f54afb842a 0x7b630681ec93d7 0x1b2a306c1db0a99))) (q (q (w 0x1a2c2514afd8c7e 0x170448d86da95ff 0x1e54251868f0d0a 0x1e242268aeb06e2) (w 0x215236dca750f1e 0xf5c1e2491b8726 0x128c1b888c49603 0x1e3c3ca88ab0d0a)) (q (w 0x1e3a581c79114ea 0x128c1b88a75144a 0x22ac342847d0de6 0x16ac3d04b058f2a) (w 0x1e72583c7951482 0x1a142518b07160a 0x2c0c3ca87a31156 0x16ac53d4b038f3e)))) (q (q (q (w 0x1e8c581879514f7 0x138c18385dc9607 0x24bc2f88ae4960b 0xb44024836c960f) (w 0x11f41f783710de6 0x1ba434286710946 0x1e5453a878f1156 0x1e4c3cf8b030756)) (q (w 0x128c1c38b069613 0x22ac37486850ce2 0x2c1e53a878d0f2e 0x1e5458188b31611) (w 0x2c0e00e836e9167 0x1e24226832511a9 0x2c2653a878f05ce 0xb3c18c8b031215))) (q (q (w 0x2b64462830314d2 0x1e641738b090976 0x1e8c4598789089a 0x1b6a534ca750f1e) (w 0x1e8c45987951242 0x9da36dca690f22 0xe8c4ad4b098522 0x1e3c4598789089a)) (q (w 0x158452c4b0b94ea 0xcd41688b0709c6 0x1b4433884a307de 0x1e8445586e90d0a) (w 0x1e243ca8b0b0b56 0x29a43c884cf0f46 0x24843cf86db0976 0x1b6e3d1879514d2))))) (q (q (q (q (w 0x146425185211489 0x2916575832506e2 0x29143ce8a411161 0x1e3c2d587a109da) (w 0x1e24226879514ea 0x1e6c25c87a31166 0xb3a36dc79f0db6 0x29ec3d1479f868a)) (q (w 0x242236dc6db0f2a 0xa942d383450682 0x1774359855511b2 0x16ac3cc82c30592) (w 0x246c29f42a585ce 0x169c1dd8521059e 0x17044bc80890e26 0x128c34786890c6a))) (q (q (w 0x1e6415288c506e2 0x1e4c2298733089a 0x16ac3d087950f12 0x1e8c53a878f0db6) (w 0xa9654385dc8113 0x231418083030a9d 0x1e64044856f054a 0x1e8c36d82e70b56)) (q (w 0xada044ca750f1e 0x18ac25185870a72 0x1b9445588f71106 0x2244cf82a58dd2) (w 0x1e8c2d587a10f2a 0x16ac3d087951486 0xca454040898f46 0x59456b82c500a2)))) (q (q (q (w 0x142a028c505096a 0x1b2c258820d0a66 0xe1c497863f0bde 0x23dc44186a50946) (w 0x1ba437286e30862 0x25f4028879d160e 0x1e5c26780890f22 0x150c53a878f0f1a)) (q (w 0x1e4c22784510db6 0x16ac3d087950f12 0x22b410640518f46 0x128c1c3863f0d96) (w 0x150c3c687970d0e 0x1e4c22784510db6 0x1e6c27687950f12 0x1e8c2d587a100a2))) (q (q (w 0xacc10785828113 0x71c0e585c504aa 0x22ac441862b11ca 0x126420e86410dca) (w 0x224276844f08a2 0x16ac3d080510f36 0x1dc43c687970f26 0x1463d187890f2a)) (q (w 0x14436d8a950f11 0x10c64ea890a8113 0xdb4457847d145d 0x1e6421882cf05c6) (w 0x1e3c02887a30f2a 0xef44ad443194ea 0x1b6c3c4844d0862 0x10c653a878f00a2))))))))) (q (q (q (q (q (q (q (q (w 0x1e5421883711161 0x2243d187951242 0x153e34585408863 0x1bcc42a838908fa) (w 0x1a2e19388628d0f 0xef402486b7059e 0x13b4343895b0f32 0x11343ca85ab0f42)) (q (w 0x1443d186db0f12 0x10c43cd8a750f1e 0x1463ca8089116a 0x142044c3ab07e1) (w 0xfba028c795148e 0xb8442744318756 0x14633680508d0f 0x10e2336c1530a19))) (q (q (w 0x12d42ee46b3812a 0x1b6e2f285828d6f 0x16642bc81070a61 0x1eec15187348de7) (w 0x5c428e471388a6 0x1e260b682868ee3 0x60419c83d30be5 0x2ae05580a9026e)) (q (w 0x24aa0c0c29110e9 0x1ee219cc5ab0b5a 0x70449f43d384b6 0x1e3e2d687ba8be7) (w 0x101c20482d1129d 0xa223cac4870806 0x16ac3dd479782de 0x1e6e25a851e8f33)))) (q (q (q (w 0x282a3cec78f0f5d 0xa6c08647a38842 0x25c2e148ad853e 0x6dc0dd85ba915f) (w 0x22d604c85be9167 0x236614682530565 0x6de0db81bb01fd 0x246e14382150511)) (q (w 0xa1a490c7b30219 0xf5c2ab40a38146 0x1d438a43e187c2 0x253e0b78286927f) (w 0xdba1f0c4b507c1 0xf5c1e0497d809a 0x270409781b2933f 0x281e2a18a06945f))) (q (q (w 0x13924ebc3df13ad 0x19ac1f74a41824a 0x2bf4106466b887a 0x290e02581b0841b) (w 0x291654084b514c9 0x291e0fb856d0ab1 0x31252cc1250355 0xb3a532c093091e)) (q (w 0x742254a6985c6 0xd9430d88db07fa 0x12243b54a759356 0x18ac35d854d104a) (w 0xa1c14588550562 0x91410981db03fe 0x26cc4b582410486 0x12e41d181170a3e))))) (q (q (q (q (w 0x1344e8844b1376 0x236c00f8049003a 0xb9c49b8365021e 0xd9653a861b1356) (w 0x26ac30d82e71605 0x110c494876e9367 0x186c46d82cf0772 0x236c4d5832712de)) (q (w 0x29d64d5838f0726 0x29d653a8ae11355 0x111a53dc44b11b5 0xf7c2234a879252) (w 0x1a6426b4a95859e 0x26ac1938a7495af 0x742224a7591b6 0xc9c1b3836f10c2))) (q (q (w 0x236c4d5896f15c3 0xe82575c61b07fe 0x29ec4ea8afd8686 0x26ac57582e114ea) (w 0x236c4d5895b0c36 0x256e4d588db064e 0xb3c53dc34510f5 0x146430d896f05c2)) (q (w 0x27fa581c9ad1356 0x147c0c58b031302 0xefc1dc84b90a32 0x26b446d89ab0c36) (w 0x27fc43083fe960f 0xb844dc4b0b917e 0x2c0c4534b0d9616 0xefc1dc84b90a3e)))) (q (q (q (w 0x186c4b789ad161a 0x193a453c8db1356 0x149418982070bd6 0x151c2a681130a46) (w 0x1aec0ce850d0a22 0x1ae435786090d46 0x193e290853e840f 0x18d4444825b1361)) (q (w 0x3b40e685410d72 0x16ac3b6838909da 0x1dbc53a86f10ec2 0x22265708a5a8d77) (w 0x224c28e86af0c9d 0x70c0d084bb0c9f 0x26ec08789ad95b2 0x7c0268a110606))) (q (q (w 0xdc401a890b059e 0x25bc484836f1366 0x1d9c1738a750de2 0xee41df89ab0d76) (w 0xc9c46d861b12b6 0x236a4adc9ab11b6 0x12024d8c9ab064e 0x11241dc834908ca)) (q (w 0x13a425d8b0b0a3a 0x24244ad896f1422 0x7c46d89b313a2 0x186c17389b106de) (w 0x256e4d586bb0ece 0x26b2327c64f0341 0x11241a182cf0606 0xdbc01a890906e2)))))) (q (q (q (q (q (w 0x1bc44b789d105ce 0x7c46d89b314ea 0x26c41b7804d1376 0x1aec3b3861b05ce) (w 0x256e4ad810f1356 0xb9c4ad83b91111 0x186c4b786bb0ece 0x275235dc8db1356)) (q (w 0x26e441448898686 0xb8446d896f064e 0x122430d89ab15d6 0x235446d495b8d76) (w 0x244c34e49ad9356 0x21bc26a8291039a 0x1d0406788290b56 0x112405280a10f8a))) (q (q (w 0x24dc25c8b0312d6 0x1c044d682d105ce 0xb3c1df89ab071e 0x236c30d895b0772) (w 0x2ba435d848912de 0x23521c7c8db1356 0x186c4d5838f05c2 0x236c4d5832711b6)) (q (w 0x229e4538b06871f 0x68246ac0491355 0x26ec34e860910a2 0x23541b2804d09b6) (w 0xd9c1b582d1006a 0x242449b88a712d6 0xefc35d84891356 0x256c1c7843f0c36)))) (q (q (q (w 0x13b450b436591b6 0x1a7635d8489126e 0x20a40ac85a31181 0x26f434e8541040e) (w 0x10bc1a88937114e 0x20941d1877d103a 0x26ec1b88441077e 0x218c1c9801f10a2)) (q (w 0xd0c16789ab087e 0x12244b783b9071e 0x236c4ad83650d76 0x43c32742078c36) (w 0xdc42718a110976 0x25ac103464f8606 0x7c3278937114e 0xb8421f83bf10c6))) (q (q (w 0x1c044dd803910a2 0xe3c1a182cf0726 0x236c30d895b0772 0x12244d5836512de) (w 0xb3c170897d0d76 0xe3c21f83650686 0x26ac46d895b0772 0x2a52103c96f0c36)) (q (w 0x101c20182fb13c2 0xe3e4cd82b486cb 0x854155461b8522 0xf6453b464f831a) (w 0xbe434ec44b0892 0x155c10c81fa8d77 0x8c51748518aba 0x215e42b836c914f))))) (q (q (q (q (w 0x1572460c3bf0ab9 0x23561df85570432 0x157246dc17b1319 0x23561df88d503f6) (w 0x902489c16d1549 0x50c09549378252 0x1eba4adc4e309d2 0xd24298496b936e)) (q (w 0x266e18384e692df 0xdaa4d5c2e709d1 0xb3a35dc36f0d76 0xb9c4ad49ad85ca) (w 0x26ce1d1854c9363 0x40c09f81ff0479 0x6724dbcac5025a 0x44c4c649bb8382))) (q (q (w 0x17ec2dd49bd8232 0xae457682da8bf7 0x29d635e854a93c3 0x8aa53bc6090339) (w 0x2b644164a9583ce 0x297a552c4c70992 0x215c50d4a5f8382 0x227a42bc2e713a6)) (q (w 0x6721fbc3d707ee 0x12fc4c64887910e 0xb9c2734aeb857e 0x2c0e2d587f895db) (w 0x87a583c2e512b5 0x64c298421f8b4a 0x2a662048a988b4b 0x2be2585c2e50809)))) (q (q (q (w 0x8144824b0d91d6 0x2c4619386ba961f 0x27341e183d90891 0xf0e1ec83c29627) (w 0x2c5616783bd150d 0x279a58bc5ad040d 0xbec17649e7821e 0x2c662d6881a85db)) (q (w 0x147a40bc4ad102d 0x1bc258dc51b0682 0x1bea58ec03d0086 0x2c7658e875b0072) (w 0x1bea4acc95900a1 0xe0c2a04b1f86fe 0x2c8e02188a49643 0x1cea592c08107e1))) (q (q (w 0x2c9e3df875b0122 0xd6a594c07310fd 0x16941434b2b86fe 0x16a22d2cb1b0a36) (w 0x16fc2ff49c5938a 0x740d7415b82b6 0x8ca597c287165b 0xf641e24233831a)) (q (w 0x1d9408644418882 0x1564367821c9663 0x2cce55082e8843b 0x139259ac4b509d1) (w 0x86c1414b37896a 0x51409f81aa9673 0x7f615081fc9677 0x146a59ec3d90781))))))) (q (q (q (q (q (q (w 0x26fc1434b3f8a56 0x84c59c4b4182c2 0x51409f81a89673 0x2d16229874e9687) (w 0x2d1e3a684210e1d 0x2d2640c84210e3d 0xd625a5c6950961 0x2d1440d4b4d8622)) (q (w 0x2d3e25687b4968b 0x147a5a8c29d0505 0x13243c54b5382de 0x11fa163c4c7058e) (w 0x20a23c5c2c3058a 0x2142014b45968a 0x5b402381ae96ab 0xe5c1cc82ce96af))) (q (q (w 0xa240c68b2c872f 0xb0c1cf43998506 0x1084388439d873a 0x2d66276853c873f) (w 0xa8c0514b5b8382 0x80c02f8a8e8147 0x2d762f885ba951f 0xc44374865d06b5)) (q (w 0x92c3884b5f891a 0x3ac3884b618eaa 0x2d96188843a96c7 0x16540a683070a05) (w 0x2d9e0ac850c8b2b 0x2da639780e50e21 0x2dae18382fb1121 0x29ea5b6c12703f5)))) (q (q (q (w 0x2dbe1948a81096a 0x2ea5b8c4fd09c9 0x254139872f0516 0x1d5c37185731206) (w 0x54c0b980230032 0x1d7c47f83290a3e 0x76c36383bd07ba 0x23a247fc4b50d9e)) (q (w 0x2b0a5b9c513021e 0xca45224b758a06 0xb3c47f85570ade 0x1d9417382e316de) (w 0x53412048ff896a 0x2dde19583c096df 0x2ddc2ab85991139 0x146c3b282c505ca))) (q (q (w 0x1dba2ccc4b5004e 0x166416782e91506 0x12d43b280271636 0x2a0c522459991fe) (w 0x8f25bbc4b50592 0x2b0c0fa8b79843a 0x13925bdc1030a06 0x15640fd812716de)) (q (w 0xff45bd85791662 0x2ddc1678529113a 0x1d940b8817305d2 0x147c540818b11fe) (w 0x15a3b2c4b50b32 0x68c0ce8b1d036a 0x5c400c87530c0a 0x166428f8153134e))))) (q (q (q (q (w 0x23fc24882ff05f2 0x1d94550810f05ca 0x9040fd42f9896a 0x16662d5876e8923) (w 0xb0c52242f985f2 0x15642b685710a06 0x5ac4ad8b3103ea 0x13a40a1802702e2)) (q (w 0x15c617c8891096a 0x1bc23a9c6cd0acd 0x14ec0da838300ae 0x123445586af0a7a) (w 0xca400d875f0eb6 0xc0c184832b134e 0x50c27585ab0a06 0x147c17c889109d2))) (q (q (w 0x12d42b8851b0a42 0xc941b542f98ede 0xe54025836a8ae3 0x3ac12586dc8ecb) (w 0x12b445d86e691ff 0xc0e18185029177 0x209a463c411118d 0x231e463872b0826)) (q (w 0x231c404888f0ff9 0x2dbe1888846911f 0x2dde38d84130fcd 0x8ea5bdc01f0355) (w 0xd40d44b7d83fe 0x2dec0d84b7f82a6 0x2e0617c876a96f7 0x1d825c1c0770e21)))) (q (q (q (w 0x3b646f86f101da 0x23ea46fc93f0f55 0x275a47dc29101ce 0x64429744298852) (w 0x24fe1fc899e8a5f 0x140210fc3e3043d 0x123c2c745018992 0x267e2498b248b1f)) (q (w 0x18a2044c48b0111 0x12341d64629898e 0x275e24a8a5c875b 0x2b22469c48f11a5) (w 0x124c2794a5d8926 0x13ce24486e88927 0x2272564c0fb15d5 0xaf44e3489d92e6))) (q (q (w 0x2b7615d8adc938f 0x1b620adc0f702b5 0x122c33546d9892a 0x26f607a89bc8cd7) (w 0x2b9a218c48b0861 0x121c595448b8856 0x2b062438ac095cf 0x1a0a526c4871499)) (q (w 0x17540224683891a 0x15e42ac4aeb8b72 0x113422345798d9e 0x2cae1748890964b) (w 0x135a5c2c1851209 0x148c4824b87895a 0x2e2e007811c9713 0x19aa5c6c4cb14a1)))))) (q (q (q (q (q (w 0x19ae1b582d10616 0x140a5c7c0231659 0x21325c8c4e51542 0x1ab25c9c84309da) (w 0x12e2356cb151252 0x17dc08e4b158aaa 0x1a8635084f8972b 0x2e5e38083830fd5)) (q (w 0x2e6628d8b1b0a61 0x13a25cdc8370219 0xca42c44b339666 0x12ec2aa844a973b) (w 0x2e861888510973f 0x4a5d1c16f165d 0x7e410e43098612 0x151e1d58546843b))) (q (q (w 0x4325d2c46f13c9 0x7cc0864ba7898e 0x2eae1ed85769753 0xa1a313c5ed0c4d) (w 0x13b42c14bad804a 0x2ec61df8556975f 0x170a047c08f0b85 0x2ece320807180e2)) (q (w 0xa24143829f1751 0xa6c0f98280976b 0x2ee65788640976f 0x27625ddc01d050d) (w 0x2766201840705f6 0x15da5dec01d12bd 0x2eda2bbc1f903e6 0x269c2e74bb7813e)))) (q (q (q (w 0x2e640c8851a977f 0x2f0e0e186f09783 0x2e52312c625050d 0x5245c84b958bd2) (w 0x2f1e094823a978b 0xdaa592c3a31649 0x1da25e4c01f004e 0x8b217cc76b05f2)) (q (w 0x2cec5d34bcb83ce 0x9845d34b399672 0xa741424bcd84be 0x1ad635a8a2c979f) (w 0x2f46374865d06bd 0x2f4e011802713a1 0x2f561ff843f06cd 0x1ea25ebc7ef0219))) (q (q (w 0x1cfa5ecc7f1022e 0x3144698bdb8122 0x2f7e256881297bb 0x2f863f583111019) (w 0x1c725edc09b17b5 0x1eda5f1c08100e6 0x100a5f2c7a502b2 0x1e8c38b4be780da)) (q (w 0x237a3d1c2070f8a 0x1cc39248df97c6 0x234a5f4c11717c7 0x4325f5c19f0b36) (w 0x20b40864bed903e 0x2fc6185850e97df 0x210253bca770b51 0xd925f9c7b9022e))))) (q (q (q (q (w 0x2041174365877e 0x2fde46d819c97eb 0x5cc28f8b150511 0x262a58ac9cd014a) (w 0x160c47484d70abe 0x262e44185c70d32 0x28b259fc169167d 0xad210ec21d0b1a)) (q (w 0x35c3904bf98382 0x92c06b82b297f7 0x2ffe02187ea97fb 0x2dc059803308ed) (w 0x1edc08b883c8067 0x74a05bc1a111ba 0x51e02c8055028e 0x156a0e9c24d0db9))) (q (q (w 0x41c4f446dd83f2 0x300622680b893d3 0x300e04d80390189 0x148428385191009) (w 0x23a2602c30b0956 0x96c5394c078a26 0x2214158471d8e3a 0x223a442c5b50b0e)) (q (w 0x13b4442880b0b5a 0xea425948859012 0x17bc31e844f086e 0xc9435486ab0ff6) (w 0x6143f3851910a6 0xe141bf8521180a 0x19f42a0853d070e 0x1f5437386e912f2)))) (q (q (q (w 0x81c40284ab0ffe 0x18f640585ad0ffa 0x1aae40484ed110a 0x22ac10385ad1015) (w 0x16a44c48a0e910b 0x202c2d682070ffa 0x1282539c8090b6a 0x107432083850306)) (q (w 0x83c2e24c058832 0x220c2c38583180a 0x1ba4372897911ee 0x16b410387fd0dce) (w 0x29cc15782ad1016 0x13b43bc87ff0faa 0x1aac0e581c71012 0x146c2d08b2e8d57))) (q (q (w 0x107431f4a7382de 0x64c5974c058832 0x5bc28d8b991782 0xa2c0b68b2e9813) (w 0xdac0a98bf09817 0x161a5f8c04b035e 0x15042da82b70936 0x25e43fe880909da)) (q (w 0x220c2d486350dce 0x202c2d682070dca 0x303657886cc8937 0x160c20c820f0ace) (w 0x3012607c2b30b0e 0x25e429d88b10a46 0x2fc43f34c058dce 0x30141b8853706fe)))))))) (q (q (q (q (q (q (q (w 0x2624607825501fe 0x71c0e587910dfa 0x126c0da81c1039a 0x1b9435386351106) (w 0x1ffc3ea86e70b52 0x13b435584ad0ef2 0x16b43fe82071012 0x262415b449b9016)) (q (w 0x30460af819c8d57 0x2fc63f3837117e1 0x126c609c5ab1015 0x3056195851e8937) (w 0x7e42bc81731411 0x107451d4c17945a 0x30662a18b7c9477 0x128260dc12916f5))) (q (q (w 0x2f125f8cac117e2 0x2f1660d88f10252 0x6740cf80070241 0x200c2558bc4983b) (w 0x47a60fc5ab0936 0x2a545a54c218016 0x2dec146810f15e2 0x171c31581b50566)) (q (w 0x249437288ab03a6 0x1ffc4c48c1f0f56 0x1ff4103849b0ef2 0x202c2d588090b5a) (w 0x18ac38e4b4b8f82 0x20242d687fd110a 0x18f260fc80b0b56 0xa3c14685c509ee)))) (q (q (q (w 0x1ffc2578695183e 0x16ac404849b0ef2 0x2d2c3c881c10f82 0x6c02b44f79016) (w 0xe243f386fd06d6 0x53c2a0837106fe 0x13945c884eb0292 0x23740ce8035021e)) (q (w 0x22ac2d486af0c12 0x1e440e084f702b2 0x200c25587c11696 0x16b43fe82070936) (w 0x1aaa27bc80b0b56 0x2024442862b0b6a 0x202c2d687fd0b56 0x70453987908c7b))) (q (q (w 0x12ac402863d036a 0x3082355c4f71016 0x16ec474822d0bea 0x303c2c1820f0a8a) (w 0x15160e581c1038e 0xccc20c8b0f11d1 0x2fc428788b1021e 0x13d429a853909ca)) (q (w 0x144c353854509d6 0x1ffc3ea85a90dce 0x1aac4c482070ef2 0x1a143d581cb038e) (w 0xa2c59781530da2 0x2024442862b0e3a 0x126c4018bc5124a 0x73437e85ab0956))))) (q (q (q (q (w 0x13dc0da85ad0ffa 0x202c31e81c10f22 0x13de46f875c8937 0xe622a2c4190c7d) (w 0x76c49e439982da 0x22161458aaa8d57 0x29ce2dd85f51839 0x12c4af851706d5)) (q (w 0x1f9c1b883890dfa 0x7e449e4aab86fe 0xd345c584d6961f 0xcd429d4b4b89da) (w 0x43c52187e69717 0x126c1a684d705a6 0x17d408f4a4389da 0xa340058c1d8b76))) (q (q (w 0x18d428982b3152a 0x307e0f385a90c32 0x2a242ac81650fcd 0x1064474864103b6) (w 0x22c455d82d1021e 0x13d457884e309ca 0x303c14684eb0a72 0x144c32d88830566)) (q (w 0x16a437386e50c6a 0x307c40388090faa 0x304c5e287ab124a 0x1e443fe8989099e) (w 0x72c40585ad040e 0x1de431e81c70382 0xcec29341658ffe 0x308e0b881ae8a4f)))) (q (q (q (w 0x22c4612c4190a4d 0x1f9c1bf8a351582 0x290c08781b10096 0x1a1435788b909ae) (w 0x1ffc3ea88ab0dce 0x1bf40e381b50936 0x1ff44c48207039a 0x7043c8880b0b5a)) (q (w 0x304c40484ed0c7a 0x14ec61284a0984f 0x25e447b8a430b0e 0x18c431988691106) (w 0x1ffc3ea862b0c5e 0x309c401486989da 0x2b9a0b2c165184b 0x10743f386410666))) (q (q (w 0x2aec01a804b0832 0x2aac57881b11162 0xacc3d5828d0252 0x1de43ff87d5183e) (w 0x1bf40e581c7036a 0x7043c88989039a 0x16a431a84cf0c7a 0x12d440386e70cb6)) (q (w 0xb6a2dac8090b6a 0x16d4612480786fe 0x16b410387fd02ca 0x5964028c131016) (w 0x200c49288690e39 0x1f9c092812306fe 0xa8414e804b125a 0x2cbc0d581af0516)))))) (q (q (q (q (q (w 0x26240b287c102de 0x202c2d682070ffa 0x71c0da8c131012 0x73437e81c10f22) (w 0xba20b2c8050c7a 0x6c455084e90096 0x190c4038c048b6b 0x2d2c26b800f0bf2)) (q (w 0x262445c834d1486 0x16b410387fd0dce 0x126c3ff87d51016 0x73437e81cb036a) (w 0x200c276822302ca 0x18f40e08791178a 0x1432403cc131012 0x23a460782690a6a))) (q (q (w 0x1a9c4418c1f0566 0x1b944c486350a26 0x81c3fe85a90dce 0x16d4087880b0b5a) (w 0x126c3bc87ff1006 0x1e440e581c7036a 0x18f40e686fd0382 0x201c49287ab1012)) (q (w 0x3012434c1651826 0x2bc407f8641070a 0x160c1468aa18ac2 0x220c1598a43181e) (w 0x1b944c486351172 0x81c3fe85a90dce 0x21a4276880b0b5a 0x6d43bc87ff0faa)))) (q (q (q (w 0x7043c881cb038e 0x59431e81cd0dfa 0x304c40389251012 0x2aae2298aba90d3) (w 0x1c74474828b0d55 0x20242d486350a26 0x1f0460988070f56 0x1bf42da810f10d2)) (q (w 0x1ff410381b5039a 0x7043c8880b0b5a 0x158c55045b58c7a 0x220c5218c0f0b06) (w 0x1b9c37286351172 0x1de43ff87d50b52 0x1bf40e581c7036a 0x201c4928165039a))) (q (q (w 0x20242da880309da 0x1ff44c482071826 0x7043c8880b0b5a 0x2a6c2a245b58c7a) (w 0x13d407f8bf11162 0x303c14685350a72 0x1de43ff87d50566 0x72c0e381b50936)) (q (w 0x304c40481cd0dfa 0x14142da84bb0a86 0x7043c887fd1312 0x1a9c2d486350c7a) (w 0x23dc37288830dce 0x202c2d682070dd2 0x306c49244f582ca 0x7043c881b509ea))))) (q (q (q (q (w 0x16d425b8c130c7a 0x2cba27ac1650a0a 0x303c14585350cda 0x126c3bc87ff0e3a) (w 0x150c6098809036a 0x1f0428285b50976 0x1e443fe898909ea 0x16a431a863d0382)) (q (w 0x1b9444186e70d4e 0x202c2d6820702ca 0x24940948ab68937 0x13d43e0849b048a) (w 0x304c2da84bb096e 0x141431e81c10f22 0x1a9c286416582ca 0x13d602681ae8937))) (q (q (w 0xa222a2c32b1629 0x4945b845b582da 0x122406f8a608c7b 0x1aae18d851c8cdb) (w 0x16ca37ec10f0351 0x54c0d6471d80fa 0x1e464e38438835b 0x1aca3d5c3851771)) (q (w 0xf342b4480388a6 0x15a62fa85ba879b 0x201e4318afd06d5 0x16ec434c0970b65) (w 0x1c7603c871c924b 0xeca4c4c1591389 0xf342a643b38c9a 0x1b3425783cd8a92)))) (q (q (q (w 0x27162dd85c50bde 0x3fc25785630a91 0xfc2df46938d26 0x14f417a84f89487) (w 0x13e60bf81850a7e 0x1d4e2e283d10ea5 0x1aea550c59b033d 0x2bf628f89a70046)) (q (w 0x108e16086750845 0x19d60c381910a39 0x179a58ac4ad0a99 0x53436a4b4b84b2) (w 0x2a160fa8a848dab 0x160c2c383d10acd 0x2dc618583688acf 0x2fc60f586cd0799))) (q (q (w 0x6da602c04311a5 0x93439a41b79486 0x7c634881f0981f 0xfd2348c16d1551) (w 0x142554c2b9057a 0xd408781990362 0x18c0f84c13836a 0x72415b41f181f2)) (q (w 0x28cc24241c98492 0x189c14c4a338102 0x2702313c2050533 0x6405d4c1f809a) (w 0x309e12385ba984b 0x139a58fc389163d 0xf8c2bb4c2989fa 0x30b601d88a49857))))))) (q (q (q (q (q (q (w 0x5860b081cf035d 0xf4e4cc83d30e29 0x2e0e1f488df1705 0x6c2617c043018d) (w 0x21d2618c1d10246 0x14a43554c338382 0x19f41f584388d57 0x30de1998a20986b)) (q (w 0x228a491c1171245 0x30d650586e9186a 0x228c338843307e1 0x18e2219c6e91416) (w 0xf44cb4c39870a 0x153c560403d837e 0x23e40bb454f86fe 0x203c33f4c3b9582))) (q (q (w 0x115c22a8640987b 0x30fe04d8c3488af 0x16025bec12716f9 0x9022c0c4c50982) (w 0xadc0878c41848a 0x65c13b4c438342 0x188e3198623056a 0x1db43aa824d14c1)) (q (w 0x1fec04087ac94c3 0x29962e58a64988b 0x30d455d80991871 0xb7261ac40b081e) (w 0xcc421d42dd85e2 0x11443718abb12a2 0x4345d48bce8877 0x86610c810c979f)))) (q (q (q (w 0x211261cc09b0f49 0x175c041499d933a 0x175e101825c8107 0x1392623c1c103a5) (w 0x79c30f4c49827e 0x313616a84da9897 0x1fda607cc0f0e99 0x2e6a627c7a9049a)) (q (w 0x22c2490c921049a 0x602628c40f06f2 0x1f5c4824c5381ce 0x4b262ac80f0ef6) (w 0x2742df412d8282 0xb445688a34813b 0x30d661a8a0a95a3 0xeb224ec1590939))) (q (q (w 0x61c08643ad88a6 0x1f341d6873698af 0x316e08b8b8698b3 0x1b6618880930db1) (w 0x31763e58baf0f9d 0x1dba095c12b1721 0x1d5a62fc7d111a6 0x2852630c7bf0086)) (q (w 0x14844614c6381a6 0x37c5b148c382a6 0x104c03a843296c7 0x319603a872a8867) (w 0x2da406c80d30e1d 0x1c6c21087f681a7 0x319e21087ce96d3 0x2132382c7050219))))) (q (q (q (q (w 0x1c5a634c72d0842 0xdfc5b44c6798ce 0x1c92635c49f0942 0x39439d4c6d8826) (w 0x1aa072ca4d0e36 0x2ce05980b907ca 0xcd444183d50419 0x1b942768865070e)) (q (w 0x305a1f2c8b11416 0x10c5934c17896a 0x1472637c0c70186 0x317c40d4c719302) (w 0x1f4404d881a98bf 0x319c6318b4698e7 0x31de582840498eb 0xe437f809b0ded))) (q (q (w 0x111263cc0c70186 0x2a9463b4c7b8142 0x5644234c7785ce 0x23345584c7d8fa2) (w 0x2b6458285dd0606 0xc0e26782e7154a 0x2df2466c4cf18ed 0x13242714ab18206)) (q (w 0x31de173840496fb 0x101a63fc1730a3d 0x28aa54bc403152e 0xfec4fc4c8189da) (w 0x1cdc04987c29907 0x49c0a484e4990b 0x32261c486ee990f 0x4a072c0e51415)))) (q (q (q (w 0x4e0298059060a 0x2e0a02cc14f0611 0x12345a643058446 0x120e24188028613) (w 0x1ad2401c48918c5 0x121c51d46b583e6 0x1a8626086a0890f 0x149a513c0f7144d)) (q (w 0x1f5c61e45278986 0x33e06786d89477 0x13e2244c4890c29 0x3e40ee40fd81fa) (w 0x13e624a8b2283bb 0x83230ac48d17a1 0x12345b2420d8b02 0x1b662478c02891b))) (q (q (w 0x432591c38106b5 0x2543a7418b8316 0x28ae5c98a2a969b 0x1c425b2c0d50ddd) (w 0x3345b24a199432 0x2aa43ea4b659432 0x2e0e0c98b989553 0x2e424a1c1231285)) (q (w 0x10443e24b998252 0xc0f647c18f82 0x20a4208880a8007 0x192632482da83db) (w 0x2f4627884ef1209 0xc0a482c1131209 0xc0e56c89ab0286 0xb3a601c09104e9)))))) (q (q (q (q (q (w 0x10245374a9d953a 0x17dc000812094df 0x607c85e90c16 0x286439780e10de1) (w 0x10445f640e196ca 0x1f3a50cc92d1736 0x43c4b347c18f82 0x15344f384da96cb)) (q (w 0x100c20283a305a2 0xca46388a2293cf 0x30f601381ae97db 0x5da611c0471845) (w 0x3ac38b4c638c6a 0x12dc35a857898e3 0x27ca645c1f91472 0x16c245ec1f9117a))) (q (q (w 0x6444c04c8d892e 0x1340d7851d06d6 0x2b8a647c1710652 0xa845e74c918142) (w 0x2d0c55b4c93850e 0xa8400e810d0246 0x5b44658289053a 0x59c5e74b4383f2)) (q (w 0xc9c3f84bcf9926 0x96c34681769927 0x242c167468d8e4a 0x31040bb4c9585c2) (w 0x27c3974c41821e 0x221e44382b4992f 0x204a64cc25b0e51 0x326e3e58767147e)))) (q (q (q (w 0x11241d1844d0d35 0x2bfc2a0469b8896 0x9542618b8495ff 0xe1442d885f04b2) (w 0x239434c817716b6 0x1b94619862b0d5e 0x2e1627681c11156 0x10641f2856110c9)) (q (w 0x2d6c42d8b850986 0x23243578699070e 0x13b40e088ab0dca 0x1a36028868d00a2) (w 0x126429d85070305 0x1064276843d0872 0x100c0b24b85883a 0x1a3264ec4090822))) (q (q (w 0x2294378468d96c6 0x8e40d48035008e 0x114c5604c9f80da 0x32863f387fb0e7a) (w 0xe1c651caf108ad 0x16043bb87d30e76 0x1b4436f88b11416 0x328c5604ca59156)) (q (w 0x1cf43bc87d50ffe 0x259c5f747798fce 0x904168810f0246 0x104420e8779080a) (w 0x91412a8ca50812 0x1a644ba8c9f0566 0x6d40e6862b0d0a 0x5b443a88ab0dca))))) (q (q (q (q (w 0xa2c151829d0542 0x1de60b682870512 0xe1c22785d1125d 0x22c4505847d008a) (w 0x174645586850dbe 0x171443a818516b1 0x9541ea864115e2 0x217c640886504b2)) (q (w 0x1a6435784ed10b6 0x22ac36885810dca 0x17440028c9a90cb 0x1f2c3b3881311a6) (w 0xe141c388650fbe 0x1b444588a0b0b02 0x174637485cb1156 0x31d60368c750e21))) (q (q (w 0x1c4463388771691 0x30342b34c9f80da 0xacc15b820f0acf 0x9042a182450b06) (w 0xd3408784bf158a 0x3036276885f12ce 0x17c578828d04e9 0x190424c85b311ca)) (q (w 0x1421d8439125e 0x204c64d88d30136 0x1f7c41587cb0ece 0xe8c1688c0d0f02) (w 0x59464f8c9d080a 0x10442108419083a 0x1b4431585d10812 0x1ba433e85cb1156)))) (q (q (q (w 0x1b9434c85a90b9a 0x219464984488ba3 0x282c1c28387089a 0x9ba649c6df1162) (w 0xefc3938729095a 0x111c185832b0746 0x319c23588a30892 0x172c0368c750e22)) (q (w 0x1b8c35e86a50dd2 0x10141688c0c98eb 0x22ac368862b18ea 0x108420486e50d32) (w 0x324c438841102ca 0x1de40ca84970ba2 0x1de60b88c148ba3 0x174634685d11919))) (w 0x18ac36886991819 0x606c8ab0dca 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,163425616602537183590800834566),(9,6494010606653822582924),(25,41875225666782005104206695762565955729),(30,2914855805465093472273),(40,11677712430),(44,1908873),(56,123615100178952994213257234),(65,118477903405421912725274630),(68,12618090910408166268950),(71,123615100178952994481725446),(78,122407096840672632358789126),(81,1139531114798727325),(85,212523165492200682788326650029407069528578917757329434),(89,6936786507619185672332),(91,747786514375139103323181146126),(94,66498742345067554189582476),(103,3948013102772724670481),(105,10469777441),(112,10470162465),(114,7600761173242827997272),(118,15033565217),(126,13578425000093626638381),(127,14905419600110310195234),(138,13208413748962376736809),(142,10846928735012546469894),(143,10847144907794660253702),(144,10847144912192706764806),(149,9150625516330889363624),(150,126455515504777),(163,62870562861605474578579596),(173,19949416053143706691321862),(174,1342130966160048171),(175,1342130966965354539),(176,842269349196734606),(178,1753174),(187,175925618925600),(192,423370803787333661),(193,61146942240142593863819813062277922882),(197,1067478468093370536),(214,792729752825872427),(219,2028404384168196360188290884845583),(228,1441182120080048145),(233,544987235649716256),(234,11879694480),(235,7969961829225159319755),(238,247607957310063223078939590662),(246,1135030265761964121),(247,11289920813158069854226),(248,34456821090472030252523526),(254,76473487157030168680571050),(259,1835103),(262,7626485626920758319577906935300162),(264,126034796609696959604080660),(268,1103507265045233832),(270,9298253512116429856951),(271,134706416558269),(281,6899915550115629490349),(302,614054529363309102598229131288),(305,75264598406563314047271062),(311,7505387856700126030729720984199195),(332,247606446115881701997610811420),(338,4464548966684518973472),(352,14499591248083033849922),(355,127008962691278),(365,12027664488512367419398),(366,12027736552154121953286),(367,12027736550504451858438),(374,126458401571015),(380,127001244287006),(385,9150675058678522634447),(386,5838921751),(388,12322906976431257542726),(390,2028466290842674116885172300431366),(393,1486237360290627659),(394,1486246156383649867),(395,1486246157188956235),(399,1139539913509396685),(412,1139528365683449910),(422,1612355193965133894),(432,1693488158186733624),(434,8966144560948835467414),(455,2213875027614258954266),(456,1026944424327389391),(459,1026944424327389329),(460,102816284008621),(462,123159329751184),(463,66526963769374),(466,247615514129579597174357114886),(470,104576031436796394391986205),(473,14942268070955837972498),(474,12470512451469814947858),(475,12470512453668838203410),(481,133055739773139),(486,112443752355270242096021554),(489,16644489273),(496,1094503917571219669),(498,2454453843504338828792584372502560),(507,8412692696942356586638),(512,972895731106103367),(529,2434136767347830231678982132613144),(532,8412728729038447386839),(536,12618090910408166268998),(537,29319919523416011876589593),(541,3579091738697572548634),(544,133055739748507),(555,123314123386407213708361757),(562,1026942225773822109),(564,1135036313882042570),(569,1139536064882999453),(570,12766097270135124099163),(573,1135030266232520860),(574,12986944728738331623441),(577,12765583798204147130397),(578,10551929453568162258970),(579,12987052816778052313120),(580,29319845686869884500394006),(581,9187568539678377894089),(582,12765628834750780792858),(584,6863017556719449718934),(585,10551929453568162258958),(589,1914089222441812010),(590,94904624852840169098043423),(599,194620672491619),(600,194621209362531),(601,194621209395299),(603,15705358563),(604,16242229475),(605,16242262243),(633,28723388447),(634,113811266068650),(635,117659958689815),(636,355810211233259542),(640,128108541313191),(641,136355079848104),(649,3547447),(659,32947139713123221101887532),(662,138554371817644),(663,130307833077937),(664,138554371571884),(674,129208053096635),(675,13651113095330339184727),(679,3837359667078278545440),(691,7626485626920758373605707690156066),(692,10884029392041627942946),(693,1121529913046393045),(696,1058466322915647630),(697,423370803921633306),(698,136355885244595),(699,9298262511619103187123),(700,9298276039463032750258),(704,206716307021912),(706,544999332895195192),(708,1035945575932575886),(711,12765561280205473407007),(714,15638143161),(716,2039838),(717,2482463),(722,9298217483319410770074),(724,3539038),(729,1751936541212688390),(730,102816284008602),(731,1769950939722170374),(732,1787965338231652358),(733,14315123789751604543522),(734,2312442300355490579888528234397714),(735,1823994135250616326),(736,3547423),(737,1842008533760098310),(738,15089887040847405711394),(739,3449143),(740,486432744248049696),(741,3514655),(742,3547451),(743,1058448728514674830),(744,614087779472378409374785978400),(747,614054529363309102048473317400),(748,3416349),(749,3514653),(750,9150625517433353994438),(754,1117015865104793657),(755,269902968788123804504984715298),(756,14499591230488700059682),(757,14647165183078376472610),(758,14794739135668052885538),(759,3187043),(760,3187015),(761,29319919527920163138953248),(762,3186983),(765,11031603344631304355874),(768,1026937277300465809),(770,2482270),(772,3547439),(773,282280554095039643588122443794),(774,1666430276136091730),(776,3219787),(777,3039543),(778,409871001766641678),(779,2810167),(780,423369154989801494),(781,2176931996571732779034),(782,3383611),(783,423371354281492506),(785,129357276573792385525563407),(786,1058470169864003754),(787,247606446115877198397983440924),(788,133056746512539),(794,3547457),(795,436900847076179993),(796,247613398103517356855681761286),(797,3252597),(798,1121523315976298665),(799,14942313105852063088706),(800,15052993570294320398402),(801,3318087),(803,3318091),(804,15052930516600733884422),(805,3187019),(806,3318099),(807,1135011021960126620),(808,74961665921324610918760480),(810,8377170021388453065394537611518026),(811,2842959),(812,8486475169637231820950),(813,3481935),(814,3514703),(817,3187027),(818,1441184320109936669),(820,423371354281426970),(821,4219253764885110406635521900691482),(822,53330340937759),(824,3514711),(826,129206173704365),(827,130306826453197),(828,2842911),(830,3514715),(831,247616118703174372530829410332),(833,481935743771099215),(835,8966104026902922125513),(837,120410416423054),(838,1035923579927797854),(840,103366643802269),(841,549957784193497929607120731413282958934050),(843,824256049930616982),(844,3449191),(845,4442347877522810263375779480207382),(846,8412701700842472407194),(848,297137347494716228791800496162),(849,3383659),(850,3416427),(851,3481963),(853,1139539912234213546),(854,9335147001365508194458),(856,1094495670428688586),(857,104575551798932480008347677),(858,8966135536155247419546),(859,74962366992199753001402566),(861,8412701699742960402574),(862,3416435),(863,3449203),(867,133605831188693),(871,133605831123122),(873,128649974784033),(874,1040455771153162409),(875,1121523315976364201),(876,86441553675605619815735313),(877,931005871208383140415272714336),(878,1099011913835569335),(879,436900846807670816),(880,1062978718636040394),(881,3407966),(882,3440734),(883,3473502),(884,3506270),(885,32342234076958386618097693),(889,1117027413668823244),(894,792729753094307879),(898,810742502202146832),(905,57128644878783260614418486),(910,14351864157160289329175),(937,289712427268387664956875931682),(946,1013423729169260689),(952,129758144315567),(956,129207784661167),(964,103366643802266),(965,1135028616763613340),(967,15100985398),(968,3858184104722370473047683692431122950143557650),(970,532377691032703401500782886926),(971,1058448728716075162),(972,16711598134),(973,1094503917571096746),(974,12214599734),(975,1067478470241165512),(977,8264979081079198007328),(981,2028481146123219314910669719347234),(992,9150593984536695742522),(1025,10551974491763392094230),(1027,8265136754352538648718),(1035,8929205975224974860378),(1055,8929260079443331440723),(1063,1094495120471548102),(1064,1094498968359354550),(1065,1639370194860736556),(1066,11678122033),(1067,8523422700980246069390),(1068,1504255607157899334),(1069,196819561537603),(1070,74055672541911589154381974),(1071,196819561537571),(1072,125359158403281),(1073,113813011112078),(1074,299612622815323872233190391840),(1075,11142049619144025038865),(1076,117570471193471488694116358),(1077,3383583),(1078,2629919),(1079,1117019166458323040),(1080,1117019166458298457),(1081,1058459725644046478),(1082,51681073430560),(1083,10551947470165694996502),(1084,86447346669393527331102742),(1085,129207784571087),(1086,194067560792096),(1087,28411823012470417455759374),(1088,29319698112917294823981078),(1089,3449209),(1090,129205166907453),(1091,2213825487468602114080),(1092,121509928083611),(1093,8264979067335235330075),(1094,11142297321521979711530),(1095,136354475982937),(1096,1094503917638443206),(1097,3383599),(1098,299612622926008835875686055961),(1099,1585320401054597151),(1100,100615380738099),(1101,1693419988130259032),(1102,9298276039463033012434),(1103,8412692695292820635790),(1104,2842718),(1105,423355959239458838),(1106,423355959239426062),(1107,1035927981598662798),(1108,126451958202425),(1109,3383390),(1110,1026924631440031901),(1111,123615100291544634567647238),(1112,436900846807679008),(1113,14315123789751940145186),(1114,122407096840658888262115334),(1115,79171347423262),(1116,3481959),(1117,4243233078744483151910),(1118,8966153550553756844182),(1119,1058466873409683663),(1120,1094498968963571890),(1121,8744526850458294542350),(1122,127008023118031),(1123,136354474958935),(1124,544992186069549104),(1125,1094478076094898346),(1126,9150625516333104226454),(1127,101167351095319),(1128,108205613165563492789141574),(1129,10551947470165694996494),(1130,8966135553749580988598),(1131,120960977592518),(1132,1441184319908610073),(1133,2028404386888390116774549011972102),(1134,11142315338119512449038),(1135,117659958239255),(1136,175933739204640),(1137,13577348622738778431536),(1138,124523823969273488976773152),(1139,1013423728900579470),(1140,1396182408629731366),(1141,118211527385238),(1142,102266998014131),(1143,2629947),(1144,1044962122311065775),(1145,1843224),(1146,28411970586423007132172302),(1147,3514721),(1148,2892097),(1149,29319919527915765025341469),(1150,2744623),(1151,436900844592824345),(1152,12802477288001504935968),(1153,3416379),(1154,140212952225284553751133286757572687487010),(1155,8412728729038447321295),(1156,1040449725382910154),(1157,1139531116141191322),(1158,3481903),(1159,126456253759655),(1160,16913186911),(1161,1089973926376104090),(1162,1292563883072208918),(1163,3449175),(1164,2810143),(1165,102816485294234),(1166,2547999),(1167,1292563332980850710),(1168,9150404814659709632569),(1169,3800452647788931833870),(1170,16616688732437931716369072554770653190),(1171,1040432131183337622),(1172,1139536064883155144),(1173,9150593984536427307062),(1174,963869287847886934),(1175,14315123807345938333762),(1176,138550546104488),(1177,113811198918822),(1178,120960977592474),(1179,1040432681274695830),(1180,133606032556210),(1181,16309330098),(1182,12617998514),(1183,119861331779735),(1184,1526756559844163590),(1185,8670811988390934077609),(1186,1062978718233223343),(1187,16979329048),(1188,1094504467595583658),(1189,1139534415481421978),(1190,2892111),(1191,1058449279075868826),(1192,3416411),(1193,968388282987126926),(1194,2744607),(1195,13960339654),(1196,13825851438),(1197,1040455772025569454),(1198,1044962120432017583),(1199,1040432130981970062),(1200,1040443126635159694),(1201,7896143326083057901743),(1202,138548934582331),(1203,1612355193964904486),(1204,1053905541636317214),(1205,123157516910649),(1206,8634085096041432768608),(1207,138554371711148),(1208,8265123215508995563547),(1209,16309330130),(1210,113812004274351),(1211,232747236229651964539936358414),(1212,3481969),(1213,2454453842596057850413397265711122),(1214,113813011087535),(1215,129206173802669),(1216,138554371612844),(1217,123159598211216),(1218,792727553399988360),(1219,102816753819802),(1220,3948026603128125538351),(1221,1042418959786412277014991396902),(1222,247607957051759260403119570950),(1223,2170465435547780508135207559380998),(1224,11142315338119445266446),(1225,1612380482732572742),(1226,123153423269945),(1227,2213825487468602064910),(1228,16643465271),(1229,1040450824424702118),(1230,9150639005139001606187),(1231,12617969311018801094687),(1232,66524279136286),(1233,15772434587),(1234,1058466322848465038),(1235,15772434575),(1236,1441218404903419936),(1237,1040455773166624934),(1238,8523422700980582056135),(1239,1058448728581857422),(1240,8523413693780991590574),(1241,1666447868322136114),(1242,13651108582383788974135),(1243,8929260061856581927062),(1244,9335079442422691348680),(1245,166029410254886),(1246,255045873673483133110347685906),(1247,103915594293390),(1248,96218677321870),(1249,11585073225236054728730),(1250,503637843795665278203456558679590902759458),(1251,282280555275775397087943393298),(1252,1058466323049865370),(1253,1121529913046130869),(1254,120410617757883),(1255,1035946125889749142),(1256,1094495120404332698),(1257,1040449725315760270),(1258,13960339611),(1259,10551893412126692425745),(1260,8412710711340798935190),(1261,8412710711340798976150),(1262,968388282987135177),(1263,118211594494102),(1264,247614002861602096447494873094),(1265,99517681959056),(1266,1026944424662982860),(1267,7505377983709173572520184189345890),(1268,16644513965),(1269,1026942225236975816),(1270,1026944424931451080),(1271,1914089222441615402),(1272,1035928531555958934),(1273,1094477526070509718),(1274,1094477526070542490),(1275,11437373169657520209951),(1276,119311374598343),(1277,1094495120471548054),(1278,120960976576539),(1279,1058466322915647686),(1280,6715398548333900587023),(1281,10551929440923711389721),(1282,1094498968359362743),(1283,124807925784691),(1284,134702725243050),(1285,436900847076180000),(1286,423388948615282714),(1287,238048294404128),(1288,127007620407462),(1289,14765744338),(1290,86441664356061815668711446),(1291,15033368672),(1292,74961665921321318558793817),(1293,1040449725517127830),(1294,1013413832088191132),(1295,8486475169637500305608),(1296,32039412254177977467813894),(1297,129206576603278),(1298,129206576603281),(1299,30225285546890752019488808),(1300,1139539913509298381),(1301,76171477256676639001739320),(1302,1099011914909311159),(1303,1035927981598785678),(1304,102815746965565),(1305,26296202859679909463449626),(1306,1657384043480358991),(1307,1058460275534569670),(1308,1094503914618151066),(1309,65889888668765151050661916),(1310,126455716888743),(1311,3468397745861227175958),(1312,1044962122311000233),(1313,122406174417886809864421391),(1314,9298253517067185127626),(1315,1121529913046163637),(1316,69521536631065378811396296),(1317,1950088878576943126),(1318,53332488683599),(1319,133606502392039),(1320,15839617250),(1321,3468402267056396263453),(1322,8670983144970466771151),(1323,12322888965331752706122),(1324,1040428282691272873),(1325,1040450275608510671),(1326,12618090908207934595091),(1327,1441182120482701337),(1328,9150404767373192331294),(1329,262473513392659557448776220706),(1330,15827716260403152658446),(1331,136128068501605072126751667825461470355462),(1332,8523422699330979070151),(1333,252563344724350999822212415494),(1334,120410079993883),(1335,118207567044691),(1336,109411734719749163661615131),(1337,411078048925814595148352666896638757109794),(1338,1878064824006098994),(1339,423364756406353958),(1340,8929206035155875692742),(1341,1067482319471370445),(1342,1121523315976626377),(1343,623996742166823858302160109778),(1344,1094504467595583690),(1345,1139544311555875029),(1346,1139544311555612853),(1347,9335079442422691332250),(1348,12322848430735546228806),(1349,67963555842068352477073370509482319890),(1350,129207382007965),(1351,1378133375638200343),(1352,916177787583101432530488442964),(1353,133605428519127),(1354,11437499272096421175334),(1355,9150593985088197378198),(1356,118207567044679),(1357,1630361895557636173),(1358,69823878770938177635631308),(1359,11843246596168608317472),(1360,1292559484488859662),(1361,1135043461982617789),(1362,125908511481958),(1363,1139544311555645621),(1364,1540348726613663766),(1365,3579091738697773875229),(1366,226503153811488),(1367,127558852821063),(1368,8929264565456276480169),(1369,118761684885527),(1370,120960977158219),(1371,1094477526137757862),(1372,13761721467540317995042),(1373,436900847076114464),(1374,436900847076106272),(1375,13651113095329265180691),(1376,1585320401323024416),(1377,8560329705972183711912),(1378,1089973376687325334),(1379,175934275977248),(1380,3652689537967054798854),(1381,1121521666105204940),(1382,522480785271013458),(1383,232756605736840407239085965329),(1384,111229698818180833809653831),(1385,1094478076094898330),(1386,1121529911972421813),(1387,1896072624640639014),(1388,1044962122311327951),(1389,1058466323519676623),(1390,32040223946947669793529928),(1391,112443752355270242096283730),(1392,8412701705241055846598),(1393,8412701696994047139994),(1394,6937391252185562137352696987500616),(1395,1504255607157899278),(1396,990912328505090250),(1397,193138595101796551330933891078),(1398,1044962121573064870),(1399,8265136760399987286172),(1400,1842027226665984034),(1401,75264635327071961598066839),(1402,1026942225639629000),(1403,86441553801713007995387935),(1404,118211460325577),(1405,103916332564659),(1406,8670996659618042208458),(1407,31435650401717407048925216),(1408,133055538471123),(1409,16711794766),(1410,9150625517433354133702),(1411,8523413693780588937390),(1412,1414162721406165018),(1413,1040450275608436886),(1414,118211393167510),(1415,133603280773303),(1416,1026941125456511118),(1417,8929210537655118815386),(1418,13651108587333000773682),(1419,2072671),(1420,15101280346),(1421,129207784546474),(1422,113259361722383),(1423,113259362132049),(1424,1657381842778980369),(1425,100948885029553636389298190),(1426,120406858768467),(1427,927843788289327131),(1428,232749654376484134973912326158),(1429,73450914556265487358607560),(1430,96768768688283),(1431,846779546095444138),(1432,98967590600734),(1433,1040455773099507878),(1434,1094503917571063974),(1435,1094503917638443174),(1436,8375664084311025746090),(1437,101716571013289),(1438,121510666354899),(1439,1139539913509134509),(1440,842269349196808334),(1441,9335147001363360571567),(1442,1135030266030686301),(1443,1116978476005138460),(1444,1117012560865607769),(1445,2454441465010640245104871706296354),(1446,1134992874111721499),(1447,8486321992267675230262),(1448,1139513522210095274),(1449,1058470170803527855),(1450,118761685926070),(1451,102816149790865),(1452,1657391190574424112),(1453,1657391190574424111),(1454,12064621012759039246370),(1455,481935193277063182),(1456,12214280222),(1457,794657),(1458,1612380483940573254),(1459,13355929156955920621615),(1460,1117005963795832910),(1461,1094503917571219657),(1462,8523233530552564129959),(1463,1135035755065368651),(1464,936862535235256395),(1465,1950150455992967218),(1466,74961924229792541808378024),(1467,963883576465236046),(1468,76171477315281164491440278),(1469,11812593830),(1470,127008962789574),(1471,792729752825061391),(1472,129208119345182),(1473,9298226495469085237418),(1474,33618395852243894345154285752737695237773806026778),(1475,13208386729564038815782),(1476,18112901908010467452966108524538298402),(1477,1657384043480326221),(1478,15772459234),(1479,11812593819),(1480,1117019716348870822),(1481,138555109982313),(1482,2028374673607142817089751238328326),(1483,1008919575893114961),(1484,9150625516330956480680),(1485,1116991675178483832),(1486,1058472370632253582),(1487,8634098664021563957402),(1488,13355924648408021327914),(1489,1058449279075877039),(1490,8412728729038313152669),(1491,124806650757288),(1492,8412557571359201657000),(1493,1135041812513841332),(1494,111613048217770),(1495,1693419988130259000),(1496,1099011914909573335),(1497,16617053857906804222867422093523476498),(1498,68915671624569631903293594),(1499,842273747780321437),(1500,247613398103517356856889974818),(1501,103366643761295),(1502,1040432130981970075),(1503,1058470169796796582),(1504,1135036313881682090),(1505,79168125919262),(1506,1117019716348993711),(1507,1040432681274720431),(1508,13960339627),(1509,11437499272096421175318),(1510,1121521114201645228),(1511,9335079424828693086362),(1512,2129908054257763068531062230843426),(1513,133605361377451),(1514,66801232180508277658476742),(1515,927840490828922958),(1516,8486430115490425069607),(1517,981870484633411611),(1518,708167594684214036332414230542),(1519,8486484121854260568154),(1520,8265123242997524987979),(1521,1035883993079472151),(1522,8633913996085943459883),(1523,118761685925911),(1524,8485749997727039873047),(1525,225322920576877649162462814222),(1526,9298217472873043673230),(1527,1035926881885814886),(1528,1010270902122921203043815292947),(1529,9150620988537844391975),(1530,11437373169657520111647),(1531,3367548648892260790728930442054176270729756678),(1532,175925887361056),(1533,123151745032223),(1534,1441184869798633497),(1535,8265069139324829949967),(1536,6936696433977169379421),(1537,11584825526706189361181),(1538,86441553765684210439553055),(1539,1950125162796302374),(1540,1135036313881764015),(1541,102816149790781),(1542,460569008504977045846151970848),(1543,1116992773615460380),(1544,747805852612901954708832616486),(1545,51680335159311),(1547,76171477315286115515064503),(1548,6863017558368784269427),(1549,127005875372207),(1550,2069053383298060412922936460328966),(1551,113811198918825),(1552,10847144907794660253719),(1553,129204428857489),(1554,8117414163180929892500),(1555,117269494108169190139822114),(1556,1121523314097201318),(1557,9298262516566905512115),(1558,3468343687822224572433),(1559,86441664446142054620454934),(1560,824254950418817166),(1561,51681073422368),(1562,136129065564598588707066758412844681912326),(1563,32039965665507388009103366),(1564,6863008500583537827867),(1565,3579082724899838877728),(1566,111612242813070),(1567,240188780772735502077399400479),(1568,11806740448372448354336),(1569,792372905794208177751364730894),(1570,8043744286519219970071),(1571,544987235649708064),(1572,1044962122311082153),(1573,4243174508307478405146),(1574,13208332681419566997542),(1575,1117005969499996217),(1576,3579091736498683846688),(1577,436900844861259805),(1578,539769061058762446553242501160),(1579,1026919682966642856),(1580,7018293135022669957784852675117087),(1581,108203104088588605979025455),(1582,113648177664765879021682744),(1583,10552672637127210827790),(1584,927843781712404495),(1585,238048025894944),(1586,1116958684124274711),(1587,1116994968679555130),(1588,138555108892761),(1589,106394622638942783173001248),(1590,1035883995898519639),(1591,5801279234161369737517631954739222),(1592,102261091418145),(1593,1135026965347295259),(1595,1040450275608486038),(1596,5801308944721869864786460504481814),(1597,990912328639266973),(1598,1135035761440448555),(1599,129207784521915),(1600,544992186069614648),(1601,119310837670039),(1602,8043618171433854951451),(1603,1040455771018895529),(1604,702640713217220636),(1605,76171477315283363783172250),(1607,138554237378735),(1608,1026941125121343645),(1610,626466576730762747728709083290),(1611,102814739316764),(1612,133049028067385),(1616,871575682010211001658348584992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536538,get4 s2536538 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536538 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x282c1c2838710c9 0x228c38848659162 0x16246504c1580da 0x27cc40b881498eb) (w 0x12ac25f8b85177e 0xb444b3834d021e 0x31d420184050746 0x10242088421182a)) (q (w 0x19f434c885b10ca 0x1ba437286850d5e 0x1fc240bc4ed1156 0x216e1b8837f13aa) (w 0x1d1c40984531576 0x23404f80a5102e 0x303240bc01d004a 0x59460a840505a2))) (q (q (w 0x219420484110842 0x216c43888b090cb 0x1a3424b881710ca 0x1d6a2e8c5d1011a) (w 0x11ac223468d81be 0x216e5b185d0902f 0x2ae2432c1b516f5 0x12b428683cd0a4a)) (q (w 0x54c0b98849108a 0xa1c10481db03f2 0x1af41458177050a 0x1b8c619862b0d4a) (w 0x4c441a87851156 0x210441b884d179e 0x26f45fb48718f42 0xfc395806f04ae)))) (q (q (q (w 0x1e143b6887911a6 0x1e840e088350fc6 0x20643e7828d051e 0x16a430486e90b96) (w 0x22ac31581771866 0x134c53b4ab98f42 0x21144ce88590a22 0xc2c193832b0fee)) (q (w 0x1d3455c846b0892 0x1b8c629865d0d4a 0x1f3c3d081c10dd2 0x216c4388841109a) (w 0x48c5e7884c89a7 0x73438580470352 0xa1c1458875036a 0x134c0b6885b106e))) (q (q (w 0xf241018bb88353 0x282c21d861f070e 0x25455584830566 0x18ac148845318a6) (w 0x120e374867d1156 0x150404584f104b9 0x1abc342838908fa 0xc2c030843c88fb)) (q (w 0xac2ea80290b72 0x54c23e870b008a 0x1411e81db0ae6 0x21e404d88d300da) (w 0x88c1a8804d0eda 0x19f42e584d3032a 0x2064241874d0dd2 0xa3c3c287e3106a))))) (q (q (q (q (w 0xadc1228875051a 0x1f3c42088ab0c56 0x2f4223ec85b0352 0x2b042a08451089e) (w 0xa3423e87f706fe 0x1f8c3c28875051e 0x22ac3578685106a 0x20640d487cf1082)) (q (w 0x8045cd447d90b6 0x6bc2ea81630bd6 0x1e141a880451862 0x1c2c0238195106a) (w 0x31445338a568403 0x2b0422786e90cba 0x15a2dcc8ab0d0a 0x101417588eb05fe))) (q (q (w 0x1b7c20485b902ca 0x1b400282010fee 0xac3b6887911a6 0x71c0e5870b008e) (w 0x1d3423e81b5039a 0x1f8c3c288190906 0x1ba42e584d3106a 0x216c42081a90f9e)) (q (w 0x20dc0268b108403 0x11f6100885b09a6 0x10143b6806d1429 0x295c1ac816505a2) (w 0x1f3c3a684490616 0x19fa241c44d06fe 0x14fc2a0833b09de 0x85e10b80ba8b73)))) (q (q (q (w 0x1c2c0238c3d0891 0x29c2dc81b5039a 0x102422683cf0906 0x1fdc1bf86df1582) (w 0x1974100842f08fa 0x1ba434286af0b96 0x210441a87e31156 0x6a642d81a909a6)) (q (w 0x2f42100c061138d 0xad42a0828f051a 0x1a2431a847d92f2 0x1712241c4a30d1e) (w 0x11f42f144d3851e 0x2ee223ec86b0c56 0x11f4395841f11b2 0x1f8c3c2886b0c56))) (q (q (w 0x1fdc1bf8841106a 0x1756235874c8b73 0x19f45058a6f0871 0x1fc61a45eb8dd2) (w 0x1f8c3c288091146 0x1b42f54689906a 0x114c34485eb9146 0x2943b6874d1032)) (q (w 0x6a4046885b013e 0xe1c20788b08d13 0x1ec227863890e3 0x1db443c8c3f00fe) (w 0x1f8c3c288190876 0x1ba42e5808d106a 0x175a438c7cf10e2 0x187c33681c70396)))))) (q (q (q (q (q (w 0x1d34501829118a6 0x172c43880a10eda 0x1f3c04688090dd2 0x2342f5876c8baf) (w 0x88c0d486890bae 0x27822f5c85b1032 0x136c36f88b105de 0x2b144f3810f0812)) (q (w 0xfa441a8845095a 0x1a6437186bd1092 0x234c002806d0dca 0x1f3c51f86e90b96) (w 0x9442084b90a3e 0x88c34485d70046 0x17ac3b68451089e 0x21c642d81a91032))) (q (q (w 0x674147828d1209 0x11f44868623070e 0x188e0e085e30b96 0x24343158c410339) (w 0x76c24e86210c3a 0x21e403681c113e2 0x26740e08beb0c46 0x20d43f187850f42)) (q (w 0x113c3e7808d1082 0x17ac422876d08a2 0x216c0d486891032 0x1b44f4885c8c43) (w 0x11f424188790812 0x14bc1b882a70b4e 0x6bc4ea8b9b036a 0x20d43f18785183e)))) (q (q (q (w 0xa9e3e78023003a 0xb4421e86570611 0x1b420184050746 0x11f424188790812) (w 0x1f3c41a87e30f0a 0x14be40c831106fe 0x1f3c43c85b91101 0x16e63fb837f0eda)) (q (w 0x14bc311c1b51659 0x2a1431082a70fee 0x23442084b7108a 0x88c34485d70046) (w 0x1d34228844f089a 0x213443881a908a6 0xa9e42d88190bd6 0xeec43c840917cd))) (q (q (w 0xdc4167847d0906 0x14744ea88630a52 0x20dc41a87e30f0a 0x1f3c011801d004a) (w 0xdfc23e8c048a5f 0x1e140e0852f0fee 0x20643e788350fc6 0x1bc5d9447d8eda)) (q (w 0xdfc3958483083e 0x6d429787f70b72 0xa9c23e87a1035e 0x1144426876d10e2) (w 0x1e1440c85eb089e 0x23442088350fc6 0x175c3e78023003a 0x88c42d81a90d12))))) (q (q (q (q (w 0x187c0368898854f 0xa443b688a30cda 0xa9c05087cf0e9a 0x6a4046885b0d12) (w 0xa9e06f876c8353 0x2ea0d4c85b0352 0xf5c32c447d87ce 0x1532241c3c5058a)) (q (w 0x6ba297c0f901f6 0x2c522dcc9a71782 0x120c4e745d78756 0x16e60b885b88907) (w 0x17ae14380271625 0x1886012801d0b11 0x11da32bc4ad1741 0x16b43b746598d8e))) (q (q (w 0x206c247876e8d13 0x1e862638b8c891f 0x12563b784950ff1 0x2c4a42dcb17091d) (w 0x75c221485d814a 0x21c641d82ce83af 0x68244cc32715d1 0x117c48849058382)) (q (w 0x27865be8b04938f 0x279e10385ad0929 0x12524f4c1c10a79 0xee41c8449588be) (w 0x1116011844493e3 0x279a36ac6d51561 0x20ec4f24a679132 0x20ec1c84a6f840e)))) (q (q (q (w 0xe3453781d70772 0x16b410389e714ce 0xc9c42e41d7840e 0x16b40eb891093cf) (w 0x81c2d6848f040e 0xc1618284f683af 0x123e103849503ad 0x12945ea82e110e1)) (q (w 0x81c22d845d08be 0x75a22ec1d7091e 0x117622e8207094e 0x117410389c703ad) (w 0x27ac23441d790b6 0x14f2103c6c7113a 0x213a22ec63112f2 0x5b4517448f935a))) (q (q (w 0x129e0b9851c892b 0x206a27bc1d71155 0x216e42387f9091a 0xcb2438cb4d1035) (w 0x254442d432d867e 0x26b6039872c9223 0x271e0eb809b0871 0x734039824b159d)) (q (w 0x32c07787170dee 0xe8c34140ef83ae 0x1a3634687ea93d7 0x1d7a533c05f0c15) (w 0x75c4504a6f81be 0x1c3a558c48d1557 0x3ac3964ab981ae 0x2ba60eb8a0a959f))))))) (q (q (q (q (q (q (w 0x12d41a486c708fd 0x96c38d4b05949e 0x11da589c7f71623 0x287a58ac2c3058a) (w 0x68a58bc7f913d6 0x18160eb81170c0a 0x293c25a83490cb1 0x2d36450885a8cb3)) (q (w 0x1bb24b9c9731539 0x11d45224a9d81ae 0xd3223ac1d714fe 0x31aa5bec2d10956) (w 0x1fac3ad871b01b2 0x75c55d4b8583ae 0x2c144388b4c971b 0x211a438c1d7089a))) (q (q (w 0x1b8c341895108ea 0x16bc23ac1d71076 0x11b423789730746 0x206c3fc844d10e2) (w 0x37c480858e90e3 0x75c32a490183ae 0x1a145678ac08cab 0x2d3642383110caa)) (q (w 0x113443888290cb2 0xffa438c81b0ff2 0xe8c185846916fa 0x26c4e3858f10b6) (w 0x1b944a886990ede 0x206c226884d0dc6 0x21c42d781d71086 0x11345678aba90e3)))) (q (q (q (w 0x21c4414837f03ae 0x34455c48718ff2 0x2ae62528870938f 0x22725bec37f0fd1) (w 0x27ae42384b713d6 0x102422686370e59 0x75c4388ab91052 0x1d6c06d86fa90e3)) (q (w 0x2ae62d688708df7 0x131c08284c91585 0x2ee631b871a9767 0x203438f8b490c6d) (w 0x3443b0463783ae 0x1d82069c0d30e82 0x163e4118be10b1e 0x1ba44a888f718d6))) (q (q (w 0x2f0622681d70dc6 0x2d8c5e8cbfb0ec1 0x2f0655c8bc117ab 0x1fa44068a6f1579) (w 0x75c2268ab91782 0x75c48a80c294df 0x75c450858e922b 0x167e2cf8a4e8b1f)) (q (w 0x82c02d824d12f5 0x5e405486b30566 0x21d42ec89510c6a 0x1b8c2d4861f0cd2) (w 0x209c3a080950522 0x150c2268ab9103a 0x21bc2b3405b83ae 0x207415982b7051a))))) (q (q (q (q (w 0x1b444ca88270efa 0x167c2d488ab0c6a 0x11c44138a6f0a86 0x16e02d81d710e2) (w 0x12d41a48a8308f1 0x16b44064095949e 0x16e438805b0153 0x31aa105c2c315dd)) (q (w 0x75c22686e911ee 0xdfc3ad405b80b6 0x75c52987408acf 0x113450f83a30b5a) (w 0x17642d6820a8bb3 0x176653788710b3e 0x21c42ec847117a1 0x2d8c43880a900b6))) (q (q (w 0x16e43885ab00b6 0x10b2054c4b5160d 0x75c07245d98416 0xf7c25285d881cb) (w 0x11342c744a580b6 0x2dac64088208b1f 0x11cc390825b0b1e 0x16c204881f104e)) (q (w 0x75c43884a508e2 0x10245268bb88b1f 0x163c02d844d03ae 0x113425284710c6e) (w 0x2574028405b90e2 0x163e1e982b6894b 0x16e43885ab00b5 0x271c38880e30e5d)))) (q (q (q (w 0x211c375876e81c7 0x11343fc874f03ae 0x18de02d87d08bb3 0x18da359c3d91491) (w 0x129e1a4833f094e 0x11ec58286b308fe 0x11ee40d85d90f16 0x1bd223fcb17108d)) (q (w 0x10022ecc707022e 0x31c43e244018746 0x98e49f82628d67 0x11b42378ba512e5) (w 0x113423a87f88f17 0xe8c237846d08eb 0x11d23c5c4c70f16 0x1e2c44e83a308de))) (q (q (w 0x11b623d85b108da 0x16bc2268b4d1051 0x1e2e05685b488eb 0x1fe2438c5550d22) (w 0x2c7c3ca447588ea 0x2d8c01481d1006a 0x4344148a59010a 0x1a4414f827b015a)) (q (w 0x162c1a5855b0ff2 0x2b5426384751596 0x11d62d787d110e2 0x1b74094858d156d) (w 0x11d63e8887108ea 0x4322c5c1251851 0xb2c348829f0c7a 0x11d43638a4708ee)))))) (q (q (q (q (q (w 0x16bc196805b0fa2 0x2d52196c47b08da 0x11d602d87d1161e 0x1c6c0758a9f14bd) (w 0x16360eb87eb0f52 0x2e843db8a5f0e4d 0x1a3c34286350d46 0x54c0658829093e)) (q (w 0x12ac04f82870166 0x1442c681d70812 0x2b542d7844d161e 0x131c565834b0812) (w 0xcb43e8847503ae 0x11d602d847b08da 0x11d42aa809f0509 0x11d602d847b0fa2))) (q (q (w 0x51c0e08b1d132d 0xa241a18153003e 0x2d541ec855508ee 0x2d8c028805b0fa2) (w 0x8ea3cac1d71052 0x1e540fc8bcd024e 0x17ca3cac05b0fa2 0x75c14585f396c6)) (q (w 0xa2c3ca84091052 0x14405780b1015a 0x11d414f829b174e 0x16c23d85af0fa2) (w 0x75c196846d089a 0x154c62485968537 0x43423ac4fd16aa 0x27c142828702ce)))) (q (q (q (w 0x153a142ca470596 0xa143e8454f8382 0x1c32142c7d1161e 0x54c00f803d028e) (w 0x11d623a8288807b 0x7c0a380ed0079 0x144523810d08ea 0xf614f828b03ae)) (q (w 0x291c01e86d70219 0xa1405680af053e 0xd2c1a182cb0ff2 0x2ca201ec5af0fa2) (w 0x1d8439081c10086 0x2be0eb87af12d6 0x27c05980cb149a 0x1024028858d148e))) (q (q (w 0x2ba142c1d7161e 0x2be3b0872101ae 0xd2c2d7844d0509 0x1442f980ae850b) (w 0xd2e0eb87f90812 0xd2c0fc82631409 0x1f4401e82850516 0xcb414d86c708ee)) (q (w 0x16c226846d0b5e 0x1fe201ec81b08f6 0x12dc363844d13d6 0x98e2d7881b007a) (w 0x11fc2048a4d1051 0xf413187f9162a 0x1e2c587403d889a 0xf440d426383f2))))) (q (q (q (q (w 0x113463887a2807b 0x6a2142c7c50f9e 0xa2c597429b83ae 0x2d52196c2b3036a) (w 0x169414482630aaa 0x1e844f28691015a 0xf40b7847b08de 0xd2419f8944815b)) (q (w 0xf641ef8a1e84c7 0x19641318477067f 0x18dc01e80ad162a 0x2ecc0548206815b) (w 0x10c48240a9896a 0x81e3fb876d17e6 0x11ec12688850561 0x704455862b007a))) (q (q (w 0x14431b87bb03ae 0x14410381d7015a 0x2b405486e7121a 0x262a054c1d7007a) (w 0x27c64540ad849a 0xf423d80a9182e 0xb3423b40a98c6e 0xf8c36e42078596)) (q (w 0x16bc05442cb87b2 0xcfc25384768153 0x2a458a803d0cb2 0xa12054c5ad007b) (w 0x16c054803d0b56 0xd2e2cf803c850b 0x75c01d81cd10fd 0x254403c879088db)))) (q (q (q (w 0x228c21d82f30832 0x75c55d8a0b0dc6 0x11d60eb8c4688df 0x11de1bf80e71575) (w 0x1cec3ad809308dd 0x1fac3f687e90fee 0x208c375876088df 0x2af223dc1d70e82)) (q (w 0x34c23d847f83ae 0xacc0da8c0a88f7 0x1e4c3478635056e 0x20341268c3b1582) (w 0x11bc23d80d31032 0x150c22683e901a6 0x1eba237c0a9050a 0x11bc3d4873508ee))) (q (q (w 0x11be0eb80a9089a 0x2b04342842d0ca9 0x16b404a442d8622 0x2b43174477807a) (w 0x13b43d48bd902ee 0x11ee3fb8c4f0fe2 0x21bc31781170159 0x93461d81771042)) (q (w 0x209c4cc8c3a815b 0x2b623d844d015a 0x1ebc3da84ed0a9d 0x2b623d80ad0f72) (w 0x2b2196c32d056d 0x98c02880d3089a 0x2a4105833f08f2 0x75c142846f08ee)))))))) (q (q (q (q (q (q (q (w 0x75c6238826815b 0x1a345b180ae867f 0xa9e1538826815f 0x1fda057c0af00a1) (w 0x14419f8475157a 0x11c4151844d0d22 0x1eba19fc1d7007a 0x113419f87a9157a)) (q (w 0xf40568471050a 0x1a44057433f83ae 0x11c419f82850546 0x2b60eb803d015a) (w 0x2832057c2a30d21 0x33c3b0428583ae 0x20343a088230e02 0xf42d580ac819f))) (q (q (w 0x1a141ef8654815b 0x82c0738ac1085a 0x113439b85ad0f8a 0x1f0c3df8311007a) (w 0x1282105c05b0f9a 0xdfc32a868518e2 0x12943e5433f83ae 0x1c5c12d88951876)) (q (w 0xdfc19f830705f6 0x11c423987c50d66 0x1f3c3e683110416 0x11343e487c30f7e) (w 0x75c056803d00b6 0x70412d887c8417 0xc1e3fb871b170a 0x82c0fc85a31279)))) (q (q (q (w 0x6a2105c0ad007a 0xf42d687c5012a 0x75c02d820b015a 0x1f141a581a8867f) (w 0x2b401e833f08e2 0x16e0eb805b0416 0x704021828b11e9 0x1b40d48761161e)) (q (w 0x75c4ac8307117a 0x25423c826301a6 0xf4165844d0152 0x256056805b0416) (w 0x16c04a82a3161d 0xf42d5803d015a 0x16e0eb80c2807b 0xfba04ac1d7018d))) (q (q (w 0x75c25140a983ae 0x30e0eb849e815b 0x322062c1d70189 0x75c21c40c783ae) (w 0x6a60eb84368193 0xfca105c1d70941 0x75c1fa426383ae 0xc1e0eb83f08597)) (q (w 0x239219fc1d70879 0x75c1ad434b83ae 0xd760eb835c86b7 0xd7a1acc1d706b1) (w 0x75c47a435f83ae 0xfbe0eb88a487bf 0x21fa1f8c1d712ed 0x75c50a43f383ae))))) (q (q (q (q (w 0x10b60eb889487eb 0x161221bc1d70c31 0x75c2d4443983ae 0x11be0eb86e4887b) (w 0x1ba2239c1d70dc5 0x75c373447783ae 0x11ee0eb8a8a88f3 0x228a24fc1d70ae5)) (q (w 0x75c54444a183ae 0x1460eb80508947 0x22c2252c1d715c9 0x75c45d44a783ae) (w 0x154e0eb8acc8a9f 0x6022b9c1d711fd 0x75c47d418183ae 0x16360eb8bdc8b0b))) (q (q (w 0x74a2cfc1d70c3d 0x75c4c441d383ae 0x16a60eb88748b47 0x29822f9c1d714ed) (w 0x75c61f461983ae 0x18be0eb89228c3f 0x10ea31bc1d71825 0x75c334443b83ae)) (q (w 0x19660eb8c2c8cab 0x10ca334c1d718a5 0x75c619443383ae 0x1a460eb8c4a8d1b) (w 0x28aa1f2c1d707c9 0x75c64046dd83ae 0x1b960eb8b228dc7 0x31ba373c1d718f1)))) (q (q (q (w 0x75c55446e983ae 0x1e2e0eb8afe8dd7 0x1b7a2e8c1d70ba1 0x75c15246df83ae) (w 0x1e460eb88c8854b 0x30ba3c9c1d7147d 0x75c34d479583ae 0x1a6e532847683af)) (q (w 0x98a3d0c1af00a1 0xc143aa47a38ce2 0x6c4028430591be 0x21d648c82ca90e3) (w 0x189243ec03b0129 0xac05a462582de 0x106c20f864090ff 0x2216168835c8837))) (q (q (w 0x14244ac8f90159 0xad45fc81b51836 0x82c19d853e913b 0x22861c286850d5e) (w 0xd72451c4210e51 0x114410548a58086 0x24406248ab86e6 0x22ee03785c29163)) (q (w 0x2b245ecaa10129 0x18e2464c86b0d0a 0x672472c3cb00ca 0x4d446d419d826a) (w 0x6840cf805d0016 0x17043048095018a 0x253410548db8412 0x214e0ac885291eb)))))) (q (q (q (q (q (w 0x29ca47dc13b0d41 0x236c15a48ff833a 0x310a46dc635056e 0x10f2491c6350c12) (w 0x31e063893f8b82 0x1daa4acc3450a39 0x2702394c72901ae 0xdfc44a476b82de)) (q (w 0x25ce0818502912b 0x127a4bbc1b50b51 0x25341ae497b82b2 0x26261bf80ad129b) (w 0x262e18082fb13fd 0x28ba0e1c1c310cd 0x4a4274486782de 0xa161d5828489d3))) (q (q (w 0x21124cac3ab067d 0x19e419f49c7895a 0x27ae03a872c8cf3 0x3124ffc1a100a1) (w 0xa1a505c65f0b82 0x1340144a0d8542 0x285619389d51792 0x9da48cc919060d)) (q (w 0x275a50fc18502fa 0xd6a515c35b12aa 0x19e44694a0b9416 0x13dc5564a2f8136) (w 0x292601c80c4947f 0x2dc3e5862f0f49 0x3261d580c8816f 0x29363e286650e81)))) (q (q (q (w 0x25c65c689710941 0x82a527c6bf08dd 0x13dc3574a53889a 0xcb2530c54114bf) (w 0x1d41834a6582de 0x73429f4a6f882e 0x28fc4bc88e294ef 0x35c50148e388f2)) (q (w 0x2a2e33884769513 0x11ca54fc1c1147d 0x283c21e4a7594ea 0x27be4f78478941f) (w 0x11e2550c86d00b5 0x22142734aa98d4e 0x2ae618283f2955b 0xdac1b6831914d1))) (q (q (w 0xe2410543198c02 0x2aee10285bc94d3 0x11da55ec37f0159 0xc444f74acd8cba) (w 0x25403e808e93df 0xc4419f408f818a 0x1ea43db83ab15ab 0x55c4c64ae58f5a)) (q (w 0x12840628277000a 0x11cc48184770b96 0x102c20786409207 0x28ae01d8a2a931b) (w 0xdd61bd83750c81 0xb541bdc7a308ed 0x2ae61e98ab88f47 0x1992577c3a50151))))) (q (q (q (q (w 0x12b42a9466581a2 0x2bfe0a28b7a8aa7 0x2dec0d9804703b1 0x2a8655082b2960b) (w 0x1f3a554caa90a21 0x3443a64b07849a 0x292e525843c962b 0x2f0a58bc1e7093d)) (q (w 0x18242e0819f012a 0x98c30b8bca9647 0xe8230bc41700ee 0x142c3f04b298602) (w 0x2bc25a6c2bb057e 0xe8c19f4b55851a 0xb2c1e483b6970b 0x24940624ba584c6))) (q (q (w 0x1f41238249051e 0xfbc51f85a90b82 0xa342dd4bb3887a 0x2ee6060871d04ea) (w 0x128421b8869184d 0x10f42e681dd1772 0xa3c12480411773 0x18ac15a82b71766)) (q (w 0xc9457e4bb389ee 0x2216442840495fb 0x2af25e0c0730f25 0x1cc1f94bcd98ce) (w 0x10c1af4bd18496 0xfc601c83f097b3 0x21c2536c30b14d9 0x169a438c1b50382)))) (q (q (q (w 0x11ba5eec4cd0996 0xa2c2d44ad795ae 0x2dec0da878917cf 0x8e402380ed003a) (w 0x2c843784beb8b5e 0x1fc42eb87e697e7 0x1fd63f487f50fe6 0x1bb24b6c96d1041)) (q (w 0x2c941834bfb8826 0x2c96237891715d2 0x25625f9cbf30eb5 0x11f42bb4959867a) (w 0x20fc183447d9856 0x1afc3fa81650f46 0xc1e23b846f0ce2 0x1a323fac525144d))) (q (q (w 0x114c5c6483f8516 0x17ac1fc89cc944f 0x25545ec45eb814a 0x13e43fc49558f2a) (w 0x16ac0368c058ede 0x3b404f887e9817 0x6ca43fc0cb01a6 0x2fae11c816d17d6)) (q (w 0x14441fc83f050d 0x304e3468050981b 0xa1c60ac28b17d6 0x109c2cb4c17803a) (w 0x7cc043806b07ce 0x2f5460b4c29846a 0x2bd40144c178b5e 0x2d8c43f80b1103e))))))) (q (q (q (q (q (q (w 0xa1c145868d01a6 0x2d140728a168163 0x1ac05880a5013e 0x16bc2bd842b084e) (w 0x14404384090b56 0x302c1f3887e8163 0x16ac2d78c2b0aee 0x14a072cbeb00a2)) (q (w 0x2ed4015814f0292 0x32c06980ed013e 0x16bc60683e78992 0x2bd658f8b968aef) (w 0x15de60b8beb0aed 0x1540da83710a81 0x2e5c2a0405580a6 0x3c402a81c11582))) (q (q (w 0x25e434287f900b2 0x1dbc02d85e310d6 0x29400b809f168a 0x13ac1f38577011a) (w 0x1442d585af00da 0x165a02acc1717d6 0x7cc60b80550162 0x1560728beb046a)) (q (w 0x440a888bd1661 0x3b40ea81c1163a 0xcc069401180a2 0x1ac0088c050196) (w 0x17ac183842b084e 0x1b42cb84e50812 0x3b2008c4bb00a2 0x21a019c0cb00a6)))) (q (q (q (w 0x1a741cd82c914f2 0x9c00c801f00ae 0x1ae45f9405385d6 0x70458e8b23117a) (w 0x53c0a4803300a6 0x164408684ff09fa 0x9c00884eb0992 0x9fc0b381730032)) (q (w 0x1540a9801f04f6 0x16ac5f5805101ca 0x7cc0fc81db0b5e 0x4611c823500da) (w 0x1502019cb8d142d 0x1a6442184d90332 0x13dc23783ef0d5e 0xdc427e876f05a2))) (q (q (w 0x9c5e4810d06de 0x1b40f9801f02ce 0x2fac02885ab0022 0x20a2029c4c909d6) (w 0x275441f4055971a 0x2d1202ac05506e2 0x20fc02cc0a5013e 0x1442d585af00aa)) (q (w 0x14e5f5801100a6 0x12e427382e7010d 0x8e40fc832918fe 0xe8202ac0530022) (w 0xdac01480310056 0x2eac579403190c6 0x1ae2d589cd10ba 0x1641b889710edd))))) (q (q (q (q (w 0x2c6052809f13aa 0x165c23e8b450065 0x1624035837107f6 0x640138bc906de) (w 0x7cc2bd8287003e 0x14c25d84e5046a 0x16bc2d580550162 0x7e403682390022)) (q (w 0x21842cb4033982a 0xc9c43f821f040e 0xf9c01881471852 0x8d40fc827b053e) (w 0x27c0658beb0b56 0x3b401580110092 0x2cc2d7803301a6 0x34c076809f0056))) (q (q (w 0x7cc2d780330196 0xc615180e28023 0x26ac4e983290975 0x14e4d185a48067) (w 0x234a009c02d0025 0x7042a0402d927e 0x1ae17a88fa80ab 0x2c609f89870219)) (q (w 0x98a059c1291665 0x5c44af407780ee 0x8c4af862081cb 0x4340918b7a828f) (w 0xdbc19e836c82a3 0x1284467859e82cf 0x81e26f850083ab 0xa2210fc0110481)))) (q (q (q (w 0x24f211acbc913aa 0x7e42ac821d0b3a 0x2c3c10d826484f7 0x1fe2132cb03027e) (w 0x1fe213fcbd7053a 0x49c587827f0542 0xad4311805084ff 0x16c435862b17f2)) (q (w 0x27c39d875b01a2 0x1b40fc8289011a 0x32c4c286fa85d7 0x28f40e0888705eb) (w 0x54c0b68051025a 0x8f4087828b05d6 0x24f413f81f904ca 0x22d43f4412d83f2))) (q (q (w 0x1d6c043805b17a6 0x17e403687770fa6 0x1c267886b0242 0x221c25b862b132e) (w 0x14413d8bf90382 0x52c57f817305ea 0x6245eb8131028a 0xa2c10d82eb02a6)) (q (w 0x4b44f98ab7127a 0x21a090c1f90446 0x4b613d84b713a6 0xa2c507414b956e) (w 0x7c013812c84cb 0x52a096cab702e6 0x70429f85210a3a 0x14463186b9004a)))))) (q (q (q (q (q (w 0x7e4144801d0366 0x27c0718ab7048a 0x8d41b8812d0512 0x704028412d83f2) (w 0x52e15a81b5171e 0x114c105427b8c56 0x23dc3b785ad0ec2 0x2e3c028427f8c66)) (q (w 0x1d7c13f814a85d7 0x9ec435805b192e 0xdc4587828b01c6 0x8d4052809f011a) (w 0x28120a5c06d03f2 0xdbc2c484b707fa 0x1ad4266810c846b 0x8d409384e10ab2))) (q (q (w 0x62400f802706de 0x4b40a589f51472 0x24e2096cb0f03f2 0x27d40c480b1174e) (w 0x2c610d813f03f2 0x7e42ac859d0439 0x2e9c1cc890e8297 0x741b7814b09c2)) (q (w 0x4fc10d80b1004a 0x2c3c0968243047a 0x2b4a090c12103f2 0x7e411e82430162) (w 0x4b608381fc8163 0x2b20a5c4110185 0x87c11d41898822 0xb141dc8a8683fb)))) (q (q (q (w 0x62e265818a8437 0x4a10ec0d717a1 0xb3410d40138202 0x87e07b8a628437) (w 0x51a11ac2510c2d 0x3642194147803a 0x9ee15e88e481b3 0xa6a13fc17d10a5)) (q (w 0x36c23642cd8af6 0xc1e2bd85d085eb 0x2e9a19ec57b0db9 0x16d21ccc2a1053a) (w 0x26843aa439b814a 0xa5400381f087cf 0x124c2428bf513ee 0x18d42e085130566))) (q (q (w 0x10ce31b8bf487f7 0x11b6431879f06d5 0xcfc0d4808d1801 0x81e17e820688fb) (w 0x2b5a009c01d0025 0xbf6410882512da 0x137e38f80730f59 0x13fe39680730f75)) (q (w 0x15de3b78c7310b5 0x162638b825b0f9d 0x1646520814914b1 0x1d6c3f4809b0f7d) (w 0x169604d8ad48b3b 0x1ebc3908bc10f89 0x3122dac761101a 0x1a5a2c6c58d190a))))) (q (q (q (q (w 0x2f0438d45d1827a 0x185e49f80c48bd7 0x1282311cb6f1035 0xe045c6469780e6) (w 0x80c0f840dd81ba 0x32c05c80d28d6b 0x1bee0e688e28dbb 0x1b6e413886f0db5)) (q (w 0x1e921f3c3e70ed9 0x96c216479f960e 0x1ea42f587be885b 0x1bc22f5c75b0fd2) (w 0x23240624853839a 0x21fe0e685a890bb 0x48c4a18145156d 0x22d65ff8760910f))) (q (q (w 0x2a245ec9650fa1 0xf0c22548c985aa 0x62c28f43c38892 0xc9c648418b8a32) (w 0x239604083f4919f 0x16a2487c1711609 0x5e410f493990aa 0x96c3b6427384e6)) (q (w 0xbcc05549438e22 0xbce2d68bd48157 0x21124b2c8530b51 0x21124b8c7b71352) (w 0x13bc3c287e31712 0x14fc26084ed09e2 0x12b41a649858a82 0x34415b49a185aa)))) (q (q (q (w 0x26a65ed8c8481a3 0x19524d5c2910e75 0x30e43d6465582b2 0x28e60e0853e942f) (w 0x20543fd89a11025 0x1b7c41347fb9032 0x103c22b4a3d8fee 0xf2520c20b112e)) (q (w 0xbc43204a6393a2 0x14ec1e8834d0a46 0x1b8c2768baf095a 0x2bc42dd85f5023e) (w 0x2a545e5828d0016 0x1a64441843d0a26 0x71c27b86af08de 0xcdc28545f58396))) (q (q (w 0x4d426b43318662 0x24fc45841358276 0x1c3c073872094f3 0x1f3425687ca8e1f) (w 0x2b4e5a787b6956f 0xb3a56bc411094d 0xb2a4c5cadb1316 0x11840714adb9516)) (q (w 0x230c28f4af397aa 0xca44be451f8a32 0xf845b582ce9187 0x2bfe04d833e87c3) (w 0x293c2a64b058756 0x236a58fc1db160f 0x2862591c1bf0072 0x164c0fe4a198b56))))))))) (q (q (q (q (q (q (q (q (w 0x20cc2a387fe9667 0x151e26284bf101e 0x1d9c3af85d70ed1 0x20ce42a8a3e8fff) (w 0x28fa5a7c245153d 0x2c8c21e4b63848a 0x2dae2d588289647 0x1cb43b78c731405)) (q (w 0x1e2e0e0878a9407 0x1b823b8c3290ee1 0x13424a46e18652 0xbc5e48028892b) (w 0xbe02489d5063a 0x1d3a18ec0eb0e1d 0x7043d0470f8b56 0xc743a04b6f836a))) (q (q (w 0x2e5e01a83ee9713 0x23a4117807d03b9 0x2dec39b872f021e 0x71c02886ef16ae) (w 0x6d40e081cd0396 0x10f431a85130562 0x1ce43a18735181e 0x278a158c70f0e9a)) (q (w 0xc742d449e38206 0xb340948b7b036a 0x1d04387874d0562 0x2b2158c74f0b5a) (w 0x2fe431988f7168e 0xac4028870f063a 0x1d3c2d6874106fe 0x1d042d6874e815b)))) (q (q (q (w 0x2d1e47184a68563 0x1d045c48bab8382 0x1c3c3a6874f0b5a 0x2f441bf82b097a3) (w 0x6cc5b9843c97a3 0x24f414381db003a 0xa2c3a688bd02da 0x74a5b9c70f0e6a)) (q (w 0x1c3c39a874d063a 0x1ccc5b985ad0e82 0x1cfa5ebc0ad17a2 0x19040b286b108a2) (w 0x1064208841d089a 0x129c5c68af10e96 0x1d24013828d0bea 0x2d5c6118b6f0e6e))) (q (q (w 0x73415786ef008e 0x1d041bf8bd7036a 0x1cd46078b730b5a 0x1d3439c87310e86) (w 0x2f4439980ad0e1e 0x2dec0da8b46815b 0x2e241bf82cd0252 0x1c3c3a685ad0e82)) (q (w 0x1d3c0568bd10e66 0x3b46448baa815b 0x1d34026804900a2 0x1d04056873b0e1e) (w 0x2d9443845f58b5a 0xc7423c8a3f1172 0x1d343a3829b181e 0xb442d687410e1e))))) (q (q (q (q (w 0xc76056873b06de 0x1cf420880d3094d 0xdac1b8831d13a6 0x2b439d870f0e9a) (w 0x1d3c2fa85ad0e82 0x17d65b78540863b 0x45c39a82cd0561 0x259c08781b300a2)) (q (w 0x17d41b8836d05a2 0x13dc23c86af1172 0x1c3c3a6874709da 0x2bbc03f872e8beb) (w 0xe141c3841104c6 0x1c3c3a687310e86 0xb4423789170e7e 0xdc4462873d06da))) (q (q (w 0x9c01085f5064e 0xac4056873b063a 0x1d04069834a815b 0x2b45b7874f0b5a) (w 0x9c387874d09ee 0x2e42056c31d0042 0x124a0a6c4e5029a 0x170428982b70866)) (q (w 0x19cc4cf42638c6a 0xc7644a81768563 0xb3a219cb830a35 0x2bec10b451b82ce) (w 0x2a9428d421783f6 0x296c1dd851b85ce 0x1c3e63688208beb 0x69601a81a51559)))) (q (q (q (w 0x3dc07d8ba10f05 0x208c55887ea8e67 0x3dc07d850c8e7b 0x1d2e46c89248e8f) (w 0x2a7a44ac08d0941 0x95c51f48c58496 0x16b442541bb8376 0x1284030833e924b)) (q (w 0x2ab623b867d0132 0xc2c22688f506b5 0x110a558c44b088e 0x21ac185868514a6) (w 0x2ac404680c51416 0x108621082a494a7 0x8b219bc3370bcd 0x144c03984a104d6))) (q (q (w 0x105c03b45e7887a 0xdfc1f6835c80ef 0x84c49344178dbe 0x289e0738a268427) (w 0x106a558c02706dd 0x24dc16648bb9176 0x1ca445182a495df 0x1ca62d588491932)) (q (w 0x212a424c1290599 0x4f427347298e52 0xe3451b44e78292 0x1ca44928824871b) (w 0x20960c68b388e53 0x1284507826b086d 0x2f1c41282829097 0x692412c1290356)))))) (q (q (q (q (q (w 0x9ba0d2cb2109d6 0x11ac1d184490616 0x14d42f9426f902e 0x228e23c88b9170e) (w 0x156a492c1ab00a1 0xc2251bc3e307b2 0x2d5c0284afb959a 0x2cd659a87289643)) (q (w 0x24ba031c0630a99 0x1ca259cc44f08a2 0x27f453a48c19182 0x1fda4fec1e7162e) (w 0x23ca53ac70b0076 0x133410c4b4780e6 0x15762ae87288433 0x9d2066c0cd0e2d))) (q (q (w 0x25f20f1c29303c6 0x16f2149c2e7004a 0x91c1d58067052e 0x8c416582b50492) (w 0x21ac2e389170c56 0x20424289150bc2 0xdbc3dc810f05a2 0x2c5440c874d0366)) (q (w 0x13401281471012 0xa4c3b680a5013e 0x99c0468785106a 0x2112033cb2d036a) (w 0x1ca425c854f16a6 0x25f4090810f05a2 0x13401284950366 0x19e033884106a2)))) (q (q (q (w 0x13d206ac0d50e55 0x246c1438b9b031a 0x2e6a033c067183e 0x8ce2e889370466) (w 0x178c4bc865b0349 0xe0c119806d012a 0x36c0da803503e6 0x6963b680470e16)) (q (w 0x6d438580db0b51 0xa2c0d981ab008e 0x309a0f9c76d050e 0x1c742d48a0f038a) (w 0x4c43c288350fc6 0x247c43e413181b6 0x1fdc06d8131038b 0xa1c145828903b6))) (q (q (w 0x1c2c08787b90eda 0x27d4097813d16ae 0x2062098c06703e6 0x1a6a0f9c84516be) (w 0x56c3b68b150082 0x1534285817d0762 0x211425683111742 0x2f3c3a68123177e)) (q (w 0x1afc353884d0546 0x1f8c40c846f08f2 0x1fdc0ca8267106e 0x76c48982870972) (w 0x4c442080670e52 0x39c4bb8b7a8467 0x252c3a68123104e 0xa2c41b80a3179e))))) (q (q (q (q (w 0x15341d1884d050e 0x2114256846f0d7e 0x76c48982330ef2 0x4c425c87291082) (w 0x2d045cd41318512 0x8ce0b7891b0ed6 0xa1c5cd802112fd 0xa4e119816f1236)) (q (w 0x52459b81a51225 0x8cc1498a59024a 0x19c3fb81310512 0x1db20d2c01d02de) (w 0x2732119c70b01aa 0x244a149c3bf0042 0x275c04684bb178a 0x69414984770b96))) (q (q (w 0x1c2c3b687f70466 0x5b40984293808e 0x172c4eb808d0526 0x1c2c3fb876d08ee) (w 0x1962149c0470466 0x1c2c3fb876d18ca 0xa4c40480470466 0xa4e04686168467)) (q (w 0x1a0c42083d50aa5 0x1ca425d83a909d2 0x24bc5a387b90162 0xb44006808d0b66) (w 0x1b4413835f13ae 0xe041bb865b0b96 0x11dc32c8aad06fa 0x20d43f181f308f2)))) (q (q (q (w 0x211440c83110f0a 0x1fdc3b6803501aa 0x2132006c233034a 0x11c38540d58b5a) (w 0x28fa006c04d001a 0x185a0d2c3e710a6 0x8ce3fc81f38086 0x1c421bbca9d0de1)) (q (w 0x3a61bb80e901b6 0x4dc0f3824704e5 0xc9c2328c7a84e7 0x22644f8844286ef) (w 0x241c57c437d864e 0x292a1bec37d13da 0xe0658b81e70336 0x1db21c1c9490e51))) (q (q (w 0xefc394439f873e 0x7fe2a181fe877f 0x1ca20fac1f50e51 0x15b439441f783ee) (w 0x15662ac87288aa7 0x1ca22abc5570e51 0x12d4394455b8ab6 0x12ee2a184ba896b)) (q (w 0x1ca22a8c5510e51 0x150c1e245558aaa 0x15b62b78728878b 0x1ca21ddc3bb0e51) (w 0x7e439443bd877a 0x15be2a1862883f3 0x12e22dec9d10e51 0x281439444b98a86))))))) (q (q (q (q (q (q (w 0x18a64f987288bc7 0x1ca232cca7f0e51 0x224439446839506 0x1b1e36387288d37) (w 0x1ca2367c6cf0e51 0x2a04394456b8ad6 0x213e42787289013 0x1ca235bc6b70e51)) (q (w 0x150c24546878d0e 0x224646a87288917 0x2b1244cc543136d 0x291439448d58a86) (w 0x25265238728923f 0x1102489c5431225 0x15e439444418a86 0x25fe59587288af3))) (q (q (w 0x1ca24dbcbb10e51 0x28b439446ad8d5a 0x232e465872893a3 0x1ca2428c8510e51) (w 0x27ec39449d797a6 0xd961b2872893e3 0x1ca24f9caa70e51 0x2a1439449cb9396)) (q (w 0x1e6e3cd872893f7 0xc0a502cb790e51 0x150c24143038a86 0x28b65a187288907) (w 0x279a36ac5430da9 0xf439449e78a86 0x1ac63588728807b 0x1ca2522cb0f0e51)))) (q (q (q (w 0x27d4394448f891e 0x291e59b872893eb 0x1ca2090c1210e51 0x150c58040b18162) (w 0xbf62a182fc9497 0x1ca2019c5430065 0x150c096493b9276 0xf0e2a183c2825b)) (q (w 0x1ca2531ca630e51 0x2a4c3944887910e 0xf861f0872894ff 0x1ca22a1c5430a8d) (w 0x28dc39445478bea 0x1ca642a89fe8beb 0xa3c13881790569 0x92412382250b76))) (q (q (w 0x26ea138c5cd0c6a 0x27fe3e1881502b2 0x163e27b862b0b1d 0x43251bcc691051) (w 0x10da540c1d1039e 0x8c6124a8383ce 0x11e4256849a950b 0x2a4e3f887f30937)) (q (w 0x1a9c4f78bdf0a19 0x43c2f94a9d88f2 0x1f342a787ca954f 0x2be62768b86958b) (w 0x43c09489ff00a1 0x14fc035853c93ff 0x1f2c62d87a480d7 0xe1c3d54b018f9a))))) (q (q (q (q (w 0x1b2636483cc8f57 0x2c3e3e286df0f7d 0x22258ac1e712f5 0x63415440899516) (w 0x1c5406b87548553 0x2cae1d185568e2b 0x302259bcc091585 0x58c27a4b43896a)) (q (w 0x29362f28a4c89eb 0x2d4e1168c210455 0x1e943d6802d0ea9 0xbee17d899a96af) (w 0x2f521c0c381018d 0x16b4069447188e2 0x6f40d0447188e2 0x2fc38e85bb0222))) (q (q (w 0x246648c80948223 0x11765fc81c108b9 0x1ecc53f89290f75 0xb0c04289d89337) (w 0x1ecc1df8a7f1336 0x12924ecc8df1337 0x1b7c3d744a58756 0x1faa5afc7150f52)) (q (w 0x2fec3804b6596ee 0x2dde036892296e7 0x432563cac7126d 0xb1e163826104be) (w 0x1c8a159c24d0565 0x16b441d40eb81d6 0x2e0e22685a696f3 0x42c39180d71661)))) (q (q (q (w 0x20ea391c109020a 0x7ec49d4b878b56 0x3ac2d44b898216 0x13925cdcb79103e) (w 0x70426484c7154e 0x3fc04e8810954f 0x44c08c85a708d6 0xa2c146828f0e8a)) (q (w 0x168c334897b0be6 0x20c40ac8aa717de 0x12f426684c714a2 0x207c3ee877f0996) (w 0x24ec0ed87c916f2 0x42c08280510382 0xa6c40f409d8212 0x131c26488f116f2))) (q (q (w 0x2742d58b890233 0x93420882a4813b 0x24ee3d58b8c8b47 0xa342d3844d03a6) (w 0xa9450784190516 0x1dfc26584bd099a 0x20dc5bc881f0fba 0x88c082810b1242)) (q (w 0x46225ec5ab0212 0x1c8c25e87b30b56 0x9ac14241198f92 0x11ac5f788110bae) (w 0x43c2d384e5089a 0x17cc3a2828b0d7e 0x131c3348b9b08de 0x207c26584c9099a)))))) (q (q (q (q (q (w 0x42c08281c116f2 0x12f602881590212 0x45c3d985ab0535 0x2de440f84cf0be6) (w 0x175e02881590382 0xdfc4dd88fd0611 0x138c3f7810f05a2 0x175c4168aa509ca)) (q (w 0x207c26484c71022 0x2004028815916f2 0x11ac2d34309897a 0x19a45cd87450516) (w 0x29440e088310612 0x1334263811900a2 0x1f245bc881f0996 0x42c0828931013a))) (q (q (w 0x21c40e9409d8212 0x12c183812f0f66 0x29a43f7870515b2 0x2e1c41b84c91582) (w 0x41459884f311ee 0x207c26381090216 0xc1a08cc72316f2 0x283c490812f91e2)) (q (w 0x4642268bdd0516 0x42c08287230992 0x131c5bc881f0212 0x2e1c2d88b87106e) (w 0xc1c490411996f2 0x1fbc2cb8ad9106e 0x131c5748ac10812 0x2de440f84c9099a)))) (q (q (q (w 0x42c0828a9f048a 0x13dc34287230212 0x20ea184c11900a2 0xa2c184844d0b4e) (w 0x1c8c08c80510d1a 0x14208cc4cb099a 0x168c34687b3025e 0x16ac3a2883701ce)) (q (w 0x131c2d3828b0546 0x207c26584c9099a 0x464496809d16f2 0x276082810b0212) (w 0x24c2097c38914ed 0x424082844d013a 0x42c50c409d8216 0x4645bc8109020a))) (q (q (w 0x2de440f883b15d2 0x2de440f80eb013a 0x3ae02480ec813b 0x214c2d78943147d) (w 0xff44ab839501d2 0x250c2104105810e 0x1d8438885990eda 0xda2082c10517aa)) (q (w 0xdba084c0490c02 0x2f545cb410b8092 0xd9c04e806d0722 0x1b41f74119820a) (w 0xda601a81050613 0xda406580b501c1 0xf74085801d002a 0xfba05ac11907b2))))) (q (q (q (q (w 0x2d41b7410b8072 0x46604d8678816b 0xda637f86f70dce 0x263c0cb8253056d) (w 0x2ab4554803f0c56 0x12b41f784f70376 0x1bfc1b487090242 0x1bb438383270652)) (q (w 0xc2c1a887030df2 0x151a085c3a30216 0xce26780331422 0xda2129c1bf07e1) (w 0x43c11c82530512 0xc9c01380250066 0x3a418583a30216 0x4141fc80b506da))) (q (q (w 0x46443b410b80da 0xa2c14086f70233 0xe42129c6ff0b52 0x11f405d80f307ba) (w 0xcfc0d489a9089a 0x2ee555809d0746 0x16c12b80370e95 0x18d42e082b7012a)) (q (w 0x1c7c3e1828f087a 0x2ec3eb877b101e 0xde074828b0502 0x6c01b80e90b51) (w 0x6cc11c825306da 0x9c01281af036a 0x3a40858051064e 0xe8c08280b50616)))) (q (q (q (w 0xde05a802100da 0xe540288bd5153d 0x8dc122836d0366 0x2d401380370092) (w 0x165c27580548177 0x1afc2a6896d0536 0x76c27b846f0d5e 0x6cc019823b00a2)) (q (w 0xeec1b883f90746 0x13b417e403387b6 0x165c14d88271042 0x16a085c10f0a02) (w 0x15435c85c118e6 0x14427585ab0512 0x42c4af830315b2 0xfe403680330472))) (q (q (w 0xeec25d83db06e2 0xe54300839317aa 0x12405d810506da 0x9c1948327006e) (w 0xce04e80b5004a 0x21a01bc09d0211 0xff404340338066 0x7b442640338066)) (q (w 0x104437d870080ab 0x2ee1e98a9e816b 0x212082cc7d0385 0x5641c740338066) (w 0x10fc59e41098382 0x6be04e82ce8217 0x24a20e1c09d13b5 0x2741c841ed813a)))))))) (q (q (q (q (q (q (q (w 0x8ee04e89e4846f 0x227a129c09d0bb9 0x27432c4257813a 0x43604e810c8503) (w 0x2182167c09d1595 0x2742324369813a 0xe4604e86b6871f 0x215a1c9c09d15c1)) (q (w 0x27434e43d9813a 0xf7604e86ba87b7 0x2a1a1f8c09d1371 0x2741fb43f9813a) (w 0xe5e04e839687ef 0x2ea2210c09d120d 0x2745da443f813a 0x11f604e86ac88cb))) (q (q (w 0x2b8a1b2c09d06c9 0x2745e744bd813a 0x132604e8c94898f 0x27b2247c09d091d) (w 0x27445644cb813a 0x138e04e8c56899b 0x2bf2272c09d0c01 0x2740a84501813a)) (q (w 0x11b604e846c82a3 0xc622a3c09d119d 0x2741f04319813a 0x175e04e898a87c3) (w 0xdda2eec09d1459 0x2741be4377813a 0x180604e8a8086fb 0xeda04ec09d0851)))) (q (q (q (w 0x2b6c1e480651282 0x128402082d50f46 0x89c51f406587de 0x1ef45188bf8876f) (w 0x234288815302b2 0x1a942e5862b018a 0xaec30186071126 0xa4c41f43c9857e)) (q (w 0x67c0a988dd0f7a 0x2b345ec42938792 0x1f5404086ea8793 0x104e20987188853) (w 0x180e52d803318ed 0x15ce3ec85730e31 0x26d2303c2cf0c05 0x2bfa32cc2bd057e))) (q (q (w 0xf22334c2bd0576 0x1f4c1e4c2bb0572 0x70c03684888cf3 0x1a7633487588387) (w 0x1f8a1b0c4eb06c1 0x16bc3ec46ad8b56 0x1aee2d587e48d6f 0x1f940e085ad0ae5)) (q (w 0x1dc38c45738f1a 0x1ef4527865880ef 0x1f5415c80768cb3 0x1a1c1f887e480ef) (w 0x19a2373c3bf064a 0x1bb63eb86eb9556 0x88c24a87bd0dce 0x88c24a46e78ae6))))) (q (q (q (q (w 0x224437646f98ae6 0x12dc37c86fb8f7a 0x1bea373c2230dce 0x15cc11184b7092a) (w 0xefc33b87708df7 0x1ef437587d70bae 0x15cc37386fb0df2 0x1aec3f145d78eb2)) (q (w 0x10a433788b9069a 0xafc15c85d70eb2 0x16ac60444298fbe 0x2d343fa8aa88baf) (w 0x13c40ef85d70fc2 0xd3426a854d0fc6 0x11e434c86bf0d4e 0xaec15c826708de))) (q (q (w 0x65415e87db057e 0x10a425c86590ae6 0x1adc3f144298fbe 0x1a6432d834d10b2) (w 0xaec15c846f08f2 0x1f7c21487d3057e 0xdfc07388f48853 0x11ac3ec873910b2)) (q (w 0xaec15c844d08be 0x2cfc2c8810c81cf 0x12d45a1816f13e6 0x175e19383dc8b23) (w 0x1f4c30182e70725 0xae42d687d910b2 0x1dc1df84290576 0x11dc32e86710d5a)))) (q (q (q (w 0xcfc05287d680ef 0xaf415d8797011a 0x4b45a8810c8727 0x2aa40a987e5183e) (w 0xafc15d83930fc2 0x15cc23b867d0446 0x196415e82bf163e 0xe361c6823a8727)) (q (w 0x1f64214c5ad0fc9 0x1f4c23b865d10b2 0xe4e15d82b90726 0x1ce4057869d0f79) (w 0x6a42d687d908a6 0xe4c3f280770fae 0xaf415d84770cfa 0x164444840778ae6))) (q (q (w 0x56430d4393896a 0x28407187bd0e72 0x15ce3f0808d014a 0x2a230dc0750e31) (w 0x11bc48b84138826 0x10a43ec82bd0572 0xcac0c546598faa 0x1f940738a128cdf)) (q (w 0x70a073c659077e 0x27540e1c44d06e2 0x2724046875901be 0xefc21487d9117e) (w 0x19de07387d30cb2 0x28543c681c10ae5 0x2843ac80d30386 0x284c2de808d002e)))))) (q (q (q (q (q (w 0x39c3e98677064e 0x10a43ec8659077e 0x17744aa878c802f 0xae452287590062) (w 0x1f9403b87a70576 0x4843d3403180da 0x2912018c03100ee 0x7e411e813f0732)) (q (w 0xa8452240e78c52 0x1f9407389fb021a 0x18a40fc823d027e 0xc603b87a70062) (w 0x1bb2073cab112bd 0x1d6401887bd002e 0xc6566835e802f 0x5c15e82bf160d))) (q (q (w 0xae420987d4827f 0xa4460141c3857a 0x9140fe87bc8543 0x37c2d48a3f04d6) (w 0x43c09f87d90eb2 0x1e9c237869909b6 0x1f7c15c82bf00ee 0x6640d8878c8827)) (q (w 0xb343f18413036a 0x1a6401a84db021e 0xae423783ef0942 0x1e9c3ac80df057e) (w 0x1b43ef87d900ee 0x76c34c88d08827 0x1f7c209813f08de 0x1dc3d382bf0572)))) (q (q (q (w 0x245c1ec81c28827 0x28bc036867b006a 0xaf415d81190cd2 0x104c3ec875901be) (w 0x281c5a7823e8233 0x37c00b8035134a 0x1dc3d387d90eb2 0x314135889c847f)) (q (w 0x172c0ed8635047e 0x37c279813f087a 0x1f6403b87a70eb2 0x8fe08c87d70826) (w 0x1b401988951391 0x1f643ac80df047e 0x1f5c28081190fae 0x1d6433c87bd0232))) (q (q (w 0x8fe1e487588233 0xf2630183691211 0xc9400b844913ce 0x104c11f87d3014a) (w 0x292c50d423f8232 0x104c00b83258c06 0xae402186148ae7 0x8fc3eb87590576)) (q (w 0x1f6406c87188c53 0x15cc3ea87d70eb2 0x8fe11f86290fa6 0xdbc4ab80491651) (w 0x180c17383290d56 0x25522b9c1730826 0x1d6406f82bb0572 0x2b6c3ea46298fb2))))) (q (q (q (q (w 0xaf415c87e50ae6 0x1b431487d30232 0xae456d4119847e 0xdc43c5423f857a) (w 0x2b64204895709d6 0x8fc3ea860305ce 0x1f643ac80df00da 0x5c08c84bb0826)) (q (w 0x37c0e082928ae7 0xf6401a87d90eb2 0x8fa149c4130fc2 0x15cc14987d50c36) (w 0x1d6433c81190eb2 0x257c0368b968233 0x2aa40ed8153124e 0x37c15f82bb027e))) (q (q (w 0x1f6403b87a70eb2 0x4fe08c878d0826 0x216211fc2e71185 0xa4e3ec82bb0572) (w 0x70c149823f0fa5 0x1b04361865b0ce2 0xaf415f81db0a9a 0x4643c687d9002e)) (q (w 0x5e09f87e10826 0x257c0da803507e5 0x1b4122817116f6 0x37c00b8927178e) (w 0x1e9c09487d90eb2 0x104c08c878d00ee 0x95a00bc13f0fc2 0x1de1738603084a)))) (q (q (q (w 0x16e200bc429002d 0x46625a895b0b5a 0x16bc1c882c50501 0x155c2ae82190a56) (w 0x2cd434d8143096a 0x16bc1c8413f8706 0x1bcc2ac41c3858a 0x6bc20284fb0472)) (q (w 0xf8409f81c30782 0x2cd425a83831636 0x247a09fc1190d36 0x27ec28181c38586) (w 0x4fc013818b1396 0x2cd434d8143096a 0x16bc14041198232 0x6bc17283c10b5a))) (q (q (w 0x4fe08c84b51636 0x404281832912fd 0xe0c1dd81438a62 0x4fc1628b1b0f36) (w 0x214210cc5af096a 0x2e442818239166e 0x14c40a181010806 0x2c6c1f0879b0706)) (q (w 0x12d409f86cf058a 0x4062d682190b5e 0x4fe171831b035d 0x50e08080271011) (w 0x14542d682c9123d 0x2b0a10cc1010286 0x8e625a810303ea 0x291c11c8b6d0315))))))) (q (q (q (q (q (w 0x40c2484239896a 0x8e41038503029a 0x40c5ba414d896a 0x5cc0a68579140a) (w 0xa0417483fd0b72 0x16b408c84b50b5e 0x86408081430a2a 0x14542d681c28233)) (q (w 0x6ba080c1010286 0x40408c84b514f6 0x1c2080c2190286 0x1d82038c01700de) (w 0x1f9a08cc7210d2e 0x28fa0a1c71b1512 0x153206dc1cd01b6 0x2b1a0a6c4d50802))) (q (q (w 0xd4036863510e2 0x2af442e88810d1e 0x1cb20e1c37f0252 0x1184254420784b6) (w 0x8fe1b9820a8433 0x1f1212bc3b9035d 0x246c08642938b5a 0x5be0b7876b1682)) (q (w 0x2fd215cc683035d 0x144c24282310d6a 0x291a15dc0170b82 0xabc49d42bd89fa) (w 0xa6422982af802e 0x1dba15fc1c70396 0xd842ac431b81ae 0x6bc1f08b0a86c3)))) (q (q (q (w 0x20240138b1a8707 0x12d434183830a52 0x129c2298b7c8723 0x25cc11c43b995d2) (w 0x40c09543c183f6 0xd040b883c10af2 0xeec1c182c31636 0x100a095c4b510a2)) (q (w 0xf841c183c18776 0xd0463f812a8707 0x147a095c383096a 0x15c57a81c1163a) (w 0x8e4643814f0683 0x269c0808579021a 0x16320a7c051096a 0x1fe402181a30b36))) (q (q (w 0x2a8c11086dd150a 0x7d45c88559021e 0x4ac5c0814f0206 0x21ec00c8a6300a2) (w 0x5ac0b98809068a 0xb24011802702e2 0x12d41c18b1b02a6 0x272c08640278202)) (q (w 0xd02095c4b50dae 0x43415e813d0282 0x4f625a89a70202 0x85c07188bd08b9) (w 0x154c561855909d6 0xd14095813d0206 0x298c28c80510a42 0x5c40b5817307b2))))) (q (q (w 0x268c4d380190646 0x9c25a83831636 0xe0c58d89d70722 0x313c54f4019896a) (w 0xedc3d888da804f 0x13e402181a101ea 0x5c23c890d087a 0x4ae03683d88207)) (q (w 0x28fc01f81990575 0x4f604083ef087a 0x103c04c800914d5 0x2241f784a115b6) (w 0x18e2044c0170756 0x103418681a90946 0x50600b83ab082a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,163425616602537183590800834566),(6,1116995523670302840),(8,1121499123834839191),(9,792728652911698065),(11,67),(12,1058472920454709362),(19,9150512902143968927776),(22,409860003831472142),(23,114363102503057),(24,43435675926542),(25,14161666199),(27,954876934013632657),(30,995415378846400626),(40,1425454),(41,1135036313881764010),(42,1135043460573347929),(44,1135030263950303325),(45,1288047087694594070),(49,13651108582383788711955),(50,18943588250979731433760804757630607382),(51,9150517408498885935224),(53,7464223872398003729398358012690466),(56,1841990941372784663),(59,1040455223410811022),(65,118477903405421912725274630),(68,19109721485375612037220243545558081558),(71,8296213649545309759541139105619982),(74,1288047087694561294),(78,1013431426891849943),(81,1139531114798727325),(84,1540279456911474758),(85,25942769225122153660669548427196984680334556897306),(86,1277980),(87,139100771704989),(88,842273745968218226),(89,8523413693231168676015),(90,67705159105696951152803872),(91,747786514375157185341655736334),(93,136351656042528),(94,66498742345067554189582476),(97,1585320401323098144),(98,1288047087694594062),(99,17044175241230),(100,12765664863547799822362),(102,837701418742964253),(103,70730425570671318937632847),(104,1441182670305615901),(105,15033663521),(106,16644841592),(108,436899197472727065),(109,3758350353),(110,436899746691670033),(112,10470162465),(113,1277985),(114,1058472918307430542),(115,8523328116040612044942),(116,1179681),(117,123159195017249),(118,15033565217),(119,557129238669591904271804588063),(126,13578425000093626638381),(127,14905419600110310195234),(128,1058472921126355058),(129,6714970653592272502815),(130,91283197593862222844780561),(132,3947873480190233673754),(133,121510397894859),(134,12081004712),(136,411077715929216198275269310286772478140439),(138,13208413748962376736809),(140,1008859096780374042),(142,10846928735012546469894),(143,10847144907794660253702),(144,102816619053134),(149,1040449725315268631),(150,9334894774494520754291),(151,202317388062737),(152,74961887160650264221007992),(154,1612345298024603689),(158,282276625233717865230715060255),(159,8671010162719537586375),(160,31608697296444705490859237808514012121835503763462),(161,10552501493737053216794),(163,963884131993116827),(165,12987052816778924843040),(166,61484056442545548688442607980019204146),(168,824257699667894444),(173,19949416053143706691321862),(174,1342130966160048171),(175,1342130966965354539),(176,842269349196734606),(178,1753174),(179,113813212414094),(183,1058448728514576526),(187,175925618925600),(192,32438814507037),(193,61146942240142593863819813062277922882),(196,12987052816778589241376),(197,1058470170803470504),(206,11142090152090762821673),(210,1116992772809949214),(214,792729752825872427),(215,14228750536),(219,2028404384168196360188290884845583),(221,25841274978329),(225,4685689757391997989962954238582810),(226,195611150781955346336275677201),(228,1441182120080048145),(233,66524144861216),(234,55617339480852335115362330),(235,542278793642921171429886263318),(238,247607957310063223078939590662),(241,11585073224685896048666),(246,139103053766856),(247,11289920813158069854226),(248,34456821090472030252523526),(249,355810211233259546),(250,100617462112370),(251,102816485367922),(252,102816619585650),(254,1121499123901980838),(255,102266662445171),(256,282280555275775397087943393303),(259,16912425017),(261,1585320401323032608),(262,7626485626920758319577906935300162),(264,126034796609696959604080660),(265,8523229028602338467990),(268,8302021240248908120221),(269,1139531116678127770),(270,247724369865023502),(271,32040223802814887383883816),(281,9298086780513523327002),(282,36574249186331140179812377),(283,123709286916303),(285,123709622509772),(287,12986944727638216384544),(297,1117019716349132998),(299,986406530055766216),(302,614054529363309102598229131288),(305,15975272211790069760031),(306,12684034080),(311,503678055741790088286143465109240276279323),(312,71952335094390630085134960507564015639),(313,52174531574135881641439197620817240110),(317,247616118444883924500303011846),(319,13429720619805338624043),(320,76171477279255118197964914),(322,517964540790104090),(329,139100703948858),(332,247606446115881701997610811420),(333,136354878382177),(336,1414162721943052317),(338,544988887131815968),(339,136354475212833),(340,1135011022429913265),(343,247617327702780955207162798114),(344,15938383244286520385567),(345,1441218405239021600),(348,9335070433024010682482),(351,2028481148238950130156719084806178),(352,14499591248083033849922),(355,75264155630656302309892268),(357,1540278906820018198),(358,126456119107681),(359,136903762043084),(365,12027664488512367419398),(366,12027736552154121953286),(367,12027736550504451858438),(373,11812429870),(374,126458401571015),(377,2072609),(378,355815158968401937),(380,127001244287006),(381,127008157278374),(382,70730646958599258543751206),(385,9150625516333104226419),(386,14362787863),(387,1035928527730122784),(388,83015275634702),(390,2028466290842674116885172300431366),(393,1486237360290627659),(394,1486246156383649867),(395,1486246157188956235),(396,8523382166934332252302),(397,16911704089),(398,3579064710501329395744),(399,1139539913509396685),(402,8523377664983972364403),(406,11806758476523107713056),(408,1630361895557537869),(411,269902968788146322503121567778),(412,1139528365683449910),(414,1135033558055452728),(415,1558295504352788506),(421,15200662105623265411104),(422,1612355193965133894),(428,1504246261309063238),(429,1504246261309063182),(430,1504246261309030414),(431,1504245711217672206),(432,113647624244424871515144248),(434,986406526230118514),(436,14832836817),(442,15052993570294656000066),(443,986403781008228509),(445,48384350666774),(446,123709756727503),(448,34758794277445106609111062),(454,8670983143871089336518),(455,121510733349021),(457,71032915284528045936205938),(459,123709286916241),(460,1139535512979595432),(461,120409074057391),(462,123159329751184),(463,136345952133150),(466,247615514129579597174357114886),(470,104576031436796394391986205),(473,14942268070955837972498),(474,12470512451469814947858),(475,247724370401951767),(476,8043708210992822616093),(477,118211795902578),(478,120410819158130),(479,120410953375858),(480,972895731307430002),(481,986405979695562867),(482,119860996235379),(484,1040453024387555530),(486,112443752355270242096021554),(489,16644489273),(492,1040449725315334286),(493,986403230916870298),(494,986402131404865678),(495,2213825479221526577166),(496,1058472920589369458),(498,299615947693400735936191938592),(499,136351656124446),(503,17594266599438),(504,1139531116342493384),(506,10551803340134145040406),(507,977399330801049742),(508,1139531116342476954),(509,71946777681974904163101240706308759581),(523,100948884998028436179181582),(525,123314123386405014953541657),(528,1013431426891784399),(529,2434136767347830231678982132613144),(534,4464575989931013570585),(536,12618090910408166268998),(537,1135036313881780394),(539,30790016974870),(540,66528238829624),(541,436899196801646618),(542,432),(543,842273747646120104),(544,121510196109427),(546,990912328639266987),(555,123314123386407213708361757),(562,6899906535768945041562),(564,1135036313882042570),(566,1067469673812541582),(567,420),(568,16980353057),(569,416),(570,66524144853024),(571,428),(572,424),(573,8296332496021207130562548075782162),(574,1139531115671011442),(575,53332488609824),(577,8486484176836486152307),(578,10551929453568162258970),(579,12987052816778052313120),(580,29319845686869884500394006),(581,9187460451637516640371),(582,12765628834750780792858),(583,69823546729544850863652978),(585,10551929453568162258958),(586,1035941726299537583),(589,517973337956999210),(590,94904624852840169098043423),(591,32438948806682),(592,17594266632214),(593,1504253408134668358),(594,6937391256114866212516770131591240),(595,53332220182560),(599,194620672491619),(600,194621209362531),(601,194621209395299),(602,129208120270962),(603,15705358563),(604,15436898419),(605,15705333875),(606,986399382491603098),(611,1139513522344231066),(612,76472638732920062094139546),(613,123709890977992),(614,103916399558813),(617,123616354679162591376637986),(623,981884780364947479),(625,98967926169768),(626,116562259992721),(627,127006882013353),(628,1040455772025577647),(633,28723388447),(634,113811266068653),(635,413),(636,355810211233259542),(639,138550679166999),(640,129207784661199),(649,3547447),(653,69823399137573463825432678),(655,71032730740451889146880014),(659,32947139713123221101887532),(662,138554371817644),(663,203417369329699),(664,138554371571884),(673,1666451723256750181),(674,129208053096635),(675,120410416414877),(679,517972787932479526),(680,134705409581170),(682,124808731189362),(684,134155586650226),(685,134154512908402),(686,124258908258418),(691,113256207884318),(692,10884029392041627942946),(693,1121520566459342962),(694,139104664330354),(695,129757607059571),(696,1058466322915647630),(698,136355885244595),(699,104581381609640746624172124),(704,206716307021912),(706,3579082725449796026397),(708,136351924568121),(709,1121523314097250473),(711,136351656050720),(712,1058472918575865970),(714,15638143161),(716,2039838),(718,981897980947316763),(719,32989308665882),(721,544988887064698912),(722,104576031409769848825667615),(724,4026925088),(729,1751936541212688390),(730,8265123232007441874976),(731,1769950939722170374),(732,138554237534383),(733,14315123789751604543522),(734,986406529451376754),(735,1823994135250616326),(736,3547423),(737,1842008533760098310),(738,15089887040847405711394),(739,3449143),(740,486432744248049696),(741,3514655),(742,3547451),(743,1058448728514674830),(744,100617193595030),(746,9335169515515353694236),(747,120410416038030),(748,8486322008206566809616),(749,3514653),(750,1139513522344288370),(753,1017928977057505394),(754,1117015865104793657),(755,18438295717155610491609113),(756,14499591230488700059682),(757,8043708259927398662176),(758,14794739135668052885538),(759,3187043),(760,3187015),(761,26391433527334),(762,121510330515570),(765,11031603344631304355874),(768,98967926202513),(769,127008090284239),(770,463901001343385614),(771,1121523315238363340),(772,3547439),(773,282280554095039643588122443794),(774,1666430276136091730),(776,3219787),(777,3039543),(778,409871001766641678),(779,17594266632206),(780,1116992767172804638),(782,3383611),(783,29319845736439718850330655),(784,126458200187035),(785,1135035763588194379),(786,1058470169864003759),(787,247606446115877198397983440924),(791,463901001410535438),(794,3547457),(795,3288653839),(797,3252597),(798,1121523315976298665),(799,14942313105852063088706),(800,15052993570294320398402),(801,3318087),(803,3318091),(804,15052930516600733884422),(805,3187019),(806,3318099),(807,1135011021960126620),(808,74961665921324610918760480),(810,481918149437284378),(811,109412029908202684592807978),(813,3481935),(814,3514703),(817,3187027),(818,1441184320109928477),(821,4219253764885110406635521900691482),(822,53330340937759),(823,1058470171944321192),(824,3514711),(826,129206173704365),(830,3514715),(831,247616118703174372530829410332),(833,1139534964968824946),(835,8080646800015688802418),(836,1843230),(837,120410416423054),(838,4026916896),(840,517946946456313882),(841,549957784193497929607120731413282958934050),(844,3449191),(848,297137347494716228791800496162),(849,3383659),(850,3416427),(851,3481963),(853,1139539912234213546),(856,990912328974811250),(857,123157785034785),(862,3416435),(863,3449203),(867,124259646742642),(868,120906233092572646318964786),(871,124259109585010),(873,128649974784033),(874,8523413677836462268531),(875,1121523315976364201),(876,86441553675605619815735313),(877,113648177664786774172270688),(879,53332220174368),(880,129758144364751),(881,66527366414392),(882,12322861933837510909966),(884,708163969013839053447290413078),(894,792729753094307879),(903,1035951066443358295),(905,57128644878783260614418486),(906,12214255649),(910,14351864157160289329175),(916,1360182754641494030),(921,1630431714076123171),(926,70730425516595134570651674),(931,199018853261347),(937,289712427268387664956875931682),(946,1013423729169260689),(949,1058448728514699406),(956,129207784661167),(964,103366643802266),(967,15100985398),(968,66527366348848),(969,409860003831472150),(970,10551893420373096783894),(971,1058448728716075162),(972,16711598134),(973,1058472919582457970),(974,12214599734),(975,1116994974383554617),(976,96768432914478),(981,247617327407619541977706930210),(992,9150593984536695742522),(1021,7261716727097430492021553269260367),(1023,916146359718112981084990226462),(1025,10551974491763392094230),(1027,8265136754352538648718),(1035,1139531116342124698),(1042,69823841746828046554751146),(1049,95667175751712),(1060,824254950284402785),(1061,2176968032515577339926),(1063,986407080079966322),(1064,1017928976990388338),(1066,11678122033),(1068,1504255607157899334),(1069,104581381609640746623402010),(1071,196819561537571),(1073,113813011112078),(1074,11745411121),(1075,8671005645374336917646),(1076,117570471193471488694116358),(1077,3383583),(1078,2629919),(1079,1117019166458323040),(1081,1058459725644046478),(1082,1292580927314640918),(1083,10551947470165694996502),(1084,86447346669393527331102742),(1086,10551893412126692392977),(1087,4026794001),(1088,29319698112917294823981078),(1089,3449209),(1090,100953275899617767240359950),(1091,8670811988390866919538),(1092,121509928083611),(1093,8264979067335235330075),(1094,11142297321521979711530),(1095,136354475982937),(1096,8338914727845095194738),(1097,3383599),(1099,1585320401054597151),(1100,8486340044054076768371),(1101,1693419988130259032),(1102,1441278886632980512),(1104,1855536377958367264),(1105,34760639186070445586989094),(1106,12322785372643577421855),(1107,1035927981598662798),(1108,126451958202425),(1109,12986944727088460570656),(1111,123615100291544634567647238),(1112,10551803340134145040398),(1113,14315123789751940145186),(1114,1008919572671488015),(1115,79171347423262),(1116,3481959),(1117,16617317561419301641822435184342130694),(1118,138550948626493),(1119,1058466873409683663),(1120,1017933926738837618),(1121,129206509420719),(1122,30239724142617),(1123,136354474958935),(1124,12618036865563303231567),(1125,846779546565165170),(1126,9150625516333104226454),(1129,10551947470165694996494),(1130,837770147146154099),(1131,120960977592518),(1132,1441184319908610073),(1133,8782530966338077492384473463119886),(1135,117659958239255),(1136,175933739204640),(1137,544984488548368416),(1138,86441406101657428185833501),(1139,1013423728900579470),(1140,1396182408629731366),(1141,118211527385238),(1142,102266998014131),(1143,2629947),(1144,1044962122311065775),(1145,1843224),(1147,3514721),(1148,2892097),(1149,297137347494716231541116469282),(1151,411078048925822023393198867443441444667426),(1152,29319845736435871566487583),(1153,1193225992035504769351963476334033625973735442),(1154,166029410222094),(1156,1040449725382910154),(1157,1139531116141191322),(1158,3481903),(1159,1058442131243597990),(1160,126039814907800414474436634),(1161,842273197621723251),(1162,16926990787607296603275286),(1163,3449175),(1164,26599578134303431016497166),(1165,102816485294234),(1166,2547999),(1169,130872972157180921396854798),(1170,96768433111086),(1171,1040432131183337622),(1173,9150593984536427307062),(1175,14315123807345938333762),(1177,113811198918822),(1178,120960977592474),(1179,1040432681274695830),(1180,95667175784480),(1182,12617998514),(1183,287),(1185,16643465246),(1186,1062978718233223343),(1187,16979329048),(1188,1121520564580032626),(1189,1139534415481421978),(1190,1589814654229069838),(1191,1058449279075868826),(1192,3416411),(1193,968388282987126926),(1195,13960339654),(1196,129206643695786),(1198,1044962120432017583),(1199,1040432130981970062),(1200,1040443126635159694),(1201,7896143326083057901743),(1202,79168863993886),(1203,1612355193964904486),(1204,1053905541636317214),(1205,123157516910649),(1206,8634112177563386011744),(1207,138554371711148),(1208,96723216208173269390852128),(1210,113812004274351),(1211,11878760480),(1212,3481969),(1213,481917599077490714),(1214,113813011087535),(1216,138554371612844),(1217,123159598211216),(1218,7464540823129261119710281981100076),(1219,102816753819802),(1220,3579064710502268796942),(1222,123314123386405015691821122),(1223,2170465435547780508135207559380998),(1224,11142315338119445266446),(1225,1612380482732572742),(1226,12765664862997775466522),(1227,2213825487468602064910),(1228,16643465271),(1229,986406528108871734),(1230,9150639005139001606187),(1231,12617969311018801094687),(1232,108203325485547936780312655),(1233,15772434587),(1235,15772434575),(1236,981886983817388059),(1237,927827290380279867),(1238,138542156341271),(1239,1058448728581857422),(1240,8523413693780991590574),(1241,1666447868322136114),(1243,1099002568590942322),(1245,166029410254886),(1246,255045873673483133110347685906),(1247,103915594293390),(1248,96218677321870),(1249,11585073225236054728730),(1250,503637843795665278203456558679590902759458),(1251,9150638968851158327395),(1253,1121520564311597170),(1254,120410617757883),(1255,1035946125889749142),(1256,1099002566443196530),(1257,1040449725315760270),(1258,13960339611),(1259,120410953048178),(1260,8080493622092751953943),(1262,968388282987135177),(1263,118211594494102),(1264,1117019716349272262),(1265,12148154512),(1267,986405980031377523),(1268,202317388120111),(1269,138544303824919),(1271,486447589735653418),(1272,986407080079573106),(1274,842273747041992818),(1275,11437373169657520209951),(1276,119311374598343),(1277,1139534962821079154),(1278,66499000275189672045895722),(1279,747786514412194790885234630746),(1280,6715398548333900587023),(1281,10552672637127211278368),(1283,124807925784691),(1284,134702725243050),(1285,24181431311140196295327758),(1286,1139513521673158810),(1287,4026990624),(1289,14765744338),(1290,986402681496395916),(1291,8043618185727237677083),(1293,1040449725517127830),(1294,1013413832088191132),(1295,1414190210337841178),(1296,32039412254177977467813894),(1297,129206576603278),(1298,129206576603281),(1299,53332421509149),(1300,1139539913509298381),(1301,24181431311140196295327761),(1305,26296202859679909463449626),(1306,1657384043480358991),(1307,138555109933145),(1308,202317387923503),(1309,65889888668765151050661916),(1310,9150593980134220038176),(1311,3758489632),(1312,67797767440828522424378892325744795677),(1313,122406174417886809864421391),(1314,103366643867762),(1315,1058473471284396146),(1316,10551749296938616569873),(1317,119861331779699),(1318,792356586808438597562869219360),(1319,371),(1321,542281209391555010140188172302),(1322,8670983144970466771151),(1323,12322888965331752706122),(1324,1040428282691272873),(1326,12618090908207934595091),(1327,369),(1328,6979977264),(1329,8154429267762761384050),(1330,11806974655902626807840),(1331,282280554095039643588122443799),(1332,1585320401322639377),(1334,120402764980251),(1335,12618117929806504124441),(1336,109411734719749163661615131),(1337,411078048925814595148352666896638757109794),(1338,9150512881256066441231),(1340,265729972281516046),(1342,1121523315976626377),(1343,120960977657970),(1345,517946396499173398),(1349,343),(1350,129207382007965),(1351,1378133375638200343),(1352,916177787583101432530488442964),(1353,70730646877534465519370282),(1354,11437499272096421175334),(1355,9150593985088197378198),(1356,118207567044679),(1357,1630361895557636173),(1358,69521277926230652866912298),(1359,3758481440),(1360,2213861508018545573910),(1361,1135043461982617789),(1364,58830449360938),(1366,409868250168680467),(1367,127558852821063),(1368,113812742430862),(1369,118761684885527),(1370,120960977158219),(1371,8634112156672665083962),(1372,74961296842252079128109070),(1373,2312442301262406305528384630046738),(1374,1585320401054588960),(1375,13651113095329265180691),(1376,1585320401323024416),(1378,70730646787462470421659686),(1380,3652689537967054798854),(1383,16912228385),(1384,111229698818180833809653831),(1385,8634112154473641828406),(1386,12765628834200420999194),(1387,544988887064903712),(1388,1044962122311327951),(1389,47834259308566),(1390,32040223946947669793529928),(1391,112443752355270242096283730),(1394,7018293144695921571928420030791706),(1395,1504255607157899278),(1396,53332488683552),(1397,193138595101796551330933891078),(1398,1044962121573064870),(1399,6789226074074258546785),(1400,1842027226665984034),(1401,14832853025),(1402,123159127916625),(1403,86441553801713007995387935),(1404,13208413755560050876454),(1405,481935193277063238),(1408,7261682063565781206096727329161263),(1409,16711794766),(1410,104576326557677776622018591),(1412,1414162721406165018),(1414,118211393167510),(1415,8265069188805604884512),(1416,113257818472505),(1417,136353266909241),(1418,4243233054552609906714),(1419,517946396431958042),(1420,15101280346),(1424,102816149545006),(1425,30225580672271335360290833),(1426,66194370657973198062354454),(1427,927843788289327131),(1428,1008925627570028688),(1429,134155586125907),(1430,96768768688283),(1431,846779546095444138),(1433,1121524412870746278),(1436,117269494288334069109948482),(1437,101716571013289),(1440,842269349196808334),(1442,1135030266030686301),(1443,123698749366295),(1444,1117012560865607769),(1445,2454441465010640245104871706296354),(1449,767611684168065468537604784168),(1450,15089887045796214743074),(1451,8043618185727237685262),(1452,1657391190574424112),(1453,1657391190574424111),(1454,12064621012759039246370),(1455,1008919578443186230),(1456,12214280222),(1457,12415533088),(1458,1008923978100318286),(1459,13355929156955920621615),(1460,1117005963795832910),(1461,16711942240),(1463,11409670193),(1464,936862535235256395),(1465,1008885487341592592),(1467,130872971697813208642543630),(1470,981897974974726225),(1471,792729752825061391),(1473,1139544861982556253),(1474,1558361475654434842),(1477,1657384043480326221),(1478,53332488618016),(1479,11812593819),(1481,138555109982313),(1482,2028374673607142817089751238328326),(1484,9150625516330956480680),(1486,1058472370632253582),(1487,8634098664021563957402),(1488,13355924648408021327914),(1489,1058449279075877039),(1490,846853145309220564801958363154),(1491,124806650757288),(1493,544988886594871328),(1494,111613048217770),(1495,1693419988130259000),(1497,2028436574840827119644608366379039),(1499,842273747780321437),(1500,136123914096138964260731154650880610000902),(1501,103366643761295),(1502,1040432130981970075),(1504,3357573164031870754841),(1505,79168125919262),(1506,1117019716348993711),(1507,1040432681274720431),(1508,13960339627),(1509,11437499272096421175318),(1510,106394622548870789618679840),(1514,1835041),(1520,8265123242997524987979),(1521,1035883993079472151),(1522,8633913996085943459883),(1523,12683968544),(1524,8485749997727039873047),(1526,9298217472873043673230),(1528,1010270902122921203043815292947),(1531,3367548648892260790728930442054176270729756678),(1532,175925887361056),(1534,1441184869798633497),(1539,1950125162796302374),(1543,1116992773615460380),(1544,747805852612901954708832616486),(1545,11677433888),(1548,6863017558368784269427),(1549,127005875372207),(1550,2069053383298060412922936460328966),(1553,129204428857489),(1563,32039965665507388009103366),(1570,8043744286519219970071),(1574,13208332681419566997542),(1575,1117005969499996217),(1578,539769061058762446553242501160),(1580,7018293135022669957784852675117087),(1581,108203104088588605979025455),(1582,113648177664765879021682744),(1583,10552672637127210827790),(1584,927843781712404495),(1587,1116994968679555130),(1593,1135026965347295259),(1598,1135035761440448555),(1599,129207784521915),(1601,119310837670039),(1607,138554237378735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2536538 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d407d8c4d0f01 0xde438e8b3881f7 0x53e00b84a715d2 0x126459c82f115f5) (w 0x2340b7416b802e 0x6a62498485006a 0x85e116891d00b5 0x2ca2110c4e51449)) (q (w 0xd9c1ff80490476 0xb9c4f0423986de 0x14e0b980528477 0xaee1bd8355094d) (w 0x17ca0d5c5170355 0x11e44868991036e 0x21b424941b7802e 0x1b427c42bd8566))) (q (q (w 0x5c59180508647 0xd1600b898e8683 0x170a1bcc0170b7d 0x5c0c14383802e) (w 0xe4600b867e8307 0x24ba1f9c0170c7d 0x5c3204401802e 0xb0600b82c08827)) (q (w 0x16da212c0170b65 0x5c23d4429802e 0x117600b88ae88a7 0x8320adc01702b5) (w 0x5c4de420d802e 0x124600b8bf688f7 0x1c72281c0171485 0x5c0ee4515802e)))) (q (q (q (w 0x146600b886883bb 0x115a293c0170a4d 0x5c0f84457802e 0xf9600b83e483e3) (w 0x106a294c01711b5 0x5c481441b802e 0x154e00b8bb88a57 0x2eca047c017011d)) (q (w 0x5c2114557802e 0x15ce00b898c8847 0x2baa1bac01706e9 0x5c1fd4579802e) (w 0x163600b87aa87f7 0x2902055c0170155 0x5c591459b802e 0xe00b80028b67))) (q (q (w 0x22ea2dbc0171671 0x5c08845bf802e 0x5e00b80648223 0x22f40c285ab04b9) (w 0x2d4104808b0276 0x298429f8a9f0d1a 0x8dc0e082cb0152 0xdac18c82d106e2)) (q (w 0xe8c111832706de 0x13dc357801d02ca 0x284071846f122e 0x1441a88121077a) (w 0xefc31083bf028e 0x1d0c39885b280cb 0x1dd42d9408b8dde 0x22c53c86f70f8e))))) (q (q (q (q (w 0x1cbc0df81808117 0x38c04586f10eae 0x9b40cf408b80a2 0x182406280b5856a) (w 0x11dc21e85cb0c6a 0x15c0c38174828f 0xac17f8029142a 0x1242728221006e)) (q (w 0xe2437b4029864e 0x4843b78b8d028e 0x2154028882906a2 0xa42eb8035009a) (w 0x11341a8812108d6 0x112422583bd15e6 0x1340454029864e 0xd4409080350057))) (q (q (w 0xa601485d70092 0x12442a8c7d132d 0x1b841ee8051006a 0x6bc4b188bd0692) (w 0xa423e83db0a8e 0x2bcc2de83510242 0xc9c224844b077a 0x15e17189568053)) (q (w 0x175c01a80490055 0xc9c224802908c2 0x1a2a014c3510242 0x284a015c029003a) (w 0x22e01480651112 0x2fb440386750025 0x6bc36384b701e2 0xfc400e80230116)))) (q (q (q (w 0x284c01584cb064e 0x4e01480650142 0x9d430e862b1139 0x22f4071808d0fa2) (w 0xf8c2ad81db07e2 0x4c1b58343035e 0x284c0158327003a 0x1941a881210142)) (q (w 0x25dc5c740138052 0xa607188bd1826 0x13402888bd0d19 0xa601485d701c6) (w 0xf72015c0331131 0x2841938065809a 0xb8411c408b8052 0x3c619383770586))) (q (q (w 0x3c20bac8eb06cd 0xc9c1e180130056 0xf0a0dfc0a10026 0xa40508013064e) (w 0x2e410a81fe8443 0x2b642ca80f3047a 0x2a3411b80330976 0x3c4024801507ae)) (q (w 0x274c30183c91212 0x28404581bf0442 0xa600983270052 0x3ac143828b1271) (w 0xf741be8049003e 0x294193801313ce 0x20741a0408b8052 0xa6c38087610efa)))))) (q (q (q (q (q (w 0x294032808a81e3 0x3c2014c3270052 0x25d401b8405059e 0x174426483c908be) (w 0x86c224803308e2 0x2944e684c71216 0xa4009832713ce 0x7b42648174806f)) (q (w 0x112c224821b0066 0xa400983270786 0xdb418083fe80cb 0x22e22081ed05c2) (w 0x274c045802b0885 0xdc0148013064e 0x2672015c065003a 0x29842f980a90afe))) (q (q (w 0x14045b78671153e 0x34c08784e108ee 0xdc42d585ad11aa 0x594050802300a2) (w 0x22641b782d10746 0xac01484430066 0x741938013006e 0xae03289d500ca)) (q (w 0x74015886303d9 0xa6014832700ca 0x140456281810159 0x6cc0da84b9021e) (w 0x2845c780e312be 0x25f41ee82d10046 0x4c01b8029009a 0x274c4534013864e)))) (q (q (q (w 0xf74009804d064e 0xdea014c04d064e 0xae0b28305118e 0xac2d588bd0b51) (w 0x4c05282d101a6 0x25f45c781b50142 0x2a82015c3270052 0x3844b288df07a6)) (q (w 0x1d942d785ad117a 0x28404683270056 0xa60148013014a 0xae04088750909) (w 0xc9c026802907b9 0x29a44b588328053 0x2a2019c47711ee 0x86407640379256))) (q (q (w 0x1241b182ed01c2 0x175a032c5d70196 0x118446b408b81d6 0x124070808b00ca) (w 0x108402b40658bae 0xc9c22480578996 0x175c024806501da 0x1941be808a80cb)) (q (w 0x2f0c317876680cb 0x70455c408b8eaa 0x14400985af0116 0x19402480350052) (w 0x27742eb893500ae 0xc9c49a84cb0842 0xcc2ec872880af 0xd4028843d0c12))))) (q (q (q (q (w 0x15c03285d70092 0x11341e480130052 0x1d82019c3270892 0xc1446381d71232) (w 0x15c03280350b56 0xcc2eb801302ca 0x22e193844b0746 0xd41f780810f75)) (q (w 0xcc0b280650bae 0xfba019c0130116 0x22dc5c6408b8102 0x175c02480330ec2) (w 0x1124226805700ca 0x41c4c04033864e 0x1ac423185f503f6 0x15c45ce84b908da))) (q (q (w 0x4c19385010a3a 0xcc052801d0046 0x1c2458a86f68093 0x172c0628a491402) (w 0x31202bc05108ee 0x1962e580811402 0x12425b88910c41 0x3ae0098033014a)) (q (w 0x2aa432985230625 0x2f943d2838316ce 0x1ec3b98ad30f6e 0x3b623986a50102) (w 0x2f9439a8b090f49 0x10f42e680a1011a 0x1240098033014a 0x153a078c02900a2)))) (q (q (q (w 0x45c1c184ef0c92 0x2c543e587751602 0x1e4039872702eb 0x31400280ed01e2) (w 0x11bc25085cb0d32 0x10bc1a880eb08ee 0x1240148051011a 0x3b60098033014a)) (q (w 0x198c16c80051749 0x6f40b285bb03ba 0x8140f2817f0ce2 0x11dc30285f31122) (w 0x45c58a849f0caa 0x1da43b3875702b2 0x10bc3aa87630ea2 0x33439b40f1896e))) (q (q (w 0x1c540b280810702 0x14404680f101da 0x3ac05080130052 0x33601980a50092) (w 0x45c0ba81e90461 0x31c3e587cd007e 0x1a6421e85130702 0x78c08840c788de)) (q (w 0x20bc3e687490372 0x2fc0ba80b70f06 0xfa4063807900fa 0x18242e68699019a) (w 0x1c54075843d08de 0xd4402480f101da 0x23401480510026 0x12601980a50142))))))) (q (q (q (q (q (q (w 0x2de01980a101a5 0x28405b839501c1 0xc9c019801d06d6 0xe8c1f8876e816f) (w 0x14042558a4f0a9a 0x14458a81e70ed2 0x1d54431808d0052 0x1d5c00e83270026)) (q (w 0x195205fc033014a 0x1d5c05f82f90522 0x23401480510e5e 0xcc02480a50142) (w 0x11dc03284a0817f 0x59404680290632 0x74193804913a6 0x2fc05b80130066))) (q (q (w 0x31e4bd884680cb 0x31c3e08ae90f89 0x156c0ed88ed0b2e 0x1134265836907c6) (w 0xfc44288a1309ba 0xa40288065077a 0xdbc43180a5011a 0x4c00e89d306d6)) (q (w 0x8c193879b016e 0xda032c0490066 0x11dc1ca86710b56 0xfc41d1802b00ae) (w 0xdac431808d0052 0x2fc05b836f05a2 0xc9c02489d302ca 0x2940328013003a)))) (q (q (q (w 0x20425040378066 0xdc032c7bb00af 0x59405f80b7011a 0x74193804913a6) (w 0x20a201bc0130066 0x295422680c78912 0xac1d183f1117e 0xb44431808d0102)) (q (w 0x2dc1b5837106de 0x11b44e98165017e 0xc9c01b80230a3a 0xae0248033003a) (w 0xde1ca8a010c2d 0x1ebc3dd8339094d 0x2dc05f802b006e 0x1244e9836b06e2))) (q (q (w 0xa4019808d003a 0xe42009c3270026 0x225c251840f0816 0x1a1423c865b171a) (w 0x1b404a402989ee 0xce1df84468057 0x1cb201bca9906b9 0x5f40ad404981ae)) (q (w 0x2de1888ba10a16 0xc8c058808d03e5 0x2fe02887d10242 0x1f4412282651489) (w 0x2fe13380be819b 0x12dc3118b850ab9 0x18ac15a81b5135e 0x177c435881b12a2))))) (q (q (q (q (w 0x23402d839b003a 0x1b40b6828b13ea 0x7e411e8a45178e 0x48413380cd017e) (w 0x1243b740bf8ede 0x32c2d44049817e 0x12ac4c981b2817f 0x2caa065c1710b72)) (q (w 0x33644d88c90abe 0x159403481e10421 0xb042f4828d04aa 0x1a608e85f70852) (w 0x35e2cf82250941 0x16ea075c3d902c9 0x12d442840ed884a 0x4461bf8a5281e3))) (q (q (w 0xc20bac8a30935 0xbdc47d403185aa 0xad415b8abd0412 0x85a0bec62b0d0a) (w 0x24da0c0c25100e6 0x60438d41b98426 0x6063fb87a903ce 0x6f64e188ef0565)) (q (w 0x23dc24385150b6d 0x2aa0dfc7871072 0x2e3433685a90bb6 0x24c055c4f315d2) (w 0xd6c1998b8c83af 0x77623b865d06e6 0x78602082d706bd 0x2417884250b6d)))) (q (q (q (w 0x26421a835906b6 0x20e214808283c7 0x79646988770082 0x14540a784190801) (w 0x7fe0f9805083f7 0x1c82108c5290879 0x140c07f421391e6 0x8662148644842b)) (q (w 0x101a110c3210979 0xcfa112c4051496 0x514271423786ae 0x20a20a2c1b10366) (w 0x10243014239959e 0x9764ef81ae84a3 0x99647985ad0635 0x2f5213ac3bb07fd))) (q (q (w 0x12c028426584ca 0xbb62d78bd485b3 0x84201bc0370dbd 0xfdc20342118382) (w 0x22ac0fd42f9880a 0xbfe27b86850f26 0x11440f181fb0941 0x11dc20e8b8d0cba)) (q (w 0x1e0c3f986df06fe 0x1172180c6d3105e 0x149c29d43138082 0x107427b86af0afa) (w 0x12ba18cc4990832 0xa645488a9509a2 0xfcc34a845708a2 0xc6e07f85c50c9a)))))) (q (q (q (q (q (w 0x77c1168ab30a95 0xc642c181390636 0x13dc368882f0f06 0x10f428984730d7a) (w 0x201420c841d0812 0x160a09cc17f0822 0x158c15743198a72 0x283c09c8b8d0632)) (q (w 0x20bc3c1841912e2 0x13dc368862b0446 0x26425041398af6 0x1c004854e8133) (w 0x4de09b819c800f 0x67603d83ed08a5 0x14218ccb4100a1 0x162c02843218ed6))) (q (q (w 0xaee15d83ee8647 0xad2193c28f11fd 0x23e444e4339851e 0x6a60d480508683) (w 0x142196c32d00a1 0x1644028416f82de 0xd2653280508687 0xbbc25285f10b6d)) (q (w 0x2ba425386710862 0xde42fc435988ee 0x203208fc11f06bf 0x28844ca43639116) (w 0xd9e23b867d0876 0x47a139c2ad04e5 0x79c5e58231049e 0x2e6208fc43d0a26)))) (q (q (q (w 0xf9c152424f8daa 0x1fc1c143698eda 0x22421d857300f6 0x1b7c3f8437386b2) (w 0xdee1c384a686ef 0xdf607b80f50345 0x14bc3d78a1706e5 0xe061d584730d7a)) (q (w 0x204242808906c5 0x1af42a1852f0702 0xeac23b84730b96 0x24ac5af438182ca) (w 0xf0e2428ae48777 0xf921e4c145126d 0xf943dc43d78822 0x1c2a1edc7b50f62))) (q (q (w 0x172c3b687f710fa 0xd721eec47715ae 0xfb43b687f714ea 0xf742538ad70cba) (w 0x2044ec43dd88ee 0x210400b87f687c7 0x15a45a943ed8f0a 0x19740ce857287ef)) (q (w 0x12cc1c18694833b 0x10d62c088348843 0x6e609481b90791 0x1284062806d006a) (w 0x7ea1e4c4770b96 0x1f1c3e787a5090e 0x7ee23b88f71156 0x53c220c51502d5))))) (q (q (q (q (w 0x112e41a87b9108a 0x10920fdc1fb0f89 0x1004188846d955a 0x85a238c7b10f6e) (w 0x640b2447d968e 0x4aa244c06d0102 0x14bc61b412b806a 0xeac142807b132a)) (q (w 0xd401f83d902ca 0xb433e86bd00da 0x26c23b84730f26 0xa3c09985528933) (w 0x6f40e98a9500fa 0x1ea46278793005a 0x1ddc3df859d0fee 0x129621e85130fda))) (q (q (w 0xb2128c25102c9 0xdb2095c7930256 0x140c30744af8cd6 0x13407341ef83de) (w 0x18d443282b681cf 0xb9c07344b38252 0x1440f183c881cf 0x11dc5d58b8d0cba)) (q (w 0x1f3c3e2837f0dbe 0x1f0c3e387750f7e 0x131e04d83c8897b 0x249a0ffc09b03fe) (w 0x11c07244d180da 0x56418a8aac89bb 0x23fc041864b09e7 0xa3c30483730b76)))) (q (q (q (w 0xfc12d825504b2 0x1a343c9843d0876 0x1440e08211153e 0x1fb43bb87f7098e) (w 0x26c11184cf03fe 0x142e04d81f2898f 0x14229cc255064d 0x1fac29fc1f30792)) (q (w 0x1b7a263c09b098e 0x151e3f4880d1692 0xafa25ec4bd098e 0x7ec507843703be) (w 0x1e7c3e2841903a6 0x2c3c3df87cf0f4a 0x16ea263c7c70eea 0xa3c14681cb0a2a))) (q (q (w 0x167c2ab87930ab7 0x20d43c287b903ce 0x10740a7455d8136 0x2afc186414f85fe) (w 0x149c51a84c10afa 0xe8c57d88590a5e 0x71c202840305a2 0x1af4020806d02ca)) (q (w 0x1064471865d0d5e 0x2e3456b8409083a 0x13dc239802d0f26 0x15741bf86df08ee) (w 0x12f4263809b0302 0xbfe0e585528303 0xa3c03e802d03a6 0x209c0f381bd042e)))))))) (q (q (q (q (q (q (q (w 0x1ebc2f2877d103a 0x12f4263809b0302 0x16b43e841818a8e 0x1fe210bc181037b) (w 0x85c0ff830d8b5a 0x2d1c3c742178302 0x60410b81bd0f26 0xd2a0c0c1811632)) (q (w 0x59210bc1cd0712 0x1b401a83d906e6 0x102430187c0897b 0x131c2c482a4898f) (w 0x30622b2c7cf0f8a 0x9140948c1b13c6 0x1bdc2d980db00a2 0x257a2b4c7750f8e))) (q (q (w 0x12c25d85178a2e 0x2a7a2b8c765049e 0x15a42b880510b12 0x1e4a2b2c1810aca) (w 0xd44267802d097a 0x1e1441384bd8136 0x3e447f4569906a 0xa3c2a1897b02b2)) (q (w 0xf640e0849904aa 0x1b4028817717f2 0x18d430486bd006a 0x11cc01687930792) (w 0x88c1a884cf087a 0x180c0b244998136 0xa942b8c4090822 0x60424c85688b03)))) (q (q (q (w 0x39425d45698aca 0x4fa2c4c24f0096 0x315440a813f878e 0xe1c0ac836d06d6) (w 0x96447f88a106e2 0x2a7c0e08bab006a 0xa342c480510422 0x85c44e86ff051e)) (q (w 0x10f427b86350c12 0x15941118181099e 0x203440c880f0ef6 0x126406a43c78ad2) (w 0x2c640c08565078e 0xa943e243c7878e 0x4ac24cc7cf0f3e 0x133c1c086030812))) (q (q (w 0x4ae1e3818106a2 0xa921c0c4c70931 0x1eb42d1824d04a2 0x6040958819101a) (w 0xf4c23e412b878e 0x1f3c3dc809b03ce 0x180c173838c84a3 0xb2c1318672871b)) (q (w 0xb440b283ab0102 0xe54025836d00ee 0x11d402880db0dee 0x4ac12887a50f3e) (w 0x1e3a128c181078e 0xd403b816515ee 0xb2e21e802d0b82 0x4ac1e3818104a2))))) (q (q (q (q (w 0xb4411a871e84a3 0x12c03b88e702ca 0x11d402880db0dfe 0x1f0c40c87ad049a) (w 0x6041e3812b04a2 0x53c3c9412b84ca 0xdfc0be8540829f 0x6065aa841282fb)) (q (w 0x1f3a11ac4b51789 0x78a128c7f703fe 0x11dc36f8b8d0cba 0x1dd43e2837f0a7e) (w 0x140a0ffc1ff0f8e 0x3fc539864709e6 0x70412a8259051e 0x1443048a9f0d1a))) (q (q (w 0xb41e4843d0876 0x1ddc3df859d0fd6 0x133c12881ff0fda 0xafa0ffc5470446) (w 0x283c21b8419040a 0x1f1c36f81fb03a6 0x1f143d287cf0eea 0x122422542518f3e)) (q (w 0xc021e3c7850f72 0x1ccc1d184710b4a 0x2b5c0b280190806 0x10241e783c7090e) (w 0xdfc36f843b1582 0x1b401680410136 0x19f427b86850f26 0x156c51f430188ee)))) (q (q (q (w 0x20742f287af141e 0x11cc35283010efa 0x4ac0ff82510f26 0x1403c857884a3) (w 0x1ddc016879301b6 0x1ea40138c4f0f7e 0x128a128c1ff04a2 0xa442028a3b05a2)) (q (w 0x107420c816500da 0x212c507865d0812 0x11dc36f85a3171a 0x2df4180c24d0f86) (w 0x1fa440c880d0f5a 0x6f20ffc1ff04a2 0x7fc186853f0136 0xd7a128c1ff1632))) (q (q (w 0x2aec21b8b5300fa 0xc440e381cb155a 0x1f340e982b308ea 0x1f1c3e787a50f3e) (w 0x1ccc21e85130c6a 0x1eda186c4730d4a 0x2043c7435f968e 0xf2c1c18667076a)) (q (w 0xc442d2848d155a 0xb43c9804106be 0x19f4399830d0136 0xc3623986a508ee) (w 0x17aa1afcb1903fd 0x404128835f061a 0x7fe09584cf03fe 0x6e211dc23b0c05)))))) (q (q (q (q (q (w 0x6e44ce4251810e 0x6e613b803500da 0x113c2db8add08d9 0x2ba401f8385070e) (w 0x8d402882111756 0x1dd43e787c5098e 0x9de28283510f8e 0x109421d86a904fd)) (q (w 0x1e14413806b11fe 0x2a7c10481c1106a 0x10f4304868d051e 0x9e213fc4f70d5e) (w 0x12bc30583a501ee 0x10441b88387086a 0x10f42e6843b0312 0x62627b86d10d0a))) (q (q (w 0x6243be881d01d9 0x1ec13f825901db 0xfc036801902ca 0x1e4c104828f006a) (w 0x14454f868d005a 0x133c13b809b046a 0x5ec28640198446 0x17bc2e285330962)) (q (w 0x1004209820d113a 0x113c31a86d10d4a 0x95412c8385070e 0x2ba421e84f708e6) (w 0x131c3e682a5094e 0x1f1c3ba87cf0f8a 0xa340004189899e 0x7042f98137051e)))) (q (q (q (w 0x267444e8177093a 0x18d430485cd00a2 0x20d4422843d0792 0x604d8223099e) (w 0xf640b2807b01d9 0x964147803500da 0x51c01f879304aa 0x14454f868d0382)) (q (w 0x62404d80010792 0x7fc111812b0032 0x85200cc1bd0003 0x3b6305897b0f06) (w 0x4de26084c30a79 0x1dc0b2807b01da 0x96414780350d5e 0x51c27b879304aa))) (q (q (w 0x14454f868d0382 0x6404d80d50792 0x88c09580010202 0x4fc62a400183fe) (w 0xe141c3836d06d6 0x964147803506e2 0x7040a38bab04aa 0x8d40288a9f0d1a)) (q (w 0x7d45e340199032 0x12cc0d882450c02 0x56447f40ed8096 0x14454f81c1027f) (w 0x1bfc147828d01da 0x182410b889d13fe 0x205421e84f70c6a 0x88c09584cf0032))))) (q (q (q (q (w 0x1f0c407877b03fe 0x203200cc0011032 0x600080191632 0x66025808507b1) (w 0x404000838103fd 0x41e940ed8256 0x1ee424487928313 0x836076812b0002)) (q (w 0x8563d7892b0549 0x76c523888306c1 0x2bdc519810f0bc2 0x12d410a8489122a) (w 0x8ec0c481650136 0x40425a80ed041a 0x3b600081ff0256 0x2ab40b28abb13ed))) (q (q (w 0x1d94025830b00ee 0x144c0e381cb0dee 0x74c50780db00a2 0x1e7c23a8381087a) (w 0x1f1c3ba87cf0f4a 0x1de00081ff0256 0xd4036808101d5 0x3ae3dc802d0f26)) (q (w 0x14400c80db0e01 0x10241e98a9f054a 0x134c29540198c06 0x113c1c3807b0826) (w 0x187c56b87930876 0x9643d887730f6e 0x26c12685e504aa 0x85404087928203)))) (q (q (q (w 0x3ac00c81650202 0x1dc076800103fe 0x40ff80770596 0x1de2d181648033) (w 0x311437f804b07b1 0x212c06d805100da 0x20643d6824d08ea 0x7fc00080190f86)) (q (w 0x6d40d6400184ca 0x12e02187f88033 0xec06e8a6d0dc9 0x1efc3e286f70a7e) (w 0x17fa01dc4770cba 0x184c5a940dd86f2 0x142075c5f90d26 0x1f3c01d8bab09ba))) (q (q (w 0xee3df87c506fe 0x8b407580610765 0x15f418d82050a96 0x71c0e58527146a) (w 0x106435785130d7a 0x2b5c0e98a0f083a 0x13dc21e8473171a 0x1dd43e384750932)) (q (w 0x1e943e2837f0f9e 0x10bc267803b0f3e 0xee3df85050002 0x10c0288517049d) (w 0x1abc0be40eb806a 0x133c14784f701db 0x24450f412b8f0a 0xf3c19d85270722))))))) (q (q (q (q (q (q (w 0x15045608abd05ee 0x18cc30e897911ee 0x22742e4862b0c62 0x20d4282842f0256) (w 0x308c385412b86fe 0x6d40e081cd00a2 0x6ac224412b8256 0x2340da824f0252)) (q (w 0x14fc4718051089a 0xdfc36f8bab171a 0x4ae01d80010256 0x9cc4e2828d141d) (w 0x71c0e585cd0d7a 0x155c21e84730382 0x20d43c287b903ce 0x27f43b985e882fb))) (q (q (w 0x10416f821f0c8a 0xa341c881dd0946 0x15fc2be8a0f0cca 0x72c2938a350982) (w 0x18ac357865d038e 0x107420c88e3089a 0x2e3427b847715ae 0x5f41bf86df1756)) (q (w 0x141421784cf0256 0x243a095c03b0002 0x2c441524107820e 0x2afa0c4c7f716d2) (w 0x104c25080610ac2 0x16ec2e28519084a 0xe1c01f828f0d7a 0x11cc12a8259070a)))) (q (q (q (w 0x2a7c5d582110d1a 0x4ae09581888357 0x1420c4c37f1755 0x3ac2558211049e) (w 0x11ac1d184490a9a 0x9ac4148741102e 0x227429f8291011a 0x13dc315881d0efa)) (q (w 0xa340e583f681d7 0xacc2ab81ff851e 0x1ebc2f281e708ea 0x18ac28986bd01d6) (w 0x1fac27b843d08e6 0x4ac3be881d104e 0xee00084cf0076 0x14a4185865f15cd))) (q (q (w 0x3184075c1c10a3e 0x4ae1bf87750f8e 0x8d41c987c1094d 0x1f141bf812b00a2) (w 0x4ae01d84b50002 0xaea106c08d0a7d 0xdfc07542158822 0x3ae02188350f0a)) (q (w 0x1b7a13bc683091d 0x9dc0b282798822 0x425a831f07c2 0x8d402880eb0b62) (w 0x154a075c03b096a 0xfbc0e381cb0082 0xce407642778aae 0x9dc3dc427f8c56))))) (q (q (q (q (w 0x85415dc8350f0a 0x3ac448816507c6 0x4ac01d84b50002 0x8562f28a0e81d7) (w 0x144165c0430421 0xb7e40e877d046a 0xb7c3d7848904ed 0x4ac075877d103a)) (q (w 0x2c4451f40eb8076 0x8d402881c10fee 0x1da095c03b01d6 0x1fac09587a91122) (w 0xec25a80eb0fee 0xee00080130002 0x117c3e8407781aa 0x3ac106844881d7))) (q (q (w 0x96c55040eb8f7e 0x101404888f300da 0x27417280ad117a 0x4265846108be) (w 0x22f44af8c12813b 0x16b45468023003a 0x1dc075809d0892 0x419580010076)) (q (w 0x2b4048853e80ef 0x4230845f0ff2 0x4ae0118bbc813b 0x7cc23b85cb0285) (w 0x1124046812b00a2 0xec03b80eb013a 0x7040a340778002 0x41958076813b)))) (q (q (q (w 0x1fdc0be87ce80ef 0x4ae0de803a81d7 0x1e3c1268b471505 0x1dc075812b0076) (w 0xa02075c4cf0a0a 0x12d422d84690216 0x3c61de80f08217 0x12a413184090561)) (q (w 0xe5c50788bd01de 0x1e943cf82f50dee 0x93442540ef8f7e 0x3bc15d878f0257) (w 0x16b414083a30216 0x22440b283e301e2 0x40758077096a 0xec2d687f90076))) (q (q (w 0x47a01dc0010026 0xea03bc0970082 0x118454640eb97aa 0x401d80eb01c6) (w 0x1efc23f87c48077 0x244560874081d7 0x26ac05540ef8a7e 0x1ddc3f5873b164e)) (q (w 0x13dc34280ef0fda 0x1d32055c44d01d6 0x2ba40a5892b11ca 0x18ac34285cb149a) (w 0x3be0b284f708ee 0x303c04889c30f75 0x22f421e8a0f0b9a 0x1dc39a40f183da)))))) (q (q (q (q (q (w 0x1ba4297874d0e76 0xe8c40184a107de 0x172c20283ff00da 0x1de23786bf08ee) (w 0x102403b82e501e1 0x18ac3428a4d0186 0x2ac07584f701de 0x2ae2268001099e)) (q (w 0x1a143fc8ac11051 0x4055846b09ee 0x11ac41440ab889a 0x405580d301be) (w 0x111c11082568157 0xff446a40c38142 0x1d340f382a081bf 0x1eea077c7cf0f72))) (q (q (w 0x6e41fa40f18566 0x18ac435861d1162 0x1f3c0488291113a 0x9fc449819e8217) (w 0x209c4ce80430382 0x1443c287f70f9e 0x1efc0c487c4823f 0x5f6021809c8287)) (q (w 0x5f43f687770355 0x207445a82108313 0x50c0c4819f8efa 0x133c1278051023e) (w 0x30a0a1c03b0976 0x2040b2840505ca 0x3bc13b840900da 0x1fdc3e787b9147a)))) (q (q (q (w 0x10f42e688350f0a 0x1efc5e687c48187 0x2dba0d5c4f70d0a 0xc2c01a84490046) (w 0x1dc168885906ba 0xdfc23b865d099e 0x128a011c6df0812 0x28d203bc33b15a2)) (q (w 0xe420dcc4c10986 0xf3c2178023014e 0x6e436f86851582 0x59403b84f70d5e) (w 0x1b7c1bf84110696 0x12ec00084871582 0x197427b86af0d0a 0x7fa011c03b08ee))) (q (q (w 0x9c33682b703ce 0x1fb43bb8c4f0f52 0x171c27b862b0046 0xaca011c4cf08de) (w 0x11d40e981e703fe 0x1df440e87af0bca 0x171c06181ab0046 0x50c27b846f0c56)) (q (w 0x2f540558001099e 0x8c00980008047 0xb441d380a88047 0xe1c21a836d0722) (w 0x52c20888a106e2 0x13dc368868515ae 0x29c2013c4770ce2 0x1a8c224889d0616))))) (q (q (q (q (w 0x1a3c342808d0c6a 0x29fc4478abd0386 0x16c45e2846b0956 0x1fdc08f810b0e9a) (w 0xa9c0118001099e 0xec42288270f9e 0x199203bc0010026 0x18ac048829101ae)) (q (w 0x27c40b240ab89ee 0x9dc204806d0102 0x8c00087f7147a 0x1f3c1538785106a) (w 0x400980770f72 0x1444eb895e80ef 0xefc529803518c2 0x1f141bf86510f7e))) (q (q (w 0x30e00080230f7e 0x7b423182fb091d 0x35e1df8a1308ce 0x111c592855509a1) (w 0x2ba41e4844d011a 0x2f1406b81650822 0x10c08840d78252 0x2c9c4d581088217)) (q (w 0x284a084c10b0fe6 0xefc08483bf08d6 0x1a3429c8a9e8213 0x1fcc30481590382) (w 0x9e421e87ed0eee 0x35c028810902ca 0x88c01d8001099e 0x30c03b80230b62)))) (q (q (q (w 0x11ac55a8aa881af 0x24444e874104da 0x13dc1e4862b011a 0x16c44118bc50956) (w 0x30c06b819f00a2 0x30e5ea803b0002 0x4aa06bc07d0129 0x319c24c41098102)) (q (w 0xa9208fc0c30217 0x212c03689f10812 0xeea095c99b049a 0x47c09581650212) (w 0x30c03b80230002 0x1de2ad8a0e8047 0x1ebc2f2855704ee 0x1f143be881d0fd6))) (q (q (w 0x8e13280c30046 0x30e250808d1649 0x30a084c0f51375 0x4c01140c38822) (w 0xc4c25040238002 0x1e41c1411f87de 0x1fda095c11f00fa 0x50e41a87850596)) (q (w 0x1f1c3ba8c610421 0xdf428c88b28357 0x8a0dec0c5016a 0x70405a41c38b5a) (w 0x6ac0e1804b018a 0x172c304824f00a2 0x13dc23b843d0c56 0x227201dc03b0976))))))))) (q (q (q (q (q (q (q (q (w 0x13dc3158461117a 0xd41848926816b 0x112422389610aaa 0x7b61e48bc5011a) (w 0x1440d5804b0139 0x8c0e180b503da 0x4c13280010076 0x2d1c42540018002)) (q (w 0x2760e187d08077 0x1e3c426824d0075 0x401181c3013a 0x8e126884c8003) (w 0x1f12000c2650001 0xee3e187bf18b2 0x2a4a04ec73d1019 0x1d0c0a740b5953a))) (q (q (w 0x2ac4d580f70e7e 0x293407789c3162e 0x18ac11189a90076 0x173423b867d09ee) (w 0x5e4313403b887a 0xacc32b8115086e 0x1f2c55b81fb03a6 0x1efc3e787cd0f3e)) (q (w 0x88c3e187c70eea 0x11bc34c84f70c56 0x29c00084730d4a 0x12943f4403b8076) (w 0xfcc22b823e814f 0x3be14a80ff0b8a 0x11220d6c1ad00a1 0x70e04680910baa)))) (q (q (q (w 0x1d020f6c1eb0105 0x7ee046809104de 0xafa0ffc6fd00a1 0xacc62e84190ac6) (w 0x1e943cf849903a6 0x18ac3688307041b 0x1f3c3e287c309ee 0x88600087c70eea)) (q (w 0x60a11ac29b0f71 0x2b04243841906fe 0x1ed43d487b116be 0x1abc3428235059a) (w 0x1fda11ac00109ee 0x16ea11fc8190aba 0x93e2ce85190372 0x93c0628b7f162d))) (q (q (w 0x43c07a800b0266 0x6d4425828d051e 0x74c12682b311d2 0x79c05d8051047e) (w 0x1abc31582350446 0x171c23b85cb09ee 0xb540a0423588de 0x50603d83ab1192)) (q (w 0x1b40a0848302c9 0x1fac01687930082 0x1df440e88271042 0x19c432e8235101a) (w 0x50600084770cfa 0x57211ac07b06cd 0x10942ff827102ee 0x1a4403c828f06f2))))) (q (q (q (q (w 0x1414d87b9162e 0x206443c809b005a 0x18ac21e88350f0a 0x57623b85cb09ee) (w 0x2ab42e986110629 0x2d2a127c579008a 0x2a7c5ad828d051e 0x85c002824f0d1a)) (q (w 0x285c01687930876 0x1ed43d887730f5a 0x93e00084f70d5e 0x26c28c880f0b75) (w 0xd40cc81ac84af 0x4cc12b80c5162e 0xa3c08780f50016 0x23a40da884b051a))) (q (q (w 0x79c0e9824d0566 0x18ac0ae82cd049e 0x171c23b85cb09ee 0x2e1a8800108de) (w 0x43c31b8b630481 0x1a6417c82d112ce 0x30da099c03508de 0x141428b0500f6)) (q (w 0x71c0e5821e82bb 0x74c58b84750ac6 0x59409987af0db6 0xb43c9806d02ba) (w 0x1df440e88271042 0xd44005880d06c6 0x11dc368867d0282 0x884282800109ee)))) (q (q (q (w 0x9dc13980768017 0x50c14d87b90aae 0x1f3c3c288350fee 0x209c280843d0b9a) (w 0x1c5a03bc5050972 0x1f2c3df837f085a 0x1404000800b00ee 0x50e000800b0972)) (q (w 0x72c03e828d1839 0x9dc15988e9038e 0x1e043da81e703a6 0x13dc31587f11056) (w 0x60a0aec46f0b8e 0x1b7c56084870832 0x60a0d6c1b906fe 0x106420e82af0b1a))) (q (q (w 0x74c15982a5051a 0x6b43f687a9189e 0xb340ae84ed10be 0x2c03b85050312) (w 0x13dc35786850c56 0x40a1846f0d32 0x400584b90a02 0x2b6c060803080ef)) (q (w 0x205c22483a30616 0x234048874108d6 0x12e43bc403185aa 0x1dc005819f00a2) (w 0x2e00580130002 0x1f3a03bc0010535 0xec3d24143847e 0x145408f403b8016)))))) (q (q (q (q (q (w 0xb5c200841300d2 0x71c0e584d51536 0x106427684ad01ea 0x2b040ae8af911c6) (w 0x5040dc837f0dbe 0x29c0a184870076 0x1abc34280770176 0x1a94237869909ee)) (q (w 0x1f0a01dc00108e6 0x1f1c3ba87cf041a 0x29e27b86d10c56 0x55c2bc81c90aa5) (w 0x1f403c8b15162e 0x21e43dc809b005a 0x20d43c28819108a 0x11dc2e584f70c56))) (q (q (w 0xc2c55685788283 0xd41a8819506de 0x40412d81ec8287 0x50c0288a9f093a) (w 0x1e4c1a6800705a2 0x1dcc3d68ad316ae 0x11bc34c87b70f6a 0x50410b843d0b9a)) (q (w 0xec1a88077014e 0x406000800b09ee 0x1e412b85790189 0x72c14680f500fa) (w 0xacc474822d038e 0x79c0e9824d08ea 0x29c0a082170202 0x18ac01d835100ee)))) (q (q (q (w 0x171c23b85cb09ee 0xee000800b08de 0x2ab421283a90801 0x2f842d282d31536) (w 0x11dc33e87eb013a 0x20743be8823101a 0x29e55881b2813b 0x149414681eb08f5)) (q (w 0x3d65ad868d093a 0x3d4053c0a700a1 0x3c01a810f013a 0xd340168af905a2) (w 0x1f1440e88271042 0x25b440683631046 0x1a6427b86af0076 0x1a9421e85cd08de))) (q (q (w 0xee000800b08e6 0x10640e380ef0721 0x2a6c0e982b3022a 0x3ac3d28b0f090e) (w 0x1f343e58ab70f7e 0x18ac3e387750f9e 0x11bc34c84f70d0a 0x11640958680813b)) (q (w 0x2b041e780ab1536 0x1fdc51e87b9095a 0x1a143c28841108a 0x3c03440eb89ee) (w 0xd3454d81c70396 0x121c1bf8ac114c2 0x1ea43d88ad315f2 0x1a9427b86850f6e))))) (q (q (q (q (w 0x11bc34c84ed10be 0x4e4256814c80d3 0xa940b2806d0812 0x79c12685a3045a) (w 0x3ac0ae84ed00d2 0x171c03b80bb013a 0x1a9423786bf0d32 0x10bc000800b08e6)) (q (w 0x1e0409f40698076 0xb6a03bc83d1056 0x4c034409d96ba 0x6428840698076) (w 0xd541ab80510a82 0x13dc35787eb033e 0x43c0098019806a 0xd3457c886f018a))) (q (q (w 0x1f14413882103f6 0xec034896d1046 0x172c34c86bf0d4a 0x2c23b846f08e6) (w 0x11ec0db400b8002 0x28dc10385868077 0x13dc3688b93109a 0xde2005c00b0002)) (q (w 0x9ac25080c5000a 0x3fc36683cd03d6 0x172c146828f0b8a 0x1a623786bf08ee) (w 0x283a06ac0d50015 0x61419b40eb840e 0x9641568b590a82 0x2a077c4ed04aa)))) (q (q (q (w 0x16e402840f58b5a 0x13dc31581770203 0x13dc35780ef0972 0x14143c388391086) (w 0x3d400080d501d6 0x7cc082838a81d7 0x146429182ef023a 0x2d642a086610bee)) (q (w 0xab42e285e90b76 0x13dc357824d04b2 0x1e1c41c843d0c12 0xa3c146800f108e) (w 0x148c29d41058fa2 0x104a08ec331022b 0x2ebc57883d105e2 0xa340828a3f067a))) (q (q (w 0x20e43e884f70da2 0x12b41a68af90f0e 0x11bc34c8843108e 0x9640e38b94820b) (w 0x16a4159868d04aa 0x3c08e8105141e 0x211c2568af9069a 0x20e43c38b9301d6)) (q (w 0x1a6435280f51086 0x11bc239862b0d5e 0x2c24b800109ee 0x78c560400b81aa) (w 0x83c15f40d586fe 0x1e7c0e982b318ba 0xf9420c82cd0f4a 0x1f2c3e787750f8e))))))) (q (q (q (q (q (q (w 0x13dc368862b0f86 0x31cc14980010016 0x203c5a483e481d7 0x3d604d88191026) (w 0x3ac07a85ad06c5 0x3ae005800118e6 0x11342648ac10f7d 0x1f04019884f0436)) (q (w 0x1f1c24b83e50812 0x1a1414987d10f9e 0x43e887cb09ee 0x4c3fb40f58016) (w 0x11dc32e830b14ae 0x4762d68826820b 0x11ac0198165020a 0x210442681c30e9a))) (q (q (w 0x1d02082c091011a 0x592095c94b102e 0x111c01983a314de 0x4e641484610e5a) (w 0x2b0420486870e75 0x205c1fc844d15d2 0x13dc34283bf0066 0x14457783da8067)) (q (w 0x10e41228255037a 0x2a4177839107aa 0x20403f84470746 0x113419a806d0182) (w 0x2b5c0a58435164a 0x10bc01981650822 0x1b44342862b0122 0x11dc33885cb09ee)))) (q (q (q (w 0x3d4082843d0c12 0x400580eb011a 0xc400987ea8067 0x59400085ad1042) (w 0x244095800b077e 0x23407a8033011a 0x28dc1f2403181d6 0x4e441c8843092e)) (q (w 0x11dc33880310e9e 0x3ac07a8091020a 0xc6046800b0002 0x1f3c3e882cd0525) (w 0x71c10787528067 0x283c3718c5d0396 0xcc3d2879f03a6 0x1f1c00584f70da2))) (q (q (w 0x43e587cf0eea 0x13944a981ae8067 0x3ae14d811c8153 0x155c0e581c70aa5) (w 0x36c28a827081eb 0x1caa082c4a1087a 0x206407587b91782 0x3ae0198001109a)) (q (w 0xa34147805f0075 0x1ddc0ac865512f6 0x7cc3f887f30fda 0x2b543d4403b8942) (w 0x298208ec7ad0f6e 0x5c419f8b6f06a6 0x20343f5886f0746 0xd42d6829b139e))))) (q (q (q (q (w 0x1fb43bb80ee8257 0x7cc5fc81770fe2 0x3be27b86af0c56 0x19f4077812b00a1) (w 0x16c062806d08ee 0x512095c505127e 0x2a5a09ccaef1092 0x1fac40685a50746)) (q (w 0x19f42d681391046 0x75209fc06d08ee 0x27ec09f4141848a 0x31401a84b70d06) (w 0x14425084770b96 0x4fe000800b0076 0x4fa0a6c5ad0fd5 0xcc07580010256))) (q (q (w 0x7d4121412b8062 0xd3209cc8490272 0x1fac3be82d50842 0x1442d681391042) (w 0x11bc34c850501de 0x128403d807f00da 0x11dc2e580c5006a 0x16941f580cc80ff)) (q (w 0x208c41087eb101a 0x14409c85ad096e 0x31401a807f0076 0x172c338867d00da) (w 0x13dc23b84a10da2 0x2c000812b02ca 0xee018803301d6 0x1e043da814f1025)))) (q (q (q (w 0x1abc34281ad0372 0x10740c040ef89ee 0x10ec5078a3f0832 0x313c3f6877707ca) (w 0x3be07787f10fd2 0x16b442f881d01e9 0x11bc34c872509da 0x11dc2e580c5000a)) (q (w 0x1e740a684a100e6 0x16941bf83008257 0xbfa09cc4770cfa 0x5fc09c87ed0eee) (w 0xe8c08e81d30566 0x19f427b862b10a2 0x11dc2e580c5000a 0x3bc28284b70942))) (q (q (w 0x2c000803b0256 0xee018803301d6 0x3be00082cd01d5 0x299a095c1331041) (w 0x1b4095413984b2 0x1d44a3412b8b5a 0x172c062812b02ca 0x407784a108ee)) (q (w 0x3be01d803101d6 0xae2095cbe30f69 0x4ac1a684ab1452 0x1a6417c82d105c2) (w 0x172c062803508de 0x4fe250806d08ee 0x107416085d30089 0xd3425f83e50832)))))) (q (q (q (q (q (w 0x6bc168832f0256 0xd440ca8b0d05f2 0x1401a846f0d32 0x11627b821700da) (w 0xa341478139093d 0x1a345f28a9f0f62 0x1a0c022805108ea 0x3ac005813f096e)) (q (w 0x314250803b0066 0x407784770b96 0x10441ed40458062 0x2c0228165090a) (w 0x11dc2e5803101d6 0x1282022c00101de 0x4142bc412b8256 0xd3425f879d00f2))) (q (q (w 0xd440ca82f905a2 0x217c002803500da 0x11dc2e580c509da 0x41623786990942) (w 0x4ac08280bb00a1 0x3bc2508045060a 0xcc01880010076 0x280c0b2403b81d6)) (q (w 0x32c1d18236808b 0x11dc33e8035139e 0x199a077c46f0d32 0x2ab41e583b50706) (w 0x211c2bb86230b4a 0x8cc3fc805101de 0x206c01680050f0e 0x128403684770cfa)))) (q (q (q (w 0xb409983e91086 0x210c250806d1036 0x2c018803301d6 0x172c022803b0002) (w 0x128427f803b08ee 0x273a019c0310076 0x941f8403b877e 0x3ae1df836513be)) (q (w 0x1caa077c4a100da 0x1fe250807500fe 0x10341ba81150825 0x208c0668383082a) (w 0x1fac410886f0efa 0xa6c2d684b7103a 0x1b44357807f0e56 0x314002867109ee))) (q (q (w 0x1ec03a84770b96 0x4c25080ef02ca 0xec4f5816480eb 0x1d4250801300da) (w 0xcc018800b0002 0xee20486e28003 0x2c01980eb0609 0xc400084a100da)) (q (w 0xc400084a109fe 0x2e64780508003 0x283a018c141141d 0x2019c21304b6) (w 0x148c5c5400184ca 0x16ac00040758826 0x18241be852880ff 0x1a040ee8458819b))))) (q (q (q (q (w 0x3be52f81b881d7 0x14fa082c1cb056d 0x1efa08ac7f918e6 0x16ac08a412b86fe) (w 0x92408241158002 0x35e02080d6820b 0x1f443dd89ad0f25 0x1dec13b41338b56)) (q (w 0x1eb426f87c3101e 0x45400081330fd2 0x4ce2d587d0822b 0x4e600085ab1035) (w 0x32a09fc1330001 0xd4204840505a2 0xb436f869900da 0x16ac421846f0f26))) (q (q (w 0x2c0a065c5ab0ff2 0x32e06580510a16 0x11dc3c9819d0dbd 0x114441c878706fe) (w 0x1c6a0a0c5ab0c3e 0x3660b2814101b2 0x454000813f0196 0x172c2df81e48197)) (q (w 0x11dc3c986df155a 0x240450584510082 0x188c41c878706fe 0x88c2d583e90136) (w 0x4cc06c8b030266 0x26e09c80010196 0x26c065cb6b0001 0x20e43c380f48137)))) (q (q (q (w 0x1e4c01680050f76 0xb609985ab0ff2 0x1b462280f51109 0x9dc03e84090cba) (w 0x1fa43d684a708ee 0xb43bd880f16fa 0x16d404d80010266 0x22f41a0402d8136)) (q (w 0x26e226838f1582 0x13f42c981071831 0x20e406686b881b3 0x41e02181c10a82) (w 0x41c028812901b1 0x36600084eb06fe 0x37c08ac03514a5 0x396094895d01ca))) (q (q (w 0xc5c1e7864b0801 0x225c10582f10666 0x197c34788a506b6 0x70408384c1019a) (w 0xdfc07280510086 0x141403f842f01b2 0x170401540d9805a 0xd74204865f0806)) (q (w 0x1112072c37f1312 0x39401a895f12c2 0x13a416880df0136 0x427d84bb0252) (w 0x1441bf810681bf 0x1fc01684eb01be 0x2abc45240df81b2 0x41c26080cd0cbe)))))))) (q (q (q (q (q (w 0x144021837f0382 0x36406f84bb11e2 0x72c4e240d980fe 0xa3c135878701da) (w 0x1fc44e81b9051a 0x4fc267857b0a0a 0x1afc27b86af0c56 0x37e000853f08de)) (q (w 0x211c187833b0a1d 0x102c207826d0722 0x1b7c44e8ac10372 0x1a14315842f0b56) (w 0x14fc04884f70d5e 0x11cc35280df02ca 0x4fc016800101b2 0x26a048c0011606))) (q (q (w 0x123a04dc0010b56 0x36616182c50856 0xd4021896100a1 0xefc04d86b10222) (w 0x19ba04dc00101b2 0x36625a86d71396 0x257c2aa8af50229 0x43427180b3039e)) (q (w 0x164c60d8bc703ea 0xba44ae40b389fa 0x33421e40b38166 0xdfc0e081070982) (w 0x2cc06fc0510086 0x24404d800100fe 0x253456040b3805a 0x2e7c5e340e586fe)))) (q (q (q (w 0x6c40c380a1058e 0x39401a896112be 0x286094844d0902 0x284c2aa8087124d) (w 0x23c44ae82d10142 0x37c27d82c50586 0x406c807f0166 0x2c0c01680910136)) (q (w 0x18c1c140878002 0x254250804104f6 0x2adc54d841b00e2 0x1c5c3bc841f0f9a) (w 0x2e343ba87c70972 0x11dc2e5812b094e 0x144352846f0d7e 0x1d2031c1ab08e6))) (q (q (w 0x107c41e8af10d42 0x144392877911b2 0x2b041e781cb038e 0x1e041bb827f0596) (w 0x18ac25c857b1056 0x1c627b86af0d0a 0xfbc036837f006d 0x106a01bc4770cba)) (q (w 0x1e1c39685bf023e 0x6e442384ad1536 0x11fc27b86af0dbe 0x1fc01b80410ef2) (w 0x1c423986a50972 0x4016808700c6 0xdc0be8050806f 0xde016808700c6))))) (q (q (q (w 0x11dc32e841707dd 0x1c6387837680c7 0xdfc0dc859b0051 0xb5427b86af0d0a) (w 0x297403180410706 0x1c423b867105aa 0x594237869901f6 0x21c016842f006e)) (q (w 0xde03f87f88053 0x113450940298052 0xa4031c3bf1582 0x1c627b8685005a) (w 0x128c03d84530ae5 0x16ac42182d5002e 0xdfc36f8ac10372 0x1a64038816501f6))) (w 0x11bc34286af0cba 0x21c21784f708ee 0xdc000802d0052 0x178196)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,17531416866987304116436998),(3,517972787932028935),(5,138554237378606),(6,1116995523670302840),(8,1121499123834839191),(9,1794255),(11,8265069188811980013599),(12,4036739808165791985887622189936601575897423887),(17,138555108565047),(19,337594504640363670422119646449720956813340),(21,1288112508703596558),(22,8265123243002826063903),(23,114363102503057),(24,6751778579393078878234),(25,66526896422944),(29,119305132630072),(30,995415378846400626),(34,10552672637129091137568),(36,138551015956594),(37,1135020358949396495),(40,1425454),(41,138554237534395),(42,1135043460573347929),(43,391843406298734618),(44,1135030263950303325),(45,1288047087694594070),(49,106393552768328250715398176),(50,9297978716112698990618),(51,9150517408498885935224),(52,19940752661495786826080984595802882079),(53,7464223872398003729398358012690466),(59,411099983824577139094696388581190034382892),(63,16980066335),(65,25993897523210070901538822),(68,19109721485375612037220243545558081558),(69,391843406298734606),(71,1012721392360838498943123038222),(74,1288047087694561294),(76,409845160357314579),(78,16617094427677771867898303765843034118),(81,1139531114798727325),(83,932353985658077230),(84,7933054828629254611086),(85,265742616732360733),(86,1277980),(87,139100771704989),(88,842273745968218226),(90,579425459663894030720105799722),(91,7342497225312352008643822783447046),(93,136351656042528),(94,66498742345067554189582476),(95,10805018672),(97,66193153172863779785138198),(98,1288047087694594062),(99,623989483040291292909955923990),(100,12765664863547799822362),(102,130869909538296972857040910),(103,70730425570671318937632847),(104,1441182670305615901),(105,15033663521),(106,479173069921986525033259859857750337249307),(107,10551893424771143294983),(109,3758350353),(110,164379270201350),(112,10470162465),(113,1277985),(115,1040449725315604655),(116,1179681),(117,8275463306768348995063006542135310),(119,6778789967),(120,11807051214343889190944),(122,2028436572725059266782029164961798),(126,13578425000093626638381),(127,14905419600110310195234),(128,138554237534254),(129,6714970653592272502815),(130,175925551767584),(132,166029410254883),(133,74961665795221623469981728),(134,12081004712),(140,1008859096780374042),(142,856725237389638863758578597914),(144,102816619053134),(150,9334894774494520754291),(151,202317388062737),(152,74961887160650264221007992),(153,16711630906),(154,1612345298024603689),(155,24696889392),(158,282276625233717865230715060255),(159,12482723871),(161,34397790741342739308932007512756051974),(162,833264898855452814),(163,2176931999320511864846),(165,12987052816778924843040),(168,824257699667894444),(173,2140029502325308669958),(175,1342130966965354539),(176,842269349196734606),(178,1753174),(179,113813212414094),(181,960673812940915499691307376719),(183,1058448727105191982),(186,4243233078741328805926),(187,175925618925600),(197,1058470170803470504),(210,1116992772809949214),(212,708172733762614003680923615263),(214,911230258850755473722701373472),(215,14228750536),(220,202316918300751),(221,25841274978329),(223,583966414772609378673503750622413647503383),(226,195611150781955346336275677201),(233,66524144861216),(235,2028481148541439834960613202976797),(240,12322888955435275247623),(247,2312328408058450683973249662074895),(248,4206118886174890352646),(249,355810211233259546),(251,102816485367922),(252,102816619585650),(254,1121499123901980838),(255,792727002435403815),(256,282280555275775397087943393303),(264,3689560502618242146318),(266,9150593966938469662752),(267,1855549573439946769),(268,179772432990214),(270,247724369865023502),(274,981902929555538035),(282,1282437144757820672137991676139454007936737286),(284,16913268769),(285,1117019716349255887),(296,1040449173949112462),(297,1117019716349132998),(302,968390482211733654),(305,15975272211790069760031),(306,33),(314,972895731307823218),(332,247606446115881701997610811420),(333,136354878382177),(338,544988887131815968),(340,1135011022429913265),(345,1441218405239021600),(350,36573216047057574356574222),(358,126456119107681),(359,136903762043084),(364,113809185431598),(365,12027664488512367419398),(366,12027736552154121953286),(373,11812429870),(374,2039841),(377,2072609),(380,968387732626915470),(382,70730646958599258543751206),(385,9150625516333104226419),(386,14362787863),(396,842268248410013742),(398,3579064710501329395744),(400,1058448728111824942),(401,1121523314097201198),(402,8523377664983972364403),(403,3367551376800415157656411500290138221190660130),(406,11806758473766678151200),(417,1058472918575366190),(418,264949393471234821048244518918),(420,11806974655894640771104),(421,15200662105623265411104),(422,1612355193965133894),(428,2332729674414680884921992781348896),(434,986406526230118514),(435,156547503022194906266844687028741608718342),(436,9150404769024338821150),(441,156546838469059099109592730127791477219354),(445,53332220125216),(454,1058472921126330575),(456,30226576990133590396829724),(460,1139535512979595432),(461,120409074057391),(462,123159329751184),(463,136345952133150),(470,104576031436796394391986205),(475,247724370401951767),(476,8043708210992822616093),(477,9150593984538038681654),(480,972895731307430002),(481,470998320466051795553780915749505871372314),(482,119860996235379),(486,112443752355270242096021554),(491,36574212364917082023452704),(492,1040449725315334286),(494,74961001523237055661473824),(495,2213825479221526577166),(499,136351656124446),(502,41210733333608800110643659473311490070),(503,17594266599438),(509,8782565635006407011434389515264029),(512,1747451636638908488),(529,297135835857889432578000748568),(530,213857293451270),(532,216056316706822),(536,12618090910408166268998),(537,1135036313881780394),(541,436899196801646618),(542,432),(543,842273747646120104),(544,145657470359732989718601013915608349401111),(555,15052993577442286829597),(558,15089702383366206349318),(562,6899906535768945041562),(567,420),(569,416),(570,66524144853024),(571,428),(572,424),(573,31133529438104465258635282),(577,8486484176836486152307),(578,10551929453568162258970),(581,9187460451637516640371),(584,411077715827796721407849408258558233034758),(585,10551929453568162258958),(586,1035941726299537583),(589,517973337956999210),(592,17594266632214),(602,129208120270962),(603,15705358563),(604,15436898419),(605,15705333875),(606,38385657121833837486081225206396092447),(614,103916399558813),(626,116562259992721),(627,127006882013353),(634,113811266068653),(635,413),(636,355810211233259542),(640,129207784661199),(641,14942074387581001416719),(649,3547447),(650,1751930493898842135),(653,69823399137573463825432678),(662,138554371817644),(664,138554371571884),(673,1666451723256750181),(674,129208053096635),(679,517972787932479526),(680,134705409581170),(682,124808731189362),(684,134155586650226),(691,113256207884318),(693,1121520566459342962),(694,139104664330354),(695,129757607059571),(696,1040445321497026649),(698,136355885244595),(700,23575750736072334194630662),(704,8523328073703642038304),(706,3579082725449796026397),(711,136351656050720),(716,2039838),(724,4026925088),(736,3547423),(738,15089887040847405711394),(741,3514655),(743,1058448728514674830),(744,100617193595030),(750,1139513522344288370),(753,1017928977057505394),(754,1117015865104793657),(755,18438295717155610491609113),(758,14794739135668052885538),(761,26391433527334),(765,11031603344631304355874),(768,98967926202513),(769,127008090284239),(771,1121523315238363340),(772,3547439),(774,1666430276136091730),(778,409871001766641678),(780,1116992767172804638),(784,126458200187035),(785,1135035763588194379),(786,1058470169864003759),(794,3547457),(797,3252597),(798,1121523315976298665),(801,3318087),(807,1135011021960126620),(810,481918149437284378),(811,109412029908202684592807978),(814,3514703),(824,3514711),(830,3514715),(836,1843230),(838,4026916896),(844,3449191),(851,3481963),(853,1139539912234213546),(857,123157785034785),(862,3416435),(863,3449203),(868,120906233092572646318964786),(871,124259109585010),(875,1121523315976364201),(876,86441553675605619815735313),(877,113648177664786774172270688),(879,53332220174368),(881,66527366414392),(905,57128644878783260614418486),(931,199018853261347),(964,103366643802266),(967,15100985398),(968,66527366348848),(970,10551893420373096783894),(971,1058448728716075162),(972,16711598134),(976,96768432914478),(1021,7261716727097430492021553269260367),(1023,916146359718112981084990226462),(1027,8265136754352538648718),(1042,69823841746828046554751146),(1069,104581381609640746623402010),(1073,113813011112078),(1075,8671005645374336917646),(1079,1117019166458323040),(1081,1058459725644046478),(1083,10551947470165694996502),(1087,4026794001),(1088,29319698112917294823981078),(1091,8670811988390866919538),(1094,11142297321521979711530),(1095,136354475982937),(1100,8486340044054076768371),(1104,1855536377958367264),(1108,126451958202425),(1109,12986944727088460570656),(1116,3481959),(1120,1017933926738837618),(1121,129206509420719),(1122,30239724142617),(1123,136354474958935),(1124,12618036865563303231567),(1125,846779546565165170),(1126,9150625516333104226454),(1136,175933739204640),(1137,544984488548368416),(1139,1013423728900579470),(1144,1044962122311065775),(1145,1843224),(1147,3514721),(1151,411078048925822023393198867443441444667426),(1152,29319845736435871566487583),(1154,166029410222094),(1158,3481903),(1160,126039814907800414474436634),(1161,842273197621723251),(1165,102816485294234),(1169,130872972157180921396854798),(1170,96768433111086),(1173,9150593984536427307062),(1177,113811198918822),(1182,12617998514),(1183,287),(1185,16643465246),(1186,1062978718233223343),(1188,1121520564580032626),(1191,1058449279075868826),(1192,3416411),(1195,13960339654),(1196,129206643695786),(1203,1612355193964904486),(1204,1053905541636317214),(1206,8634112177563386011744),(1207,138554371711148),(1208,96723216208173269390852128),(1211,11878760480),(1213,481917599077490714),(1214,113813011087535),(1216,138554371612844),(1217,123159598211216),(1218,7464540823129261119710281981100076),(1219,102816753819802),(1226,12765664862997775466522),(1228,16643465271),(1231,12617969311018801094687),(1232,108203325485547936780312655),(1233,15772434587),(1235,15772434575),(1239,1058448728581857422),(1240,8523413693780991590574),(1241,1666447868322136114),(1243,1099002568590942322),(1245,166029410254886),(1247,103915594293390),(1248,96218677321870),(1250,503637843795665278203456558679590902759458),(1251,9150638968851158327395),(1253,1121520564311597170),(1254,120410617757883),(1256,1099002566443196530),(1257,1040449725315760270),(1258,13960339611),(1265,12148154512),(1268,202317388120111),(1271,486447589735653418),(1274,842273747041992818),(1276,119311374598343),(1283,124807925784691),(1284,134702725243050),(1286,1139513521673158810),(1293,1040449725517127830),(1294,1013413832088191132),(1297,129206576603278),(1299,53332421509149),(1301,24181431311140196295327761),(1308,202317387923503),(1310,9150593980134220038176),(1311,3758489632),(1314,103366643867762),(1324,1040428282691272873),(1326,12618090908207934595091),(1328,6979977264),(1329,8154429267762761384050),(1342,1121523315976626377),(1349,343),(1351,1378133375638200343),(1358,69521277926230652866912298),(1359,3758481440),(1361,1135043461982617789),(1364,58830449360938),(1366,409868250168680467),(1371,8634112156672665083962),(1376,1585320401323024416),(1380,3652689537967054798854),(1385,8634112154473641828406),(1391,112443752355270242096283730),(1398,1044962121573064870),(1400,1842027226665984034),(1402,123159127916625),(1404,13208413755560050876454),(1405,481935193277063238),(1410,104576326557677776622018591),(1417,136353266909241),(1424,102816149545006),(1430,96768768688283),(1431,846779546095444138),(1433,1121524412870746278),(1437,101716571013289),(1442,1135030266030686301),(1443,123698749366295),(1455,1008919578443186230),(1456,12214280222),(1458,1008923978100318286),(1461,16711942240),(1463,11409670193),(1464,936862535235256395),(1465,1008885487341592592),(1467,130872971697813208642543630),(1470,981897974974726225),(1473,1139544861982556253),(1478,53332488618016),(1489,1058449279075877039),(1491,124806650757288),(1493,544988886594871328),(1494,111613048217770),(1495,1693419988130259000),(1499,842273747780321437),(1501,103366643761295),(1506,1117019716348993711),(1508,13960339627),(1514,1835041),(1520,8265123242997524987979),(1523,12683968544),(1524,8485749997727039873047),(1528,1010270902122921203043815292947),(1532,175925887361056),(1534,1441184869798633497),(1539,1950125162796302374),(1544,747805852612901954708832616486),(1570,8043744286519219970071),(1575,1117005969499996217),(1578,539769061058762446553242501160),(1581,108203104088588605979025455),(1583,10552672637127210827790),(1593,1135026965347295259),(1598,1135035761440448555),(1599,129207784521915),(1601,119310837670039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2536538 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xa626a84f100d1 0x35c07a845d0189 0x3aa01bc4770b96 0x2b0407a8037079e) (w 0x13dc34280ef0dbe 0x11dc2e580d70156 0x5c03f87ba806f 0x4fc3c3803680e3)) (q (w 0xb403f8071085e 0x146a016c07f0ff2 0xde2678603084e 0x46c1f7800912cd) (w 0x26237869900fa 0x312038c41d06f5 0x172c02f820503de 0x11dc4bd86550942))) (q (q (w 0x1e410c82da80eb 0x7c203fc08100fa 0xfc118822f0406 0x144c02d8095022e) (w 0x2d1c250405b8b82 0x24644786de810f 0xda04ac39f0dbd 0x48c02840378916)) (q (w 0x2860b880508137 0x142055c1b300a1 0x4a402840b382da 0x3660d380508197) (w 0x142026c04d00a1 0x4940284047808e 0x3960e8805081bf 0x142075c1cf00a1)))) (q (q (q (w 0x26fc02840ed82c6 0x3d64e0805081df 0x226207dc94500a1 0x244c0284107832a) (w 0x4560ca89b08223 0x14208dca5900a1 0x2cb4028411f965e 0x49659d80508247)) (q (w 0x142094c5cf00a1 0x23c4028412b8f12 0x4fe5e280508273 0x1420a0c16100a1) (w 0x18f4028414d92fa 0x55e3128050829f 0x1420aec94f00a1 0x2e8c02841618f2e))) (q (q (w 0x5b61cd805082c7 0x1420b8c9af00a1 0x24cc028415182a2 0x5fe443805082fb) (w 0x1420c0c49500a1 0x4c40284183904a 0x3600680508263 0x1420c3c5dd00a1)) (q (w 0x2bc028406780ce 0x6263008050815f 0x1420cac4f500a1 0x219c028419d9186) (w 0x5160a28050833f 0x1420a1c14300a1 0x94402840e781ce 0x326064816480a3))))) (q (q (q (q (w 0x88c1f3839f0dc5 0x43b0876d0ece 0x2aa0d3c0010d12 0x12fc2a441ab821e) (w 0x179c5fe41b1898a 0x18ac3b7872d0496 0x10441b441b389ee 0x1d820dbc76d0ec2)) (q (w 0xb9c0ce41bd86d2 0x70e2088358833b 0x20f20e4c5ab0201 0x208c42287f3035a) (w 0x72e27b86af0d0a 0x1b220e7c0010edd 0x7461a285ed03d2 0x4220eac5ad0d65))) (q (q (w 0x42c3e240f781ee 0x1f442d682230b56 0xb9c0b386068213 0x1f440ea81088217) (w 0x25604a875a8213 0x1d840de876d0ae2 0x99411181a70002 0x6cc08441a78b56)) (q (w 0xd410e4109834e 0xb9c396876f02ce 0x99408441678c0e 0x16bc0e785ad0213) (w 0x188c51541098212 0x69e3b787f90e1a 0x1eea0d9c2e3035d 0xb343b041bd8212)))) (q (q (q (w 0x408487550eda 0x1d844a1858083ab 0x7560ea80010eda 0x6f60ea85ab0379) (w 0x2e0ea85ab0015 0x211a0eec5ab03a9 0xb4401441e3895a 0x31cc00381430062)) (q (w 0x170441c8c5f1036 0x1e1c2378699087a 0x36c09a80688053 0x20e463980290062) (w 0x78c23786990f0e 0x15ec0098843108e 0x2c0de81dd0fa2 0xa60ee876f03aa))) (q (q (w 0x1d3a018c19502a1 0x2e2034cb450b0a 0x6c480844d01e6 0x2f200dc30b004a) (w 0x260c1d0834701e6 0x6c431836b100e 0x206c386838900d2 0x6243e888290ede)) (q (w 0x16ac01881b50552 0x2c25b80131396 0x1340de81d50052 0x6f407380508017) (w 0x2e132804d0016 0x16bc00585ad039d 0x250c54f400b8016 0xa600580010037)))))) (q (q (q (q (q (w 0x2a7c304828d064d 0xc60e0843d0d1a 0xb9c5d5837112ad 0xa6132802880a3) (w 0xa2034c1090f32 0x4cc01440b98b56 0x12840368106817b 0x12e4280806918e6)) (q (w 0x39e05c876f0016 0x11416783c10151 0xd4386806d10e6 0x317c40d86d910ee) (w 0xa43b784770b96 0x2f407380130016 0x7c35540458172 0xde0098607006e))) (q (q (w 0x22401f80c10469 0x1d5c3e287c30422 0x2c1a887750f8e 0x1c44582871e8113) (w 0x271428e81bb0616 0x1ac0a982690a42 0x18242a180f70062 0xa3c4a886bd0d5e)) (q (w 0x11cc27b843d051a 0x4243468a9f0382 0x4c26785050af6 0x2c014803702ca) (w 0x4c01b81650112 0x11426785050052 0x206a044c7d1006f 0x20a43c38839097a)))) (q (q (q (w 0x2240098037008a 0x62a01bc0370ede 0x12d436b89cb0652 0xa40348045006e) (w 0x16bc5ea80290b5e 0x1b2c1e640378052 0xe01f85030006 0x2641d8805f0a99)) (q (w 0x84435e82090006 0x2a7c3e184730d1a 0x1dd43e38757156e 0xdc014857b0212) (w 0xbbc16d40458016 0x1364530881506ce 0x13c40ac826d05fa 0x1a6423d80ff0be6))) (q (q (w 0x140c214864508de 0x13dc3578137007e 0x1284037872680d3 0x2c0f5809712f6) (w 0xa3c034807680df 0x1a3454f81470412 0x2c1a881090382 0x3dc037843d0c12)) (q (w 0x2c01b843d0c12 0x11ea034c013008a 0x44c35e85c517e2 0x17cc2398209051e) (w 0x7040ac8a3f0b52 0x1d8c3b389690ed2 0x15ec02280690ea2 0x4c00580370052))))) (q (q (q (q (w 0x31cc03a8846808b 0x4c07b80bd0172 0x2c084843d0c12 0xa42cc8045006e) (w 0xc42d58c7c808b 0x133c08481c1026e 0x182407b84f70d5e 0x2f4014800b087a)) (q (w 0x6ca005c037008a 0xbe272836d005e 0x2f5401485af0015 0x1eba005c0290b5e) (w 0x2c0848755005a 0xa400580168053 0x1d840058094802f 0x2e00b8599002e))) (q (q (w 0x2c2d780010d12 0xdc451c400184ca 0x12ac306400b8a42 0xa61338000802f) (w 0x2016c1810001 0x23c22b40318a8a 0x201bcac106ae 0xb640d540458166)) (q (w 0x1ed43db86f515f2 0xcb42f2824d042e 0x22e427b862b00ce 0x1a600080d308f2) (w 0xd2c22b877315e1 0x13dc038824d04aa 0xa5c4c2884080df 0x1ee45b782470b52)))) (q (q (q (w 0xdfc1e7806f001a 0x313c36f8ac10372 0x1a4056832d0bca 0x18ac02280a301a6) (w 0xc427b86af0d0a 0x1e1c01b40698002 0xd3426187bb0ede 0x12b424d87f91552)) (q (w 0x10f42e084f70d0a 0x210c03884791172 0x1a603485b0806f 0x128456f85150d89) (w 0x1124221808d0746 0x11341e78aa90616 0x210c36f8ac1095a 0x1a143dd87870ff2))) (q (q (w 0x1be23786bf09ee 0x203ac1110001 0xa74000407783ee 0x23e0b480008113) (w 0x204ac1730001 0x27c0004097814a 0x2961418000813f 0x2054c2870001)) (q (w 0xa2400040b38546 0x2f6014815e8173 0x2073c1f90001 0x9f400040f3853e) (w 0x4262f18000820f 0x2088c93d0001 0x3ec00041139412 0x4ce389800081f7))))))) (q (q (q (q (q (q (w 0x20a3c9cd0001 0xa40ad41519292 0x47e08f800082b3 0x20adc029151d) (w 0xc6400041298252 0x28e051800082bf 0x20b4c9870001 0x10fc000412b8256)) (q (w 0x606232800082e7 0x20c4c9d10001 0x232c000418b975a 0x6ae0148c10832b) (w 0x20d9cbb70001 0xa414c41bb9642 0x5060a08000837b 0x20e7ca450001))) (q (q (w 0x31fc00041d5865a 0x78e4fa800083bb 0x20abc1570001 0x584000415d82ba) (w 0x796266800082c3 0x20b1c1630001 0xd2400041e78642 0x486090800083d3)) (q (w 0x20b6c16d0001 0x5c400041eb8732 0x7b601483fa82e3 0x20f7c1fd0001) (w 0x2c400040118022 0x16602c80008163 0x2096c12d0001 0x5fc00041f19776)))) (q (q (q (w 0x7d6599800082ff 0x20c1c1830001 0x246c00041318262 0x36006800083ef) (w 0x20c3c1870001 0x2bc000406780ce 0x7e61a18000815f 0x20cfc19f0001)) (q (w 0xa409e416f82de 0x7ee5068000827b 0x20d4c1a90001 0x124000405380a6) (w 0x12601480b68003 0xa02dc02900b5 0x3d408640038052 0x2de43f86f48053))) (q (q (w 0x3d60bc817b0b51 0x17c0308ad30a99 0x3d40ac405f80f2 0x3d608c87ae80c3) (w 0x57e0fb815f0051 0x3d4423806100dd 0x31400285ab0af6 0x128402f843d0b82)) (q (w 0x11bc35f8075011a 0x1a42d580130ede 0x1a42d582390062 0x7b44db816480c3) (w 0x179436d87410abe 0x30c1f640698f5e 0x6dc368808100d2 0x10bc27b843d0776))))) (q (q (q (q (w 0x313c5d7406982ca 0x1b6a037c7f10fee 0x1a14368806f00c6 0x26dc2d5855f09ee) (w 0x16ac0344063896e 0x18401884b700c6 0x18e02280a30026 0xd92034c03503fd)) (q (w 0x1860308097010a 0x8c2037c4850edd 0x1704040849300d2 0xa2c47040698a26) (w 0x1dbc03487ba8147 0x2a405c81db0146 0x23403787ba80d3 0x13dc315816500d2))) (q (q (w 0x18c030843d0b82 0xea030cbd5008a 0x1b4041840504b6 0x6406283ef00ba) (w 0x43c00787fd05a2 0x25b457c89a1069a 0x1df43f5882310de 0xa6c3b088271042)) (q (w 0x11e42e088b90d4e 0x2322007c223087a 0x24441087fd118e 0x23041d184770ce2) (w 0x3c09080e70212 0xc403084b70026 0x98404d81ee801f 0x7340dd870c8033)))) (q (q (q (w 0x7ec145818d056a 0x18ac00c81730152 0x5b4022809709ee 0x3e5ea8061001e) (w 0x210a018c9c71081 0x106419d83910cae 0x1b7c5608071153a 0x13dc34281b10ff2)) (q (w 0x11bc35f84790d4e 0x4140de403b909a 0x81407c85250f76 0x18d401b80f10076) (w 0x2d4261884d087a 0x4cc0eb4037908e 0x1dcc3d887ad0e6a 0xa2c05982b30c32))) (q (q (w 0x34a01dc43d0c6a 0xec095405d815e 0x11042504061801e 0x206406a80639582) (w 0x1db43dc8a3d0fee 0x197403088350f0a 0x13dc23b81cb0d0a 0x994050802d001e)) (q (w 0x4141078ac880c3 0x1ebc10a8009155a 0x10f431a8821104e 0x149436886db00ba) (w 0x2f844f78aa909ee 0x1d843f58823101a 0x3c0a980a100c2 0xec0984009805a)))))) (q (q (q (q (q (w 0x2a400780b301a6 0x2cc06982150012 0x16c400480a90516 0x1760dc87ec8013) (w 0x1ed43d686570f51 0x2e342af8b8280c3 0x1b4429a85370b06 0x74c126852109ee)) (q (w 0x1fdc32b881880d3 0x2d403080691082 0x28408380370396 0x11e4353800902a6) (w 0x120a030c02d001e 0xf0c250816500da 0x11dc33e843d0b82 0x20e0e9875480df))) (q (q (w 0xec08f81b500de 0x1f402f804880df 0x1fdc01888190942 0x72c037876d0f72) (w 0x1afc23c86a7011a 0x12e44d1806108de 0xc60078009005a 0x5640bc817b0569)) (q (w 0xdc250807d00be 0x268c018876f0f76 0x10f423786350d7e 0x24046800f0972) (w 0x6b43da4031805a 0x14140f48c4f049a 0x1abc342843d0c6a 0x340cf403789ee)))) (q (q (q (w 0x100201bc02d006e 0x106428a8579061e 0x1e43a3850f054a 0x11e43538069049a) (w 0x1427b821700e2 0x1840e3815880c3 0x18600281d300f2 0xf5c20c843b0401)) (q (w 0x1ed45af87ad023a 0x170425080c500c2 0x17423b867d087a 0x18603884f70d5e) (w 0x159c03484ed0a75 0xec03087550ece 0xee27b86af0396 0x28f43fb80631031))) (q (q (w 0xec3c2876d0f72 0x72c34286af00ba 0xdc018802d09ee 0xc60078009011a) (w 0x206c3fc81bf10b5 0x213425084770cfa 0xdc018876f0f76 0xb4004808d001e)) (q (w 0xde3fd87e88063 0x462018c2650061 0xc400487af011a 0xc62d5800997aa) (w 0x136a01dcaad0091 0x1284211822705e2 0x2b0445580d5089e 0x206c42187f90dbe))))) (q (q (q (q (w 0x11dc32e86850f0e 0x1abc02e84791172 0x18d40f4824b09ee 0xfa408084ab087a) (w 0xc401687bb0af6 0x6a2030c009001e 0x1eec0308165127e 0x10940b540618062)) (q (w 0x1b7c06b8ac1155a 0x1e1c42387f90c46 0x174342843d0b82 0x1eec40d84f70d5e) (w 0xc4016876f00c2 0x22016cbd5001e 0xea004c02d16d6 0x210c4238623095a))) (q (q (w 0x5ba016c4790d4e 0xc625c89a3134e 0x6544d181eb0b61 0x28401881e302fe) (w 0x13405340318012 0xd3457c82d1021e 0x25b441184791172 0xc414d8821104e)) (q (w 0xa6c004403b8012 0x10416b861480bb 0x1fac1328aad0092 0x2034411896d17c2) (w 0x1a9c02e87611042 0x3c018803b08f2 0x73c0c38aa28077 0xec07381890d9e)))) (q (q (q (w 0xc60048031096e 0x12e40e485ab108d 0x24c39881428077 0xfbc25082d1000e) (w 0x43c03681b30a9e 0x97c0f7823d008a 0xb640a0810d02e6 0x6f2020c019009e)) (q (w 0x289c29281350412 0xe2409780db0b52 0x1abc3c3870d039a 0x12b423c88b909ee) (w 0x130c0978702809f 0x1abc2d58041009e 0xec2d5881b09ee 0x50201dc5ab1086))) (q (q (w 0xec3b7404185b2 0x97c0f7403b8b56 0x6407680d9021a 0xc4132803a809f) (w 0x16ac414800f0012 0x23405c403b8062 0x4603680110942 0xdfc57d82d70059)) (q (w 0x210c423881b0ff2 0xec00785ab0ede 0x17601884b90392 0xc4425681e10091) (w 0x2ab423c865d0d4e 0x208c5f087eb08ee 0x1743b08821101a 0x12e40e4803b04ca)))))))) (q (q (q (q (q (q (q (w 0x2007c031001e 0x24018800f0b56 0x2655185588003 0x1db2007c5ad0001) (w 0x18ac07840318106 0x16b4054828b09ee 0xee02281310002 0x16b43dd80870edd)) (q (w 0xee01d808d0002 0xea004c0090149 0x27c071403b84ca 0x17607280e88093) (w 0xea030c1530151 0x201dc0010b5e 0x12e44d340638b5e 0x28401d816f03c6))) (q (q (w 0xa2c4bb82ea80d3 0x12e404f819501c6 0x1a4050803b1346 0x2a4145803280d3) (w 0x125c13280450262 0x3842d440338002 0x57c4928047036a 0x394075817280df)) (q (w 0x42d780328107 0x31400284a08003 0x210a002c4770b96 0x940a682d112ce) (w 0x40be810f00ce 0x11e445c800f008a 0x31401a80aa8067 0x1fe2043c4770b96)))) (q (q (q (w 0x25c2418037005a 0x234250800500da 0xcc00084791172 0x994034800f0ede) (w 0x39c36780088003 0x12dc01d800f0002 0x6031804500d2 0x98a002c0450171)) (q (w 0x10f41dd83dd0bca 0x2657a8165034a 0x5940db830507bd 0x1c042f280da801f) (w 0xce02e811a805b 0x76c21e8c07016d 0x43c006828b000a 0x634492815f0376))) (q (q (w 0x1ba01bc0450152 0x37c054828b015e 0x1403b8037021a 0xee022800100ea) (w 0xec2d881d30f1d 0xdc086811b036a 0x57c006800500ee 0x36000804500ea)) (q (w 0x38c07980330219 0x1d403b80a9001a 0x160008005008a 0x1eb43d7892b06b1) (w 0x6dc0b280570f62 0x360b284cf0b5a 0xd408d81b5001d 0xa2c0448029021a))))) (q (q (q (q (w 0x3e0228001025a 0xdba019c19d0001 0x7c40c5817d140e 0x16b4007403782ae) (w 0x37c08d814915da 0xdc0968089021a 0x2872007c0450002 0x249416c818d13c6)) (q (w 0x239c0ec403b8156 0x1eea02bc17101de 0x281c02b8035057a 0x16c43b7803b01be) (w 0x3c219803302ca 0x19c04f80370516 0x3e02280050002 0x79a019c0970009))) (q (q (w 0x26cc2034037803a 0x1284239806d0d7a 0x5940d483ba8077 0x11dc2e580310076) (w 0x76c0948a070b5a 0x58c05281f1036a 0x268c255808d03d6 0x14022800f006e)) (q (w 0xf140428406801f 0x6342b785310592 0x2340438a070246 0x1402289a30ede) (w 0x59201bc00f0066 0x1dbc01b805780ca 0xde0078005011a 0xc4032803b02c9)))) (q (q (q (w 0x6d40ed8129140e 0xdc0b180a503e2 0x12ac022808d001e 0x32007c0051346) (w 0xcc25d830306a2 0x4002808d001e 0xc6032876e801b 0x41818165001a)) (q (w 0x3c25d8005011a 0x2df44718818801b 0x313c2f283ad0772 0x2b40ea84770cfa) (w 0x16b40da8971013e 0x23406280350f42 0x10f431a84770b96 0xdc1f381d4806f))) (q (q (w 0x18d40198045000a 0x36007800d087a 0x1eec056802301a1 0xd43d081b5013e) (w 0x114002808d018a 0x10f431a84770b96 0x36006876f001a 0x3600680490009)) (q (w 0x22427088e70b61 0x1dc08980a50ab2 0x10416c80ab0052 0x10441828880801f) (w 0x274c1b88165005a 0x234012801d13aa 0x3c2d681a500ce 0x14000800d008a)))))) (q (q (q (q (q (w 0x11409180048047 0x744e98056805b 0x8c0d2808d004a 0x340228005001e) (w 0x2f9c052400f8002 0x394075810d00ee 0x34022802d036a 0x15b4042825c8047)) (q (w 0xf41a785a70aea 0x63c2d68009073a 0x3bc0c580a50322 0x278c05580df021a) (w 0x3c011801d005a 0x340028001012e 0x74c4264009808a 0xb40da80090f76))) (q (q (w 0x12a2002c0050092 0x16c44c0896f017e 0x320c01080fb0b42 0x6345d385d109ce) (w 0x278c0da80a90516 0x60c0be89250106 0x4fc25d81290142 0x7400080050196)) (q (w 0x4fc06584bb0252 0x60a004c001000a 0x4fc00480e7008a 0xc92002c001000a) (w 0x2e340674009810a 0xaac077804715ea 0x142d58b450ff2 0x240188164801b)))) (q (q (q (w 0x400285ab012e 0x892004c075011a 0x31401a8129140e 0x11dc25085cb00da) (w 0x324622400f811a 0x11cc250800f12a2 0x2d14080808d0ede 0x216a007c5ab0b5e)) (q (w 0x23cc23b867d168a 0x1dbc04684a100e6 0x25c04f800f0f76 0x142d580750012) (w 0x2417680048013 0xb3c531834e8013 0x4942a8859713f2 0x14b40a7832309fa))) (q (q (w 0x2a42d580f303ca 0x11c1ce80150042 0x57c05c804d0b5e 0x155453e400f8002) (w 0x413a83ff035e 0x15ac0d74023859e 0xd3c01184e105ca 0x2dca011c00114c6)) (q (w 0x267c1828b65038a 0xe8c3dd8a8b0ede 0x340b281db028e 0x64c492810f0046) (w 0xe7400782ab0c9e 0x1340238021002a 0x7e400285af0b56 0x1140af80a90172))))) (q (q (q (q (w 0xa2006c0090002 0x74085400f803a 0xdc418280c6802b 0x544ea80590ede) (w 0x400285af0b56 0x69a00ac00d011a 0x16ac0758af5012e 0x3c091808d000a)) (q (w 0x40fc80050b5e 0x2400a8045001a 0x142d785ab0472 0x3402281f6801b) (w 0x244431682b4801f 0x6d414584e106de 0xbac08880590156 0x11404b8025003a))) (q (q (w 0x54400085af0b56 0x34007808d00ee 0x400481f9000a 0x2600285af17aa) (w 0x5840ae81810c9d 0x12ec0fa8138801b 0x16ac00c8925001a 0x97c0a2804f03c6)) (q (w 0x400280cb03de 0x97c0a2801d0012 0x24065800503de 0x1605d80018002) (w 0x16ac00082650175 0x5ec2fd81aa8013 0x7044468842801b 0xa2c0308479121a)))) (q (q (q (w 0x8aa007c7bb0d1a 0x3a00ac1df048e 0x2613280010012 0x5dc124800d1375) (w 0x2aa2006c1c10d1a 0x66c168837116e2 0x22e457c834d0f22 0x2f2007c03508f2)) (q (w 0x12e44d1401981ba 0x89c248401d8012 0x2fe40e08105048e 0x54006402182ee) (w 0x153c277807e801b 0x32011c11718b6 0x45c07b8023105e 0x12840f980730e4a))) (q (q (w 0x182427b862b011a 0x11bc34c843d0a26 0x4ec0e8400d8002 0x1c0cb81d3147e) (w 0x11bc34c8c5b0d7e 0x45c00a817502aa 0x1824482843d0a26 0x1da44b48117087a)) (q (w 0x343b387510ec6 0x3600e80010012 0x56c104800f0799 0x18ac0bb868d0382) (w 0x2b4c23786bf09ee 0x7cc3d487b70f6a 0x17c28186cb0c1e 0x31423786bf0942))))))) (q (q (q (q (q (q (w 0x10f42e08009011a 0x1d543b9801d0002 0x1fb40104009801a 0x1b403c816507b2) (w 0xfc01a84a1090a 0x170427b862b0086 0x3621e860901ee 0x5634f80fd01fd)) (q (w 0x200ec199045d 0xedc0d04021822a 0x962d580048047 0xfbc30481c10045) (w 0x592011c001087a 0xb744cf40298116 0x190c28183af14ba 0x1abc07b8137002a))) (q (q (w 0x92412386710c12 0x1a3423b843d09ee 0x11d401f81c1153e 0x163c289801c802b) (w 0x1dba00ec999087a 0x62011c0250046 0x660d081a302f2 0x401180250095)) (q (w 0x8c012876e8047 0x153411480188047 0x8450d84ab0746 0x20403e80f702ca) (w 0x182435f806d00f2 0x421e846f07de 0x8401440198a0a 0x7200cc0190976)))) (q (q (q (w 0x2401180010216 0xd4400a401d806a 0x30400e81650002 0x642678001001a) (w 0x943b780090046 0x2401287ba8013 0x10f45bb84f88013 0x2a7c589800d8086)) (q (w 0x23c08640158382 0x90c05c8169024e 0x7040064019847a 0x242d58014801b) (w 0x343fc40158002 0x3600a80010012 0x562e0802b1245 0x3454f85991285))) (q (q (w 0x12ac1e6400d8002 0x17f40ed863b00a6 0x54c0bd80bd014a 0xa2c0f7810f1376) (w 0x2a7c34682450412 0x11bc35f85050af6 0x16ac000843d0c12 0x255c00f8958803b)) (q (w 0x34173810b0c0e 0x7600e8008803f 0x5621e81c10029 0x8626084c313d1) (w 0x10f430480f70421 0x13dc35780210047 0x1ec04c40258002 0x142400980031036))))) (q (q (q (q (w 0x43c4dd815500d6 0x1a34122820903de 0x211c0e0880b153e 0x13dc357857b0446) (w 0x182407b846f0d7e 0x9401a810b087a 0x3400e84cf0002 0x1882001c5ab0012)) (q (w 0xb4400880a905f2 0x43c4dd854f02a6 0x1a34122828b03de 0x18244238843153e) (w 0x400a8035087a 0x2400685ab0006 0x76c4d94003803a 0x233400c8a1b0956))) (q (q (w 0x4c2a180228023 0x1b4062808d0022 0x11bc1f785cb0d7e 0x24001800108ee) (w 0x115462a4011801a 0x1c4450814b052e 0x2064406802704b2 0x82423b88f709ee)) (q (w 0x288c005851c802b 0x1abc0008329012a 0x34008803509ee 0x4c2a182108017) (w 0x182407b846f0d7e 0x28e2008c001087a 0x2f2447f8371030a 0x6610481c102a6)))) (q (q (q (w 0xdc441185071471 0x2344ea8373132a 0x76c2a680190152 0xa2c00a83ab0222) (w 0x16b454f868d0382 0x19f41a8822302ca 0x3dc27b86af08ee 0x150c01a843d0c12)) (q (w 0x4009846f0d7e 0x133c25d83030022 0x1a3400a8a9e803b 0x15421840158382) (w 0xbc162825305a2 0xc0c23b86710e1a 0x202c01a8015006a 0x440098039003a))) (q (q (w 0x5600084bb0606 0xe5400c89d50151 0x2a7c346828b0e1a 0x5427b86af0446) (w 0x4c2a18039003a 0x133c008846f0d7e 0xc0c21e860901ee 0x3400580010976)) (q (w 0x772005c0030012 0x5625c80118652 0x25b410881c1001d 0x844108823104e) (w 0x210200cc4f70d5e 0x12b4007401d9152 0x16b400e884d108e 0x841088a9f0382)))))) (q (q (q (q (q (w 0xa6c00c84f70d5e 0x182400a800101ee 0x34001800b087a 0x1443b040038012) (w 0x3400f838d0eda 0x42005c0010006 0x1d7c08883ab002e 0x1a3400986bf0516)) (q (w 0x4005875d08de 0x3400a800d0006 0xc2cc823a8017 0x3e006800b0976) (w 0x1db40e186890ec1 0x1d74009875f0b32 0xc3b18351001e 0x272007c00d099e))) (q (q (w 0x6842778155000e 0x70426b84db1376 0x43c0f78942800f 0x1d8c3a883e9000e) (w 0x442003c135048a 0x1d7400987ff03b6 0x1a34104828b000e 0x18244b48351153e)) (q (w 0x11bc35f8699087a 0x2c3b4800f0ece 0x2400680010006 0xe7c18e400384ca) (w 0x23405840078ec2 0x43ca80c500da 0x402180030242 0x24fc004c0030242)))) (q (q (q (w 0x1c6c12587a88017 0x2f5454f8000801b 0x40e08102801f 0x2f540078b61001a) (w 0x3e02d843c801b 0x4638888c50ea9 0x1eea009c5ad0019 0x344798001118a)) (q (w 0x1a006c2650026 0xc09085ab1286 0x423b85cb0012 0x243b7800d17aa) (w 0x2f5400684770b96 0x2c2d7801a800f 0x1c006800104ca 0xd440908004800f))) (q (q (w 0xbcc2d58003000e 0x1abc01080cc8013 0x1eea005c4f7087a 0xc1a8812102ce) (w 0x2400380010382 0xc125813c801b 0x443dd872d0002 0x484000800d02ca)) (q (w 0x24001800706a2 0x23140078724801b 0x3e3dd80030002 0x2fa403c82490921) (w 0x8407b87bb0412 0x2c3578609007e 0x13dc21e8a9f0d1a 0x1c1a88121001e))))) (q (w 0x4400081c10006 0x1c1a881210002 0x1400680090006 0xc00383510242) (w 0x4ca 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h56 h59 h61 h62 h69 h76 h79 h95 h96 h97 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2536538 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4117,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1288,(R Z2218 u111 111),Z3536⟩,⟨Z531,(R Z1494 u95 95),Z2381,Z3749⟩,⟨(R u82 Z906 82),(R u98 Z1836 98),(R Z2696 u120 120),Z3909⟩,⟨(R u18 Z1088 18),Z2020,(R (R Z3092 u59 59) u64 64),Z4005⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4135,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R u82 Z1334 82),Z2242,Z3594⟩,⟨(R u69 Z653 69),Z1535,(R Z2459 u64 64),Z3800⟩,⟨Z941,(R u69 Z1887 69),Z2753,(R Z3931 u76 76)⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2063 u120 120),(R u128 Z3218 128),Z4032⟩⟩,⟨⟨⟨Z318,Z4156,Z318,Z318⟩,(R (R Z1392 u95 95) u123 123),Z2309,Z3641⟩,⟨Z735,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2557 18) 34),Z3839⟩,⟨(R u82 Z999 82),(R u98 Z1937 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3952⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R Z2112 u73 73) u97 97),Z3326,Z4054⟩⟩,⟨⟨(R u1 Z421 1),Z1429,Z2359,Z3696⟩,⟨Z788,Z1777,Z2636,Z3881⟩,⟨Z1051,Z1985,Z2968,(R Z3972 u79 79)⟩,⟨Z1241,(R u98 Z2157 98),Z3463,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4122,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1299 18),Z2223,Z3543⟩,⟨Z571,(R (R Z1499 u95 95) u125 125),(R u63 Z2392 63),Z3761⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),Z2707,Z3913⟩,⟨(R u82 Z1107 82),(R u56 Z2031 56),(R Z3097 u64 64),Z4017⟩⟩,⟨⟨⟨(R u69 Z244 69),(R Z4140 u62 62),(R u69 Z244 69),(R u69 Z244 69)⟩,Z1355,Z2254,Z3613⟩,⟨Z694,(R Z1548 u96 96),(R Z2483 u111 111),Z3810⟩,⟨Z961,(R u69 Z1894 69),Z2787,(R Z3937 u76 76)⟩,⟨(R Z1176 u95 95),Z2070,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4038⟩⟩,⟨⟨⟨(R u69 Z330 69),Z4165,(R u69 Z330 69),(R u69 Z330 69)⟩,(R u32 Z1399 32),(R (R Z2326 u111 111) u125 125),Z3651⟩,⟨(R Z750 u31 31),(R u98 Z1739 98),(R u98 (R u82 Z2583 82) 98),Z3847⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),(R (R Z2934 u59 59) u61 61),Z3956⟩,⟨(R u32 Z1199 32),(R u34 Z2119 34),Z3335,Z4058⟩⟩,⟨⟨Z469,Z1452,Z2364,Z3716⟩,⟨(R u32 Z794 32),(R (R Z1794 u67 67) u97 97),(R (R Z2646 u119 119) u123 123),Z3885⟩,⟨Z1058,(R Z2006 u111 111),(R Z2991 u62 62),(R Z3976 u79 79)⟩,⟨Z1251,Z2170,Z3488,Z4104⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),Z4126,(R (R (R Z189 u66 66) u67 67) u76 76),(R (R (R Z189 u66 66) u67 67) u76 76)⟩,Z1311,Z2229,Z3564⟩,⟨Z621,(R u32 Z1503 32),(R u63 Z2399 63),Z3765⟩,⟨Z922,Z1866,(R (R Z2726 u55 55) u61 61),(R (R Z3919 u76 76) u79 79)⟩,⟨(R u82 Z1115 82),Z2042,(R u128 Z3114 128),Z4023⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4144,(R u69 Z282 69),(R u69 Z282 69)⟩,(R (R Z1367 u31 31) u59 59),Z2281,Z3617⟩,⟨Z717,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2512,Z3828⟩,⟨Z970,(R u34 Z1906 34),(R Z2805 u120 120),Z3941⟩,⟨(R (R Z1180 u95 95) u119 119),Z2083,(R u128 (R (R Z3316 u96 96) u120 120) 128),Z4042⟩⟩,⟨⟨Z361,Z1404,Z2331,Z3668⟩,⟨(R u32 Z780 32),Z1746,Z2598,Z3858⟩,⟨Z1021,Z1958,Z2947,(R Z3961 u79 79)⟩,⟨Z1214,(R u34 Z2131 34),Z3382,(R Z4064 u62 62)⟩⟩,⟨⟨Z517,(R Z1468 u31 31),Z2371,Z3722⟩,⟨(R (R (R Z826 u76 76) u79 79) u96 96),(R u34 Z1801 34),(R u56 Z2654 56),(R Z3897 u79 79)⟩,⟨(R u69 Z1065 69),Z2011,Z2998,Z3981⟩,⟨Z1260,(R Z2193 u59 59),Z3495,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4131,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R u82 Z1323 82),Z2235,Z3579⟩,⟨Z631,(R Z1525 u62 62),Z2446,Z3787⟩,⟨Z936,Z1880,(R (R Z2747 u119 119) u125 125),(R Z3926 u76 76)⟩,⟨Z1135,Z2055,(R u128 Z3214 128),Z4027⟩⟩,⟨⟨⟨Z308,(R Z4151 u62 62),Z308,Z308⟩,Z1381,(R Z2299 u61 61),Z3632⟩,⟨Z721,(R u34 (R u1 Z1663 1) 34),(R (R Z2538 u81 81) u97 97),Z3832⟩,⟨(R u18 Z983 18),(R u34 Z1918 34),(R u56 Z2878 56),Z3947⟩,⟨(R u56 Z1186 56),Z2091,Z3321,Z4048⟩⟩,⟨⟨Z403,(R u32 Z1412 32),(R Z2354 u62 62),Z3683⟩,⟨Z784,Z1766,(R (R Z2619 u55 55) u59 59),Z3866⟩,⟨Z1038,(R Z1979 u55 55),(R (R Z2960 u123 123) u125 125),(R Z3967 u79 79)⟩,⟨(R (R Z1234 u96 96) u120 120),(R u98 Z2148 98),Z3452,Z4085⟩⟩,⟨⟨Z524,(R (R Z1473 u31 31) u61 61),Z2377,Z3735⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1826 98),Z2671,Z3904⟩,⟨(R u18 Z1077 18),Z2016,Z3017,Z3995⟩,⟨Z1274,Z2200,Z3505,(R Z4113 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4118,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u18 Z1290 18),(R (R Z2219 u111 111) u123 123),Z3538⟩,⟨Z536,(R (R Z1495 u95 95) u125 125),(R u63 Z2385 63),Z3756⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),(R Z2699 u120 120),Z3910⟩,⟨(R u18 Z1089 18),(R u56 Z2021 56),(R (R Z3093 u59 59) u64 64),Z4007⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4136,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,Z1341,Z2247,Z3595⟩,⟨Z654,Z1536,(R Z2460 u64 64),Z3801⟩,⟨Z948,(R u69 Z1888 69),(R u56 Z2756 56),(R Z3933 u76 76)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2064,(R u128 Z3219 128),(R Z4033 u62 62)⟩⟩,⟨⟨⟨Z320,(R Z4157 u62 62),Z320,Z320⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3642⟩,⟨(R Z747 u31 31),(R u98 Z1735 98),(R u34 (R u18 Z2560 18) 34),Z3840⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),Z2912,Z3953⟩,⟨(R u56 Z1192 56),(R (R Z2114 u73 73) u97 97),Z3327,Z4055⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1441 u76 76) u96 96),Z2361,Z3697⟩,⟨(R u32 Z789 32),Z1778,(R (R Z2641 u119 119) u123 123),Z3882⟩,⟨(R u69 Z1052 69),Z1991,Z2969,(R Z3973 u79 79)⟩,⟨Z1242,(R u98 Z2160 98),Z3464,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4123 u62 62),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1302 18),Z2224,Z3553⟩,⟨Z575,Z1500,(R u63 Z2394 63),Z3762⟩,⟨(R u82 Z914 82),Z1852,(R (R Z2721 u55 55) u61 61),Z3916⟩,⟨(R u82 Z1109 82),Z2033,(R u128 Z3109 128),Z4018⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4141,(R u69 Z275 69),(R u69 Z275 69)⟩,(R (R Z1363 u31 31) u59 59),Z2257,Z3614⟩,⟨Z695,(R Z1552 u96 96),Z2488,Z3813⟩,⟨(R (R Z964 u67 67) u81 81),(R u69 Z1898 69),Z2788,(R Z3938 u76 76)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2076,(R u128 (R u127 Z3291 127) 128),Z4039⟩⟩,⟨⟨⟨Z336,(R Z4166 u62 62),Z336,Z336⟩,(R u32 Z1400 32),(R (R Z2328 u111 111) u125 125),Z3661⟩,⟨Z777,(R u98 Z1740 98),(R u98 (R u82 Z2586 82) 98),Z3848⟩,⟨(R u82 Z1010 82),(R u98 Z1949 98),(R (R Z2935 u59 59) u61 61),Z3958⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u34 Z2122 34),Z3337,Z4059⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z1453,Z2365,Z3718⟩,⟨(R u32 Z796 32),(R (R Z1795 u67 67) u97 97),Z2647,Z3886⟩,⟨(R u69 Z1059 69),(R (R Z2008 u111 111) u119 119),Z2994,(R Z3978 u79 79)⟩,⟨Z1254,Z2174,Z3489,Z4105⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z4127,(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,(R u82 Z1316 82),Z2230,Z3574⟩,⟨Z622,Z1506,(R u63 Z2401 63),Z3773⟩,⟨Z924,(R Z1874 u5 5),Z2732,(R Z3922 u76 76)⟩,⟨(R u82 Z1120 82),Z2044,(R u128 Z3115 128),Z4024⟩⟩,⟨⟨⟨Z288,Z4147,Z288,Z288⟩,Z1369,Z2283,Z3618⟩,⟨Z718,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2513,Z3829⟩,⟨(R u18 Z971 18),(R u34 Z1910 34),(R u56 Z2871 56),Z3943⟩,⟨(R (R Z1181 u95 95) u119 119),Z2086,Z3317,Z4043⟩⟩,⟨⟨Z400,(R u32 Z1406 32),Z2333,Z3670⟩,⟨Z781,Z1752,Z2610,Z3860⟩,⟨Z1023,Z1962,Z2948,(R Z3963 u79 79)⟩,⟨(R (R Z1230 u96 96) u120 120),(R u34 Z2132 34),Z3384,Z4079⟩⟩,⟨⟨Z518,(R (R Z1469 u31 31) u61 61),Z2374,Z3724⟩,⟨(R (R (R Z828 u76 76) u79 79) u96 96),(R u34 Z1810 34),Z2656,Z3900⟩,⟨(R u69 Z1069 69),Z2013,Z3001,Z3983⟩,⟨Z1262,(R Z2195 u59 59),Z3496,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R Z4132 u62 62),(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R u82 Z1325 82),Z2236,Z3582⟩,⟨Z634,Z1532,Z2453,Z3789⟩,⟨Z937,Z1881,(R (R Z2748 u119 119) u125 125),(R Z3928 u76 76)⟩,⟨Z1141,(R Z2058 u120 120),(R u128 Z3215 128),Z4028⟩⟩,⟨⟨⟨Z309,(R Z4152 u62 62),Z309,Z309⟩,(R (R Z1389 u95 95) u123 123),(R Z2300 u61 61),Z3633⟩,⟨Z722,(R u34 (R u1 Z1666 1) 34),(R (R Z2539 u81 81) u97 97),Z3833⟩,⟨(R u18 Z985 18),(R u34 Z1922 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3949⟩,⟨(R u32 Z1187 32),Z2093,Z3323,(R Z4049 u62 62)⟩⟩,⟨⟨(R u1 Z415 1),(R u32 Z1413 32),Z2356,Z3684⟩,⟨(R u32 Z785 32),Z1768,(R (R Z2620 u55 55) u59 59),Z3868⟩,⟨(R Z1044 u5 5),(R Z1982 u55 55),(R (R Z2961 u123 123) u125 125),(R Z3969 u79 79)⟩,⟨Z1235,(R u98 Z2151 98),Z3456,Z4087⟩⟩,⟨⟨Z525,Z1478,Z2378,Z3737⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1827 98),Z2681,Z3906⟩,⟨(R u18 Z1081 18),(R u56 Z2017 56),Z3071,Z3997⟩,⟨(R (R Z1282 u73 73) u81 81),Z2205,Z3517,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4119,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1293 18),(R (R Z2221 u111 111) u123 123),Z3540⟩,⟨(R (R (R (R Z559 u67 67) u73 73) u76 76) u79 79),(R (R Z1496 u95 95) u125 125),(R u63 Z2388 63),Z3758⟩,⟨(R u82 Z909 82),(R u98 Z1838 98),Z2700,Z3911⟩,⟨(R u18 Z1094 18),(R u56 Z2025 56),(R (R Z3094 u59 59) u64 64),Z4013⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4138,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,Z1344,Z2250,Z3596⟩,⟨(R u69 Z664 69),Z1545,(R u128 Z2473 128),Z3803⟩,⟨Z950,Z1892,(R u56 Z2757 56),(R Z3934 u76 76)⟩,⟨Z1161,Z2065,Z3222,Z4034⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4160,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1394,(R Z2324 u111 111),Z3644⟩,⟨(R Z748 u31 31),(R u98 Z1736 98),(R u34 (R u18 Z2561 18) 34),Z3842⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),Z2921,Z3954⟩,⟨(R u32 Z1196 32),(R (R Z2115 u73 73) u97 97),Z3328,Z4056⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1446 u76 76) u96 96),Z2362,Z3704⟩,⟨Z790,Z1780,(R (R Z2642 u119 119) u123 123),Z3883⟩,⟨Z1053,Z1997,Z2981,(R Z3974 u79 79)⟩,⟨Z1247,(R u98 Z2161 98),Z3465,(R Z4101 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4124,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1303 18),Z2226,Z3559⟩,⟨Z618,(R u32 Z1501 32),(R u63 Z2396 63),Z3763⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1854,(R (R Z2722 u55 55) u61 61),(R Z3917 u62 62)⟩,⟨(R u82 Z1113 82),Z2039,(R u128 Z3110 128),Z4020⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4142,(R u69 Z276 69),(R u69 Z276 69)⟩,(R (R Z1364 u31 31) u59 59),(R Z2275 u76 76),Z3615⟩,⟨Z707,(R u32 Z1617 32),Z2499,Z3823⟩,⟨(R (R Z966 u67 67) u81 81),(R Z1899 u97 97),(R Z2801 u120 120),(R (R Z3939 u62 62) u76 76)⟩,⟨(R Z1178 u119 119),Z2077,(R u128 (R u127 Z3293 127) 128),Z4040⟩⟩,⟨⟨⟨(R u69 Z342 69),(R Z4167 u62 62),(R u69 Z342 69),(R u69 Z342 69)⟩,(R u32 Z1401 32),Z2329,Z3663⟩,⟨Z778,(R u98 Z1742 98),(R u98 (R u82 Z2587 82) 98),Z3849⟩,⟨(R u82 Z1011 82),(R u98 Z1950 98),(R (R Z2938 u59 59) u61 61),Z3959⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u34 Z2125 34),Z3339,Z4060⟩⟩,⟨⟨Z512,Z1455,Z2368,Z3719⟩,⟨(R u32 Z797 32),(R (R Z1796 u67 67) u97 97),(R u56 Z2652 56),(R Z3895 u76 76)⟩,⟨(R u69 Z1063 69),(R (R Z2009 u111 111) u119 119),Z2995,(R Z3979 u79 79)⟩,⟨Z1256,Z2179,Z3491,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4128,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R u82 Z1319 82),Z2231,Z3575⟩,⟨Z628,(R u32 Z1512 32),(R u63 Z2402 63),Z3774⟩,⟨Z926,(R Z1875 u5 5),Z2736,(R Z3923 u76 76)⟩,⟨Z1129,Z2046,Z3117,Z4025⟩⟩,⟨⟨⟨Z300,Z4149,Z300,Z300⟩,Z1370,Z2285,Z3619⟩,⟨Z719,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2525,Z3830⟩,⟨(R u18 Z972 18),(R u34 Z1916 34),(R u56 Z2872 56),Z3944⟩,⟨Z1182,Z2088,Z3318,Z4044⟩⟩,⟨⟨Z401,(R u32 Z1407 32),Z2342,Z3680⟩,⟨Z782,Z1763,(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨Z1027,Z1965,Z2958,(R Z3964 u79 79)⟩,⟨(R (R Z1232 u96 96) u120 120),(R u34 Z2134 34),Z3385,Z4081⟩⟩,⟨⟨Z519,(R (R Z1470 u31 31) u61 61),Z2375,Z3726⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1811 34),(R u56 Z2664 56),Z3901⟩,⟨(R Z1071 u81 81),(R u56 Z2014 56),Z3015,Z3985⟩,⟨Z1265,(R Z2196 u59 59),Z3498,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4133,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R u82 Z1329 82),Z2240,Z3589⟩,⟨Z637,Z1533,(R Z2456 u64 64),Z3792⟩,⟨Z938,(R u69 Z1882 69),(R (R Z2750 u119 119) u125 125),(R Z3929 u76 76)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2061 u120 120),(R u128 Z3216 128),Z4029⟩⟩,⟨⟨⟨Z310,Z4153,Z310,Z310⟩,(R (R Z1390 u95 95) u123 123),(R Z2302 u61 61),Z3635⟩,⟨Z723,(R u34 (R u1 Z1668 1) 34),Z2541,Z3835⟩,⟨(R u82 Z997 82),(R u98 Z1932 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3950⟩,⟨(R u56 Z1189 56),Z2096,Z3324,Z4051⟩⟩,⟨⟨(R u1 Z417 1),Z1418,Z2357,Z3686⟩,⟨Z786,Z1769,Z2623,Z3875⟩,⟨(R Z1046 u5 5),(R Z1983 u55 55),(R (R Z2964 u123 123) u125 125),(R Z3970 u79 79)⟩,⟨Z1236,(R u98 Z2152 98),Z3460,Z4088⟩⟩,⟨⟨Z529,Z1481,Z2379,Z3739⟩,⟨(R u18 Z890 18),(R u98 Z1828 98),Z2682,Z3907⟩,⟨(R u18 Z1083 18),Z2018,Z3085,Z3999⟩,⟨(R (R Z1285 u73 73) u81 81),Z2211,Z3521,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),Z4121,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1297 18),(R (R Z2222 u111 111) u123 123),Z3542⟩,⟨(R (R (R (R Z560 u67 67) u73 73) u76 76) u79 79),(R (R Z1497 u95 95) u125 125),(R u63 Z2390 63),Z3760⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),Z2706,Z3912⟩,⟨(R u82 Z1103 82),(R u56 Z2028 56),(R (R Z3096 u59 59) u64 64),(R Z4015 u62 62)⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4139,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,Z1349,Z2252,Z3602⟩,⟨Z671,Z1546,(R u128 Z2475 128),Z3806⟩,⟨Z952,(R u69 Z1893 69),(R Z2778 u62 62),(R Z3935 u76 76)⟩,⟨Z1167,Z2067,(R Z3228 u125 125),Z4036⟩⟩,⟨⟨⟨(R u69 Z329 69),(R Z4161 u62 62),(R u69 Z329 69),(R u69 Z329 69)⟩,(R u32 Z1395 32),(R (R Z2325 u111 111) u125 125),Z3649⟩,⟨(R Z749 u31 31),(R u98 Z1737 98),(R u98 (R u82 Z2577 82) 98),Z3845⟩,⟨(R u82 Z1008 82),(R u98 Z1944 98),(R (R Z2933 u59 59) u61 61),Z3955⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2117,Z3333,Z4057⟩⟩,⟨⟨(R u1 Z426 1),Z1447,Z2363,Z3706⟩,⟨(R u32 Z793 32),Z1789,(R (R Z2645 u119 119) u123 123),Z3884⟩,⟨(R u69 Z1057 69),(R (R Z2005 u111 111) u119 119),(R Z2990 u62 62),(R Z3975 u79 79)⟩,⟨Z1248,(R u98 Z2163 98),Z3467,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4125,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1306 18),Z2228,Z3560⟩,⟨Z619,(R u32 Z1502 32),(R u63 Z2398 63),Z3764⟩,⟨Z917,Z1855,(R (R Z2724 u55 55) u61 61),(R Z3918 u76 76)⟩,⟨(R u82 Z1114 82),Z2041,Z3113,Z4022⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4143,(R u69 Z277 69),(R u69 Z277 69)⟩,(R (R Z1366 u31 31) u59 59),Z2276,Z3616⟩,⟨Z713,(R u32 Z1620 32),Z2511,Z3826⟩,⟨(R (R Z967 u67 67) u81 81),Z1905,(R Z2802 u120 120),(R Z3940 u79 79)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2080,(R u128 (R u127 Z3296 127) 128),Z4041⟩⟩,⟨⟨Z353,Z1403,Z2330,Z3665⟩,⟨Z779,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2594,Z3854⟩,⟨(R u82 Z1012 82),Z1955,Z2946,(R Z3960 u62 62)⟩,⟨Z1211,(R u34 Z2128 34),Z3341,Z4063⟩⟩,⟨⟨Z513,Z1464,Z2370,Z3721⟩,⟨Z818,(R u34 Z1800 34),(R u56 Z2653 56),Z3896⟩,⟨Z1064,(R (R Z2010 u111 111) u119 119),Z2997,(R (R Z3980 u62 62) u79 79)⟩,⟨Z1259,(R Z2191 u59 59),Z3493,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4130,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R u82 Z1322 82),Z2233,Z3578⟩,⟨Z630,(R u32 Z1514 32),Z2435,Z3784⟩,⟨Z935,(R Z1877 u5 5),Z2745,(R Z3924 u76 76)⟩,⟨Z1132,Z2052,(R Z3121 u123 123),Z4026⟩⟩,⟨⟨⟨Z305,Z4150,Z305,Z305⟩,Z1375,(R Z2297 u61 61),Z3620⟩,⟨Z720,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2537 u81 81) u97 97),Z3831⟩,⟨(R u18 Z981 18),(R u34 Z1917 34),(R u56 Z2875 56),Z3945⟩,⟨(R u32 Z1184 32),Z2089,Z3319,Z4045⟩⟩,⟨⟨Z402,(R u32 Z1411 32),Z2344,Z3682⟩,⟨(R u32 Z783 32),Z1765,(R (R Z2616 u55 55) u59 59),Z3862⟩,⟨Z1032,Z1971,(R (R Z2959 u123 123) u125 125),(R Z3965 u79 79)⟩,⟨(R (R Z1233 u96 96) u120 120),(R u98 Z2145 98),Z3424,Z4083⟩⟩,⟨⟨Z522,(R (R Z1471 u31 31) u61 61),Z2376,Z3733⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1813 34),(R u56 Z2665 56),Z3902⟩,⟨Z1076,Z2015,Z3016,Z3993⟩,⟨Z1268,Z2198,Z3500,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4134,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R u82 Z1332 82),Z2241,Z3591⟩,⟨(R u69 Z652 69),Z1534,(R Z2458 u64 64),Z3799⟩,⟨Z940,Z1886,(R (R Z2752 u119 119) u125 125),(R Z3930 u76 76)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2062 u120 120),(R u128 Z3217 128),Z4031⟩⟩,⟨⟨⟨Z317,Z4155,Z317,Z317⟩,(R Z1391 u123 123),Z2307,Z3639⟩,⟨Z729,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2551 18) 34),Z3837⟩,⟨(R u82 Z998 82),(R u98 Z1936 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3951⟩,⟨(R u32 Z1190 32),Z2102,Z3325,Z4053⟩⟩,⟨⟨(R u1 Z420 1),Z1424,Z2358,Z3688⟩,⟨(R u32 Z787 32),Z1770,Z2630,Z3880⟩,⟨(R Z1048 u5 5),(R Z1984 u55 55),Z2965,(R Z3971 u79 79)⟩,⟨Z1239,(R u98 Z2154 98),Z3462,Z4091⟩⟩,⟨⟨Z530,Z1490,Z2380,Z3745⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1829 98),Z2693,Z3908⟩,⟨(R u18 Z1087 18),(R u56 Z2019 56),Z3091,Z4002⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2217 u111 111) u123 123),Z3524,Z4116⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
